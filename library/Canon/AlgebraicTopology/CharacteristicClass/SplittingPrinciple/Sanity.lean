import Canon.AlgebraicTopology.CharacteristicClass.SplittingPrinciple
import Canon.Lemmas.ComplementaryLemmas.CharacteristicClass.ShiftHomotopy

open CategoryTheory Opposite Bundle TopPair
open scoped LinearAlgebra.Projectivization

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

noncomputable section

namespace CharacteristicClassSplittingPrincipleSanity

/-- Degenerate case: a zero fibre has exactly one complete flag (`0 = E_b`).
Catalogue: ht-con-flag-bundle. -/
theorem completeFlagBundle_subsingleton_of_rank_zero {B : Type} (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] (b : B) [Subsingleton (E b)] :
    Subsingleton (CompleteFlagBundle ℝ E b) := by
  have hbot : ∀ W : Submodule ℝ (E b), W = ⊥ := fun W =>
    (Submodule.eq_bot_iff W).2 fun x _ => Subsingleton.elim x 0
  refine ⟨fun s t => Flag.ext (Set.ext fun W => ?_)⟩
  rw [hbot W]
  exact iff_of_true (Flag.bot_mem s) (Flag.bot_mem t)

/-- Characterisation: every flag of a fibre contains `V₀ = 0` and `Vₙ = E_b`.
Catalogue: ht-con-flag-bundle. -/
theorem bot_top_mem_completeFlagBundle {B : Type} (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] (b : B) (V : CompleteFlagBundle ℝ E b) :
    ⊥ ∈ Flag.carrier V ∧ ⊤ ∈ Flag.carrier V :=
  ⟨Flag.bot_mem V, Flag.top_mem V⟩

/-- Non-instance of a point: the plane `ℝ²` has two distinct complete flags (through the two axes).
Catalogue: ht-con-flag-bundle. -/
theorem completeFlagBundle_plane_nontrivial :
    Nontrivial (CompleteFlagBundle ℝ (fun _ : Unit => ℝ × ℝ) ()) := by
  obtain ⟨s, hs⟩ := Flag.exists_mem (ℝ ∙ ((1, 0) : ℝ × ℝ))
  obtain ⟨t, ht⟩ := Flag.exists_mem (ℝ ∙ ((0, 1) : ℝ × ℝ))
  refine ⟨⟨s, t, fun hst => ?_⟩⟩
  subst hst
  rcases s.le_or_le hs ht with h | h
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    have := congrArg Prod.fst ha
    simp at this
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    have := congrArg Prod.snd ha
    simp at this

/-- Degenerate case (rank `0`): the section `b ↦ (b, 0 = E_b)` of `F(E) → B` is continuous, so
`F(E)` is a copy of `B` (not a discrete space).
Catalogue: ht-con-flag-bundle. -/
theorem continuous_completeFlagBundle_section_of_rank_zero (B V : Type) [TopologicalSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Subsingleton V] :
    Continuous fun b : B => (⟨b, Classical.arbitrary (Flag (Submodule ℝ V))⟩ :
      TotalSpace (Flag (Submodule ℝ V)) (CompleteFlagBundle ℝ (Trivial B V))) := by
  have : IsEmpty (Fin (Module.finrank ℝ V)) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  let _ : TopologicalSpace (Σ b, Module.Basis (Fin (Module.finrank ℝ V)) ℝ (Trivial B V b)) :=
    .induced (fun v => (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace V (Trivial B V)))) inferInstance
  let s : B → Σ b, Module.Basis (Fin (Module.finrank ℝ V)) ℝ (Trivial B V b) := fun b =>
    haveI : Subsingleton (Trivial B V b) := inferInstanceAs (Subsingleton V)
    ⟨b, Module.Basis.empty _⟩
  have hs : Continuous s :=
    continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi fun i => isEmptyElim i))
  refine (continuous_coinduced_rng.comp hs).congr fun b => ?_
  have : Subsingleton (Trivial B V b) := inferInstanceAs (Subsingleton V)
  exact congrArg (TotalSpace.mk b)
    ((completeFlagBundle_subsingleton_of_rank_zero (Trivial B V) b).elim _ _)

/-- A flag of the plane through the first axis does not contain the second axis. -/
theorem axis_two_not_mem_of_axis_one_mem (s : Flag (Submodule ℝ (ℝ × ℝ)))
    (hs : (ℝ ∙ ((1, 0) : ℝ × ℝ)) ∈ s) : (ℝ ∙ ((0, 1) : ℝ × ℝ)) ∉ s := by
  intro ht
  rcases s.le_or_le hs ht with h | h
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    have := congrArg Prod.fst ha
    simp at this
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    have := congrArg Prod.snd ha
    simp at this

/-- The flag of a frame `(v₀, v₁)` of the plane contains the second axis iff `v₀` lies on it. -/
theorem axis_two_mem_toFlag_iff {n : ℕ} (hn : n = 2) (v : Module.Basis (Fin n) ℝ (ℝ × ℝ)) :
    (ℝ ∙ ((0, 1) : ℝ × ℝ)) ∈ v.toFlag ↔ (v ⟨0, by omega⟩).1 = 0 := by
  subst hn
  show _ ↔ (v 0).1 = 0
  have h0 : v 0 ≠ 0 := v.ne_zero 0
  have hne : (ℝ ∙ ((0, 1) : ℝ × ℝ)) ≠ ⊥ := by simp
  have hnt : (ℝ ∙ ((0, 1) : ℝ × ℝ)) ≠ ⊤ := fun h => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top (x := ((1, 0) : ℝ × ℝ)))
    have := congrArg Prod.fst ha
    simp at this
  have h1 : v.flag 1 = ℝ ∙ v 0 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, Module.Basis.flag_succ]
    simp [Module.Basis.flag_zero]
  rw [Module.Basis.mem_toFlag]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact absurd (hk.symm.trans (v.flag_zero)) hne
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
        (show v 0 ∈ ℝ ∙ ((0, 1) : ℝ × ℝ) from hk ▸ h1 ▸ Submodule.mem_span_singleton_self _)
      simpa using (congrArg Prod.fst ha).symm
    · exact absurd (hk.symm.trans (v.flag_last)) hnt
  · intro h
    refine ⟨1, h1.trans ?_⟩
    have hv : v 0 = (v 0).2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h]) (by simp)
    have hc : (v 0).2 ≠ 0 := fun hc => h0 (Prod.ext h hc)
    rw [hv, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]

/-- Positive rank (topology): over the trivial plane bundle `Unit × ℝ²`, the flag through the first
axis and a flag through the second axis are not inseparable in `F(E)` (false for a topology making
the fibres indiscrete).
Catalogue: ht-con-flag-bundle. -/
theorem completeFlagBundle_plane_not_inseparable (s t : Flag (Submodule ℝ (ℝ × ℝ)))
    (hs : (ℝ ∙ ((1, 0) : ℝ × ℝ)) ∈ s) (ht : (ℝ ∙ ((0, 1) : ℝ × ℝ)) ∈ t) :
    ¬ Inseparable
      (⟨(), s⟩ : TotalSpace (Flag (Submodule ℝ (ℝ × ℝ)))
        (CompleteFlagBundle ℝ (Trivial Unit (ℝ × ℝ))))
      ⟨(), t⟩ := by
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  let U : Set (TotalSpace (Flag (Submodule ℝ (ℝ × ℝ)))
      (CompleteFlagBundle ℝ (Trivial Unit (ℝ × ℝ)))) :=
    {p | (ℝ ∙ ((0, 1) : ℝ × ℝ)) ∉ (show Flag (Submodule ℝ (ℝ × ℝ)) from p.2)}
  have hU : IsOpen U := by
    let _ : TopologicalSpace
        (Σ b, Module.Basis (Fin (Module.finrank ℝ (ℝ × ℝ))) ℝ (Trivial Unit (ℝ × ℝ) b)) :=
      .induced (fun v => (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace (ℝ × ℝ) (Trivial Unit (ℝ × ℝ)))))
        inferInstance
    rw [isOpen_coinduced]
    have hpre : frameFlag (F := ℝ × ℝ) (n := Module.finrank ℝ (ℝ × ℝ)) ⁻¹' U =
        {v | ((v.2 : Module.Basis _ ℝ (ℝ × ℝ)) ⟨0, by omega⟩).1 ≠ 0} :=
      Set.ext fun v => not_congr (axis_two_mem_toFlag_iff h2 v.2)
    rw [hpre]
    refine isOpen_ne_fun ?_ continuous_const
    have hc : Continuous fun v : TotalSpace (ℝ × ℝ) (Trivial Unit (ℝ × ℝ)) => (v.2 : ℝ × ℝ).1 :=
      (Trivial.homeomorphProd Unit ℝ).continuous.snd.comp
        (FiberBundle.Prod.isInducing_diag ℝ (Trivial Unit ℝ) ℝ (Trivial Unit ℝ)).continuous.fst
    have h0 : Continuous fun v : Σ b,
        Module.Basis (Fin (Module.finrank ℝ (ℝ × ℝ))) ℝ (Trivial Unit (ℝ × ℝ) b) =>
        (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace (ℝ × ℝ) (Trivial Unit (ℝ × ℝ)))) :=
      continuous_induced_dom
    have hv : Continuous fun v : Σ b,
        Module.Basis (Fin (Module.finrank ℝ (ℝ × ℝ))) ℝ (Trivial Unit (ℝ × ℝ) b) =>
        (⟨v.1, v.2 ⟨0, by omega⟩⟩ : TotalSpace (ℝ × ℝ) (Trivial Unit (ℝ × ℝ))) :=
      (continuous_apply _).comp h0.snd
    exact hc.comp hv
  intro hst
  have hx : (⟨(), s⟩ : TotalSpace (Flag (Submodule ℝ (ℝ × ℝ)))
      (CompleteFlagBundle ℝ (Trivial Unit (ℝ × ℝ)))) ∈ U := axis_two_not_mem_of_axis_one_mem s hs
  exact (inseparable_iff_forall_isOpen.1 hst U hU).1 hx ht

section Canonical

variable (T : OrdinaryCohomologyWithCup.{0} ℤ)

/-- The inclusion `γ ⊂ CP^∞ × ℂ^∞` of the tautological line bundle, fibrewise `ℂ`-linear injective.
Hatcher, Vector bundles and K-theory, §3.1, p. 81 (the map `g` for `γ`). -/
def tautologicalInjection :
    FiberwiseComplexLinearInjection (F := ℂ) (Projectivization.Tautological ℂ ComplexInfinity)
      ComplexInfinity where
  toLinearMap L := L.submodule.subtype
  injective _ := Subtype.val_injective
  continuous := (continuous_snd.comp continuous_induced_dom :
    Continuous (Prod.snd ∘ Projectivization.Tautological.inclusion ℂ ComplexInfinity))

theorem rep_mem_submodule (L : ℙ ℂ ComplexInfinity) : L.rep ∈ L.submodule := by
  have h : L.rep ∈ (Projectivization.mk ℂ L.rep L.rep_nonzero).submodule := by
    rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  rwa [Projectivization.mk_rep] at h

/-- The section `L ↦ (L, [L])` of `P(γ) → CP^∞`. -/
def tautologicalSection (L : ℙ ℂ ComplexInfinity) :
    TotalSpace (ℙ ℂ ℂ) (ProjectiveBundle ℂ (Projectivization.Tautological ℂ ComplexInfinity)) :=
  ⟨L, Projectivization.mk ℂ (⟨L.rep, rep_mem_submodule L⟩ : L.submodule)
    fun h => L.rep_nonzero (congrArg Subtype.val h)⟩

theorem continuous_tautologicalSection : Continuous tautologicalSection := by
  refine continuous_coinduced_dom.2 ?_
  have hc : Continuous fun v : {v : ComplexInfinity // v ≠ 0} =>
      (⟨⟨Projectivization.mk ℂ v.1 v.2, ⟨v.1, by
          rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _⟩⟩,
        fun e => v.2 (congrArg Subtype.val e)⟩ :
        {p : TotalSpace ℂ (Projectivization.Tautological ℂ ComplexInfinity) // p.2 ≠ 0}) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.2 ?_
    have hq : Continuous fun v : {v : ComplexInfinity // v ≠ 0} =>
        Projectivization.mk ℂ v.1 v.2 := continuous_quotient_mk'
    exact hq.prodMk continuous_subtype_val
  refine (continuous_coinduced_rng.comp hc).congr fun v => ?_
  refine congrArg (TotalSpace.mk (Projectivization.mk ℂ v.1 v.2)) ?_
  have hmem : (Projectivization.mk ℂ v.1 v.2).rep ∈ ℂ ∙ v.1 := by
    rw [← Projectivization.submodule_mk (K := ℂ) v.1 v.2]
    exact rep_mem_submodule _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  refine Eq.symm ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, ?_⟩)
  exact Subtype.ext ha

/-- For the tautological line bundle `γ` over `CP^∞` (`g` the inclusion), the canonical
class pulls back to the chosen generator `α` along the section `CP^∞ → P(γ)`.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
theorem complexCanonicalClass_tautological (α : ComplexProjectiveGenerator T) :
    ((incl.op ⋙ T.A 2).map
        (TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩).op).hom
      (ProjectiveBundle.complexCanonicalClass T α tautologicalInjection) = α.1 := by
  have h : TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩ ≫
      TopCat.ofHom tautologicalInjection.projectivize = 𝟙 _ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun L => Projectivization.mk_rep L)
  show ((incl.op ⋙ T.A 2).map (TopCat.ofHom tautologicalInjection.projectivize).op ≫
    (incl.op ⋙ T.A 2).map (TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩).op
    ).hom α.1 = _
  rw [← Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The other generator `−α`.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
def negGenerator (α : ComplexProjectiveGenerator T) : ComplexProjectiveGenerator T :=
  ⟨-α.1, eq_top_iff.2 fun y _ => by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (α.2 ▸ AddSubgroup.mem_top y)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by simp⟩⟩

/-- The sign convention: replacing the generator `α` by `−α` replaces `x(E)` by `−x(E)`.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
theorem complexCanonicalClass_negGenerator {B : Type} [TopologicalSpace B] {F : Type}
    [AddCommGroup F] [Module ℂ F] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace F E)] (α : ComplexProjectiveGenerator T)
    (g : FiberwiseComplexLinearInjection (F := F) E ComplexInfinity) :
    ProjectiveBundle.complexCanonicalClass T (negGenerator T α) g =
      -ProjectiveBundle.complexCanonicalClass T α g := by
  unfold ProjectiveBundle.complexCanonicalClass negGenerator
  exact map_neg _ _

end Canonical

section Gysin

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {M : Type} [AddCommGroup M] (T : OrdinaryCohomologyWithCup.{0} M)

/-- Characterisation (Hatcher): the Gysin map `Hᵏ(B) → Hᵐ(B)` is cup product `x ↦ x · e` with the
Euler class `e = s*(u|D(E))` of `u`.
Catalogue: ht-con-gysin-sequence. -/
theorem gysinEuler_eq_mul {k n m : ℤ} (h : k + n = m) (u : (T.A n).obj (op (diskSpherePair F E)))
    (x : (T.A k).obj (op (incl.obj (TopCat.of B)))) :
    gysinEuler F E T h u x = T.mul (TopCat.of B) h x
      (((T.A n).map (incl.map (diskZeroSection F E)).op).hom
        (((T.A n).map (j (diskSpherePair F E)).op).hom u)) := by
  have hps : diskZeroSection F E ≫ diskProj F E = 𝟙 _ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun _ => rfl)
  have h3 : ((incl.op ⋙ T.A k).map (diskZeroSection F E).op).hom
      (((incl.op ⋙ T.A k).map (diskProj F E).op).hom x) = x := by
    show ((incl.op ⋙ T.A k).map (diskProj F E).op ≫
      (incl.op ⋙ T.A k).map (diskZeroSection F E).op).hom x = x
    rw [← Functor.map_comp, ← op_comp, hps, op_id, CategoryTheory.Functor.map_id]
    rfl
  have h1 := T.relCup_restrict (diskSpherePair F E) h
    (((incl.op ⋙ T.A k).map (diskProj F E).op).hom x) u
  have h2 := T.map_mul (diskZeroSection F E) h (((incl.op ⋙ T.A k).map (diskProj F E).op).hom x)
    (((T.A n).map (j (diskSpherePair F E)).op).hom u)
  calc gysinEuler F E T h u x = ((incl.op ⋙ T.A m).map (diskZeroSection F E).op).hom
        (((T.A m).map (j (diskSpherePair F E)).op).hom (T.relCup (diskSpherePair F E) h
          (((incl.op ⋙ T.A k).map (diskProj F E).op).hom x) u)) := rfl
    _ = ((incl.op ⋙ T.A m).map (diskZeroSection F E).op).hom
        (T.mul (TopCat.of (unitDiskBundle F E)) h
          (((incl.op ⋙ T.A k).map (diskProj F E).op).hom x)
          (((T.A n).map (j (diskSpherePair F E)).op).hom u)) := congrArg _ h1
    _ = _ := h2
    _ = _ := congrArg (fun y => T.mul (TopCat.of B) h y _) h3

omit [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [VectorBundle ℝ F E] in
/-- Exactness at `Hᵏ(S(E))`, one direction: `Hᵏ(B) → Hᵏ(S(E)) → Hˡ(B)` is zero.
Catalogue: ht-con-gysin-sequence. -/
theorem gysinBoundary_gysinRestrict {k n l : ℤ} (h : l + n = k + 1)
    (u : (T.A n).obj (op (diskSpherePair F E))) (hu : Function.Bijective (diskThomMap F E T h u))
    (y : (T.A k).obj (op (incl.obj (TopCat.of B)))) :
    gysinBoundary F E T h u hu (gysinRestrict F E T k y) = 0 := by
  have hr : gysinRestrict F E T k y = ((T.A k).map (incl.map (diskSpherePair F E).map).op).hom
      (((T.A k).map (incl.map (diskProj F E)).op).hom y) := by
    have e : (incl.map ((diskSpherePair F E).map ≫ diskProj F E)).op =
        (incl.map (diskProj F E)).op ≫ (incl.map (diskSpherePair F E).map).op :=
      congrArg Quiver.Hom.op (incl.map_comp _ _)
    exact congrArg (fun f => f.hom y) (((T.A k).congr_map e).trans ((T.A k).map_comp _ _))
  have h0 : ((T.δ k).app (op (diskSpherePair F E))).hom (gysinRestrict F E T k y) = 0 := by
    rw [hr]; exact ((T.exact_mid k (diskSpherePair F E)) _).2 ⟨_, rfl⟩
  show (AddEquiv.ofBijective (diskThomMap F E T h u) hu).symm.toAddMonoidHom
    (((T.δ k).app (op (diskSpherePair F E))).hom (gysinRestrict F E T k y)) = 0
  rw [h0, map_zero]

/-- Degenerate case (rank `0`, `S(E) = ∅`): if `u ∈ A⁰(D(E), S(E))` restricts to `1` on `D(E)`
(`e = 1`), the Gysin map `Hᵏ(B) → Hᵏ(B)` is the identity.
Catalogue: ht-con-gysin-sequence. -/
theorem gysinEuler_of_restrict_eq_one {k : ℤ} (u : (T.A 0).obj (op (diskSpherePair F E)))
    (hu : ((T.A 0).map (j (diskSpherePair F E)).op).hom u = T.one (diskSpherePair F E).fst)
    (x : (T.A k).obj (op (incl.obj (TopCat.of B)))) :
    gysinEuler F E T (add_zero k) u x = x := by
  rw [gysinEuler_eq_mul, hu]
  exact (congrArg (T.mul (TopCat.of B) (add_zero k) x) (T.map_one (diskZeroSection F E))).trans
    (T.mul_one _ _ x)

omit [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [VectorBundle ℝ F E] in
/-- `gysinRestrict` is the pullback along `S(E) → B`: it sends `1 ∈ H⁰(B)` to `1 ∈ H⁰(S(E))`.
Catalogue: ht-con-gysin-sequence. -/
theorem gysinRestrict_one :
    gysinRestrict F E T 0 (T.one (TopCat.of B)) = T.one (diskSpherePair F E).snd :=
  T.map_one ((diskSpherePair F E).map ≫ diskProj F E)

omit [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [VectorBundle ℝ F E] in
/-- `gysinBoundary` is `Φ⁻¹ ∘ δ`: the Thom map sends `∂y ∈ Hˡ(B)` to `δy ∈ Hᵏ⁺¹(D(E), S(E))`.
Catalogue: ht-con-gysin-sequence. -/
theorem diskThomMap_gysinBoundary {k n l : ℤ} (h : l + n = k + 1)
    (u : (T.A n).obj (op (diskSpherePair F E))) (hu : Function.Bijective (diskThomMap F E T h u))
    (y : (T.A k).obj (op (incl.obj (diskSpherePair F E).snd))) :
    diskThomMap F E T h u (gysinBoundary F E T h u hu y) =
      ((T.δ k).app (op (diskSpherePair F E))).hom y :=
  AddEquiv.ofBijective_apply_symm_apply _ hu

end Gysin

section Thom

variable {B : Type} [TopologicalSpace B] {T : OrdinaryCohomologyWithCup.{0} ℤ}

/-- Degenerate case (rank `0`): the relation is `x⁰ = 1`, so the Thom class restricts to `1`.
Catalogue: ht-con-thom-class. -/
theorem thomClassViaChern_rank_zero (c : ChernClasses T)
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace ℂ^0 E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^0 E]
    [VectorBundle ℂ ℂ^0 E]
    (g : FiberwiseComplexLinearInjection (F := ℂ^(0 + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity)
    (hex : ∃ u, ((T.A _).map (j (projectiveThomPair 0 E)).op).hom u = c.thomRelation g) :
    ((T.A _).map (j (projectiveThomPair 0 E)).op).hom (c.thomClassViaChern g) =
      T.one (projectiveThomPair 0 E).fst :=
  Eq.trans (Classical.epsilon_spec hex) (by
    rw [ChernClasses.thomRelation, Fin.sum_univ_zero]
    exact add_zero _)

/-- Characterisation in rank `1` (Hatcher's sign): the relation is `x¹ − c₁(E)` (`x¹ = x`), so
`x = c₁(E)` on `P(E ⊕ 1)` modulo the Thom class.
Catalogue: ht-con-thom-class. -/
theorem thomRelation_rank_one (c : ChernClasses T)
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace ℂ^1 E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^1 E]
    [VectorBundle ℂ ℂ^1 E]
    (g : FiberwiseComplexLinearInjection (F := ℂ^(1 + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity) :
    c.thomRelation g = evenCupPow T (c.canonicalClass g) 1 -
      ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map (projectiveSumOneProj 1 E).op).hom
        (c.chernClass 1 1 E) := by
  have hB : T.mul
      (TopCat.of (TotalSpace (ℙ ℂ ℂ^(1 + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))))
      (by norm_num : ((2 * 1 : ℕ) : ℤ) + 0 = ((2 * 1 : ℕ) : ℤ))
      (((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map (projectiveSumOneProj 1 E).op).hom
        (c.chernClass 1 1 E)) (T.one _) =
      ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map (projectiveSumOneProj 1 E).op).hom
        (c.chernClass 1 1 E) := T.mul_one _ _ _
  rw [ChernClasses.thomRelation, Fin.sum_univ_one]
  show evenCupPow T (c.canonicalClass g) 1 + (-1 : ℤ) ^ (0 + 1) •
      T.mul
      (TopCat.of (TotalSpace (ℙ ℂ ℂ^(1 + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))))
        (by norm_num : ((2 * 1 : ℕ) : ℤ) + 0 = ((2 * 1 : ℕ) : ℤ))
        (((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map (projectiveSumOneProj 1 E).op).hom
          (c.chernClass 1 1 E)) (T.one _) = _
  rw [hB]
  simp [sub_eq_add_neg]

/-- The pair `(P(E ⊕ 1), P(E))`: for `v ≠ 0` in `E_b` the line `[(v, 0)]` lies in `P(E)` and the
line `[(0, 1)]` does not (so `P(E)` is neither `∅` nor the section of lines `0 × ℂ¹`).
Catalogue: ht-con-thom-class. -/
theorem projectiveThomPair_mem_range (n : ℕ) (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] (b : B) (v : E b) (hv : v ≠ 0) :
    (⟨b, Projectivization.mk ℂ ((v, 0) : E b × ℂ^1) fun h => hv (congrArg Prod.fst h)⟩ :
        TotalSpace (ℙ ℂ ℂ^(n + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))) ∈
      Set.range (projectiveThomPair n E).map ∧
    (⟨b, Projectivization.mk ℂ ((0, EuclideanSpace.single 0 1) : E b × ℂ^1) fun h => by
        simpa using congrArg (fun w => w.2 0) h⟩ :
        TotalSpace (ℙ ℂ ℂ^(n + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))) ∉
      Set.range (projectiveThomPair n E).map := by
  refine ⟨⟨⟨_, ?_⟩, rfl⟩, ?_⟩
  · show Projectivization.submodule (Projectivization.mk ℂ ((v, 0) : E b × ℂ^1) _) ≤ _
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    rfl
  · rintro ⟨x, hx⟩
    have hm := x.2
    rw [show x.1 = _ from hx] at hm
    have hm' : ((0, EuclideanSpace.single 0 1) : E b × ℂ^1) ∈
        LinearMap.ker (LinearMap.snd ℂ (E b) ℂ^1) := by
      refine hm ?_
      show _ ∈ Projectivization.submodule (Projectivization.mk ℂ _ _)
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _
    simpa using congrArg (fun w => w 0) (LinearMap.mem_ker.1 hm')

/-- The canonical class of the Thom relation is Hatcher's `x(E)` for the generator `α = c₁(γ)`, `γ`
the canonical line bundle over `CP^∞`.
Catalogue: ht-con-thom-class. -/
theorem canonicalClass_eq_complexCanonicalClass {B : Type} (c : ChernClasses T)
    (α : ComplexProjectiveGenerator T) (hα : α.1 = c.chernClass 1 1 ComplementaryLemmas.canonicalLine)
    {F : Type} [AddCommGroup F] [Module ℂ F] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace F E)]
    (g : FiberwiseComplexLinearInjection (F := F) E ComplexInfinity) :
    c.canonicalClass g = ProjectiveBundle.complexCanonicalClass T α g := by
  rw [ProjectiveBundle.complexCanonicalClass, hα]
  rfl

end Thom

section CanonicalLine

open ComplementaryLemmas ComplementaryLemmas.ComplexInfinity

variable {T : OrdinaryCohomologyWithCup.{0} ℤ}

/-- The first coordinate vector of `ℂ^∞`. -/
def firstVector : ComplexInfinity :=
  Finsupp.single 0 (1 : ℂ)

theorem coordinate_zero_firstVector : coordinate 0 firstVector = 1 :=
  Finsupp.single_eq_same

/-- The injection `(v, t) ↦ (t, v₀, v₁, …)` of `γ ⊕ 1` into `ℂ^∞`. -/
def shiftInjection : FiberwiseComplexLinearInjection (F := ℂ^(1 + 1))
    (canonicalLine ×ᵇ Trivial (ℙ ℂ ComplexInfinity) ℂ^1) ComplexInfinity where
  toLinearMap L := (towardsShift 1 ∘ₗ L.submodule.subtype).coprod
    ((LinearMap.toSpanSingleton ℂ ComplexInfinity firstVector) ∘ₗ
      (EuclideanSpace.proj (0 : Fin 1) : ℂ^1 →L[ℂ] ℂ).toLinearMap)
  injective L := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h : towardsShift 1 p.1.1 + (p.2 : ℂ^1) 0 • firstVector = 0 := hp
    have h0 := congrArg (coordinate 0) h
    have h1 : coordinate 0 (towardsShift 1 p.1.1) = 0 := by
      simp [towardsShift, coordinate_zero_shift]
    rw [map_add, map_smul, h1, coordinate_zero_firstVector, zero_add, smul_eq_mul, mul_one,
      map_zero] at h0
    rw [h0, zero_smul, add_zero] at h
    refine Prod.ext (Subtype.ext (injective_towardsShift 1 (h.trans (map_zero _).symm))) ?_
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact h0
  continuous := by
    have hp : Continuous fun p : TotalSpace ℂ^(1 + 1)
        (canonicalLine ×ᵇ Trivial (ℙ ℂ ComplexInfinity) ℂ^1) =>
        ((⟨p.1, p.2.1⟩ : TotalSpace ℂ^1 canonicalLine),
          (⟨p.1, p.2.2⟩ : TotalSpace ℂ^1 (Trivial (ℙ ℂ ComplexInfinity) ℂ^1))) :=
      continuous_induced_dom
    have hv := (continuous_snd.comp canonicalLine.continuous_inclusion).comp hp.fst
    have ht := (continuous_snd.comp
      (Trivial.homeomorphProd (ℙ ℂ ComplexInfinity) ℂ^1).continuous).comp hp.snd
    exact ((continuous_linearMap ((towardsShift 1).restrictScalars ℝ)).comp hv).add
      (((EuclideanSpace.proj (0 : Fin 1) : ℂ^1 →L[ℂ] ℂ).continuous.comp ht).smul continuous_const)

/-- The section `L ↦ L ⊕ 0` of `P(γ ⊕ 1) → CP^∞`. -/
def lineSection (L : ℙ ℂ ComplexInfinity) : (projectiveThomPair 1 canonicalLine).fst :=
  ⟨L, Projectivization.mk ℂ ((⟨L.rep, canonicalLine.rep_mem L⟩, 0) : L.submodule × ℂ^1)
    fun h => L.rep_nonzero (congrArg (fun p => p.1.1) h)⟩

theorem mem_submodule_mk {v : ComplexInfinity} (hv : v ≠ 0) :
    v ∈ (Projectivization.mk ℂ v hv).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self _

theorem lineSection_mk {v : ComplexInfinity} (hv : v ≠ 0) :
    lineSection (Projectivization.mk ℂ v hv) = ProjectiveBundle.mk
      ⟨(⟨Projectivization.mk ℂ v hv, (⟨v, mem_submodule_mk hv⟩, 0)⟩ :
        TotalSpace ℂ^(1 + 1) (canonicalLine ×ᵇ Trivial (ℙ ℂ ComplexInfinity) ℂ^1)),
        fun h => hv (congrArg (fun p => p.1.1) h)⟩ := by
  refine congrArg (TotalSpace.mk _) ?_
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨a, ?_⟩
  exact Prod.ext (Subtype.ext ha) (smul_zero a)

theorem continuous_lineSection : Continuous lineSection := by
  refine canonicalLine.isQuotientMap_mk.continuous_iff.2 ?_
  have h : Continuous fun v : {v : ComplexInfinity // v ≠ 0} =>
      (⟨⟨Projectivization.mk ℂ v.1 v.2, (⟨v.1, mem_submodule_mk v.2⟩, 0)⟩,
        fun h => v.2 (congrArg (fun p => p.1.1) h)⟩ :
        {p : TotalSpace ℂ^(1 + 1) (canonicalLine ×ᵇ Trivial (ℙ ℂ ComplexInfinity) ℂ^1) //
          p.2 ≠ 0}) := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    refine (canonicalLine.isInducing_inclusion.continuous_iff.2
      (canonicalLine.isQuotientMap_mk.continuous.prodMk continuous_subtype_val)).prodMk ?_
    exact ((Trivial.homeomorphProd (ℙ ℂ ComplexInfinity) ℂ^1).symm.continuous).comp
      (canonicalLine.isQuotientMap_mk.continuous.prodMk continuous_const)
  exact (continuous_coinduced_rng.comp h).congr fun v => (lineSection_mk v.2).symm

/-- The map `CP^∞ → CP^∞` of the lines `L ⊕ 0` is the shift of the coordinates. -/
theorem projectivize_lineSection (L : ℙ ℂ ComplexInfinity) :
    shiftInjection.projectivize (lineSection L) = projectiveShift L := by
  have h : projectiveShift (Projectivization.mk ℂ L.rep L.rep_nonzero) = projectiveShift L := by
    rw [Projectivization.mk_rep]
  refine Eq.trans ?_ h
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨1, (one_smul _ _).trans ?_⟩
  show towardsShift 1 L.rep = towardsShift 1 L.rep + (0 : ℂ) • firstVector
  rw [zero_smul, add_zero]

/-- Homotopic maps of spaces induce the same map of cohomology. -/
theorem map_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f.hom.Homotopic g.hom) (n : ℤ)
    (y : (incl.op ⋙ T.A n).obj (op Y)) :
    ((incl.op ⋙ T.A n).map f.op).hom y = ((incl.op ⋙ T.A n).map g.op).hom y := by
  have hom : TopPair.Homotopic (incl.map f) (incl.map g) :=
    ⟨{ fst := h.some
       snd := ContinuousMap.Homotopy.refl _
       w := by ext q; exact PEmpty.elim q.1 }⟩
  exact congrArg (fun k => k.hom y) (T.homotopy n hom)

/-- Maps induced by composites. -/
theorem map_comp_apply {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ)
    (y : (incl.op ⋙ T.A n).obj (op Z)) :
    ((incl.op ⋙ T.A n).map (f ≫ g).op).hom y =
      ((incl.op ⋙ T.A n).map f.op).hom (((incl.op ⋙ T.A n).map g.op).hom y) := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- **Example**: on the canonical line bundle `γ` over `CP^∞` the class `x` restricts to `c₁(γ)` on
`P(γ) = CP^∞`.
Catalogue: ht-con-thom-class. -/
theorem canonicalClass_lineSection (c : ChernClasses T) :
    ((incl.op ⋙ T.A 2).map (TopCat.ofHom ⟨lineSection, continuous_lineSection⟩).op).hom
      (c.canonicalClass shiftInjection) = c.chernClass 1 1 canonicalLine := by
  have h : TopCat.ofHom ⟨lineSection, continuous_lineSection⟩ ≫
      TopCat.ofHom shiftInjection.projectivize = TopCat.ofHom projectiveShift :=
    congrArg TopCat.ofHom (ContinuousMap.ext projectivize_lineSection)
  have h1 : ((incl.op ⋙ T.A 2).map (TopCat.ofHom projectiveShift).op).hom
      (c.chernClass 1 1 canonicalLine) = c.chernClass 1 1 canonicalLine := by
    refine (map_eq_of_homotopic (f := 𝟙 (TopCat.of (ℙ ℂ ComplexInfinity)))
      (g := TopCat.ofHom projectiveShift) homotopic_projectiveShift 2 _).symm.trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  refine Eq.trans ?_ h1
  rw [← h, op_comp, Functor.map_comp]
  rfl

/-- The first cup power of a class is the class.
Catalogue: ht-con-thom-class. -/
theorem evenCupPow_one {X : TopCat.{0}} (x : (incl.op ⋙ T.A 2).obj (op X)) :
    evenCupPow T x 1 = x :=
  T.one_mul X (show (0 : ℤ) + 2 = 2 by norm_num) x

/-- A line of `L ⊕ 0` is `L ⊕ 0`. -/
theorem eq_lineSection {p : (projectiveThomPair 1 canonicalLine).fst}
    (hp : (p.2 : ℙ ℂ (p.proj.submodule × ℂ^1)).submodule ≤
      LinearMap.ker (LinearMap.snd ℂ p.proj.submodule ℂ^1)) : p = lineSection p.proj := by
  obtain ⟨L, l⟩ := p
  refine congrArg (TotalSpace.mk L) ?_
  induction l using Projectivization.ind with
  | h w hw =>
    have hm : w ∈ LinearMap.ker (LinearMap.snd ℂ L.submodule ℂ^1) := by
      refine hp ?_
      show w ∈ Projectivization.submodule (Projectivization.mk ℂ w hw)
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _
    have h2 : w.2 = 0 := hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (L.submodule_eq.le w.1.2)
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨a, Prod.ext (Subtype.ext ha) ((smul_zero a).trans h2.symm)⟩

/-- **Example**: for the canonical line bundle `γ` over `CP^∞` Hatcher's relation `x − c₁(γ)`
vanishes on `P(γ)`, so there is a Thom class, and it restricts to the relation.
Catalogue: ht-con-thom-class. -/
theorem thomClassViaChern_canonicalLine (c : ChernClasses T) :
    ((T.A _).map (j (projectiveThomPair 1 canonicalLine)).op).hom
      (c.thomClassViaChern (E := canonicalLine) shiftInjection) =
        c.thomRelation (E := canonicalLine) shiftInjection := by
  refine Classical.epsilon_spec (p := fun u =>
    ((T.A _).map (j (projectiveThomPair 1 canonicalLine)).op).hom u =
      c.thomRelation (E := canonicalLine) shiftInjection) ?_
  refine ((T.exact_left _ (projectiveThomPair 1 canonicalLine)) _).1 ?_
  let P := projectiveThomPair 1 canonicalLine
  let s : TopCat.of (ℙ ℂ ComplexInfinity) ⟶ P.fst :=
    TopCat.ofHom ⟨lineSection, continuous_lineSection⟩
  have hs : P.map = (P.map ≫ projectiveSumOneProj 1 canonicalLine) ≫ s :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun x => eq_lineSection x.2)
  have hp : s ≫ projectiveSumOneProj 1 canonicalLine = 𝟙 _ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun _ => rfl)
  have h0 : ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map s.op).hom
      (c.thomRelation (E := canonicalLine) shiftInjection) = 0 := by
    refine (congrArg _ (thomRelation_rank_one c canonicalLine shiftInjection)).trans ?_
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg _ (evenCupPow_one _)).trans ((canonicalClass_lineSection c).trans ?_)
    refine Eq.trans ?_ (map_comp_apply s (projectiveSumOneProj 1 canonicalLine) _ _)
    rw [hp, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine (congrArg (fun f => ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map f.op).hom
    (c.thomRelation (E := canonicalLine) shiftInjection)) hs).trans ?_
  refine (map_comp_apply _ s _ _).trans ?_
  rw [h0, map_zero]

end CanonicalLine

section LineBundle

variable {B : Type} [TopologicalSpace B] {T : OrdinaryCohomologyWithCup.{0} ℤ}

/-- The Thom class of a complex bundle restricts to Hatcher's relation exactly when the relation
vanishes on `P(E)`; elsewhere its value is arbitrary.
Catalogue: ht-con-thom-class. -/
theorem restrict_thomClassViaChern_iff {n : ℕ} {E : B → Type} [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] (c : ChernClasses T)
    (g : FiberwiseComplexLinearInjection (F := ℂ^(n + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity) :
    ((T.A _).map (j (projectiveThomPair n E)).op).hom (c.thomClassViaChern g) =
        c.thomRelation g ↔
      ((T.A ((2 * n : ℕ) : ℤ)).map (incl.map (projectiveThomPair n E).map).op).hom
        (c.thomRelation g) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]
    exact (T.exact_left _ (projectiveThomPair n E)).apply_apply_eq_zero _
  · exact Classical.epsilon_spec (((T.exact_left _ (projectiveThomPair n E)) _).1 h)

variable (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ^1 E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^1 E]
  [VectorBundle ℂ ℂ^1 E]

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace ℂ^1 E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ^1 E] [VectorBundle ℂ ℂ^1 E] in
/-- Over a point of the base, a line bundle has one line. -/
theorem eq_of_proj_eq (hE : ∀ b, Module.finrank ℂ (E b) = 1)
    {p q : TotalSpace (ℙ ℂ ℂ^(1 + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))}
    (hp : (p.2 : ℙ ℂ (E p.proj × ℂ^1)).submodule ≤ LinearMap.ker (LinearMap.snd ℂ (E p.proj) ℂ^1))
    (hq : (q.2 : ℙ ℂ (E q.proj × ℂ^1)).submodule ≤ LinearMap.ker (LinearMap.snd ℂ (E q.proj) ℂ^1))
    (h : p.proj = q.proj) : p = q := by
  obtain ⟨b, l⟩ := p
  obtain ⟨b', l'⟩ := q
  obtain rfl : b = b' := h
  refine congrArg (TotalSpace.mk b) ?_
  induction l using Projectivization.ind with
  | h v hv =>
  induction l' using Projectivization.ind with
  | h w hw =>
    have h2 : v.2 = 0 := hp (by
      show v ∈ Projectivization.submodule (Projectivization.mk ℂ v hv)
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _)
    have h2' : w.2 = 0 := hq (by
      show w ∈ Projectivization.submodule (Projectivization.mk ℂ w hw)
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _)
    have hw1 : w.1 ≠ 0 := fun h => hw (Prod.ext h h2')
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' w.1 hw1).1 (hE b) v.1
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨a, Prod.ext ha ((congrArg (a • ·) h2').trans ((smul_zero a).trans h2.symm))⟩

/-- The fibres of a line bundle are lines. -/
theorem finrank_fiber (b : B) : Module.finrank ℂ (E b) = 1 := by
  let t := trivializationAt ℂ^1 E b
  have e := (t.continuousLinearEquivAt ℂ b (mem_baseSet_trivializationAt ℂ^1 E b)).toLinearEquiv
  rw [e.finrank_eq, finrank_euclideanSpace_fin]

/-- `P(E) → B` has a section for a line bundle `E`: its fibres, near each point spanned by a local
frame.
Catalogue: ht-con-thom-class. -/
theorem exists_projectiveSection : ∃ s : TopCat.of B ⟶ (projectiveThomPair 1 E).snd,
    s ≫ (projectiveThomPair 1 E).map ≫ projectiveSumOneProj 1 E = 𝟙 _ := by
  classical
  let one : ℂ^1 := EuclideanSpace.single 0 1
  have hone : one ≠ 0 := by
    intro h
    have := congrArg (fun v : ℂ^1 => v 0) h
    simp [one] at this
  let L : ∀ b₀ b : B, b ∈ (trivializationAt ℂ^1 E b₀).baseSet → (ℂ^1 ≃L[ℂ] E b) := fun b₀ b hb =>
    ((trivializationAt ℂ^1 E b₀).continuousLinearEquivAt ℂ b hb).symm
  let v : ∀ b, E b := fun b => L b b (mem_baseSet_trivializationAt ℂ^1 E b) one
  have hL : ∀ b₀ b hb, L b₀ b hb one ≠ 0 := fun b₀ b hb h =>
    hone ((L b₀ b hb).map_eq_zero_iff.1 h)
  have hne : ∀ b (w : E b), w ≠ 0 → ((w, 0) : E b × ℂ^1) ≠ 0 := fun b w hw h =>
    hw (congrArg Prod.fst h)
  let σ : B → TotalSpace (ℙ ℂ ℂ^(1 + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1)) := fun b =>
    ProjectiveBundle.mk (F := ℂ^(1 + 1)) ⟨⟨b, (v b, 0)⟩, hne b _ (hL b b _)⟩
  have hσ : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro b₀
    let t := trivializationAt ℂ^1 E b₀
    have hU : t.baseSet ∈ nhds b₀ := t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ^1 E b₀)
    refine ContinuousOn.continuousAt ?_ hU
    rw [continuousOn_iff_continuous_domRestrict]
    let τ : t.baseSet → {w : TotalSpace ℂ^(1 + 1) (E ×ᵇ Trivial B ℂ^1) // w.2 ≠ 0} := fun b =>
      ⟨⟨b.1, (L b₀ b.1 b.2 one, 0)⟩, hne b.1 _ (hL b₀ b.1 b.2)⟩
    have hτ : Continuous τ := by
      suffices hc : Continuous fun b : t.baseSet => ((⟨b.1, L b₀ b.1 b.2 one⟩ : TotalSpace ℂ^1 E),
          (⟨b.1, 0⟩ : TotalSpace ℂ^1 (Trivial B ℂ^1))) from
        Continuous.subtype_mk (continuous_induced_rng.2 hc) _
      refine Continuous.prodMk ?_ ?_
      · have h1 : Continuous fun b : t.baseSet => t.toOpenPartialHomeomorph.symm (b.1, one) :=
          t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
            (continuous_subtype_val.prodMk continuous_const) fun b => t.mem_target.2 b.2
        refine h1.congr fun b => ?_
        exact (t.mk_symm b.2 one).symm
      · exact (Trivialization.continuous_zeroSection (F := ℂ^1) (E := Trivial B ℂ^1) ℂ).comp
          continuous_subtype_val
    have he : t.baseSet.domRestrict σ = ProjectiveBundle.mk ∘ τ := by
      funext b
      refine congrArg (TotalSpace.mk b.1) ?_
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ?_
      let M := (L b₀ b.1 b.2).symm (v b.1)
      refine ⟨M 0, ?_⟩
      have h2 : M 0 • one = M := by
        ext i; rw [Subsingleton.elim i 0]; simp [one]
      have h3 : M 0 • L b₀ b.1 b.2 one = v b.1 := by
        rw [← map_smul, h2]; exact (L b₀ b.1 b.2).apply_symm_apply _
      exact Prod.ext h3 (smul_zero _)
    rw [he]
    exact continuous_coinduced_rng.comp hτ
  have hm : ∀ b, σ b ∈ {p : TotalSpace (ℙ ℂ ℂ^(1 + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1)) |
      (p.2 : ℙ ℂ (E p.proj × ℂ^1)).submodule ≤ LinearMap.ker (LinearMap.snd ℂ (E p.proj) ℂ^1)} := by
    intro b
    show (Projectivization.mk ℂ ((v b, 0) : E b × ℂ^1) _).submodule ≤ _
    rw [Projectivization.submodule_mk]
    exact (Submodule.span_singleton_le_iff_mem ((v b, 0) : E b × ℂ^1)
      (LinearMap.ker (LinearMap.snd ℂ (E b) ℂ^1))).2 rfl
  exact ⟨TopCat.ofHom ⟨fun b => ⟨σ b, hm b⟩, hσ.subtype_mk hm⟩, by ext b; rfl⟩

/-- **Every line bundle**: if `s : B → P(E)` is the section of a line bundle `E` (`P(E) = B`), then
Hatcher's relation vanishes on `P(E)` exactly when `c₁(E)` is the pullback of `c₁(γ)` along the
map `B → CP^∞` of `E ⊂ E ⊕ 1 → ℂ^∞`, which is naturality of the first Chern class.
Catalogue: ht-con-thom-class. -/
theorem map_thomRelation_eq_zero_iff (c : ChernClasses T)
    (g : FiberwiseComplexLinearInjection (F := ℂ^(1 + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity)
    (s : TopCat.of B ⟶ (projectiveThomPair 1 E).snd)
    (hs : s ≫ (projectiveThomPair 1 E).map ≫ projectiveSumOneProj 1 E = 𝟙 _) :
    ((T.A ((2 * 1 : ℕ) : ℤ)).map (incl.map (projectiveThomPair 1 E).map).op).hom
        (c.thomRelation g) = 0 ↔
      ((incl.op ⋙ T.A 2).map ((s ≫ (projectiveThomPair 1 E).map) ≫
        TopCat.ofHom g.projectivize).op).hom (c.chernClass 1 1 ComplementaryLemmas.canonicalLine) =
          c.chernClass 1 1 E := by
  let P := projectiveThomPair 1 E
  have hfac : P.map = (P.map ≫ projectiveSumOneProj 1 E) ≫ s ≫ P.map := by
    refine congrArg TopCat.ofHom (ContinuousMap.ext fun x => ?_)
    exact eq_of_proj_eq E (finrank_fiber E) x.2 (s (projectiveSumOneProj 1 E (P.map x))).2
      (congrArg (fun f => f.hom (projectiveSumOneProj 1 E (P.map x))) hs).symm
  have hsec : ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map (s ≫ P.map).op).hom (c.thomRelation g) =
      ((incl.op ⋙ T.A 2).map ((s ≫ P.map) ≫ TopCat.ofHom g.projectivize).op).hom
        (c.chernClass 1 1 ComplementaryLemmas.canonicalLine) - c.chernClass 1 1 E := by
    refine (congrArg _ (thomRelation_rank_one c E g)).trans ((map_sub _ _ _).trans ?_)
    refine congrArg₂ (· - ·) ?_ ?_
    · exact (congrArg _ (evenCupPow_one _)).trans (map_comp_apply (s ≫ P.map) _ 2 _).symm
    · refine (map_comp_apply (s ≫ P.map) (projectiveSumOneProj 1 E) _ _).symm.trans ?_
      refine (congrArg (fun f => ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map f.op).hom
        (c.chernClass 1 1 E)) hs).trans ?_
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hsec.congr_left.trans sub_eq_zero)
  · refine (map_comp_apply s P.map _ _).trans ?_
    exact (congrArg _ h).trans (map_zero _)
  · refine (congrArg (fun f => ((incl.op ⋙ T.A ((2 * 1 : ℕ) : ℤ)).map f.op).hom
      (c.thomRelation g)) hfac).trans ?_
    exact (map_comp_apply _ (s ≫ P.map) _ _).trans ((congrArg _ h).trans (map_zero _))

end LineBundle

end CharacteristicClassSplittingPrincipleSanity
