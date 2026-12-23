import Canon.AlgebraicTopology.KTheory.SAlgebra
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.AcyclicComplex
import Canon.Lemmas.Covering.CircleWinding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

universe u v

open CategoryTheory Limits

noncomputable section

/-- The trivial action of `Unit` on `Bool`. -/
instance sanityUnitMulActionBool : MulAction Unit Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial action of `Unit` on the discrete space `Bool` is continuous. -/
instance sanityUnitContinuousSMulBool : ContinuousSMul Unit Bool :=
  ⟨continuous_of_discreteTopology⟩

/-- `H_n^m` contains the identity. -/
theorem ContinuousMap.isEquivariantHomotopyEquiv_id (G : Type*) [Group G] [TopologicalSpace G]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y) :
    (ContinuousMap.id Y).IsEquivariantHomotopyEquiv G y₀ := by
  dsimp only [ContinuousMap.IsEquivariantHomotopyEquiv]
  exact ⟨rfl, fun _ _ => rfl, .id Y, rfl, fun _ _ => rfl,
    ⟨.refl _, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩, ⟨.refl _, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩

/-- Non-instance: the constant self-map of the discrete based space `(Bool, false)` is a based
equivariant map but not a homotopy equivalence, so it is not in `H`. -/
theorem ContinuousMap.not_isEquivariantHomotopyEquiv_const :
    ¬ (ContinuousMap.const Bool false).IsEquivariantHomotopyEquiv Unit false := by
  intro h
  dsimp only [ContinuousMap.IsEquivariantHomotopyEquiv] at h
  obtain ⟨-, -, k, -, -, -, ⟨F, -⟩⟩ := h
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t => F (t, true)) (by fun_prop) (x := 0) (y := 1)
  simp only [F.apply_zero, F.apply_one, ContinuousMap.comp_apply, ContinuousMap.const_apply,
    ContinuousMap.id_apply, Bool.false_eq_true] at this

namespace ContinuousMap

/-- Degenerate case: at the trivial subgroup `H = ⊥` there is nothing to kill, and the identity of
`B` is a plus construction. -/
theorem isPlusConstruction_id_of_eq_bot {B : Type v} [TopologicalSpace B] (b₀ : B)
    {H : Subgroup (FundamentalGroup B b₀)} (hH : H = ⊥) :
    (ContinuousMap.id B).IsPlusConstruction b₀ H := by
  subst hH
  refine ⟨inferInstance, fun γ hγ => ?_, fun n => ?_, fun Z _ f _ => ⟨f, .refl f, fun g' hg' => hg'⟩⟩
  · rw [Subgroup.mem_bot] at hγ
    rw [hγ, map_one]
  · rw [TopCat.ofHom_id]
    infer_instance

/-- Non-instance: if `H` contains a non-trivial element `γ`, the identity of `B` is not a plus
construction at `H` (it does not kill `γ`). -/
theorem not_isPlusConstruction_id {B : Type v} [TopologicalSpace B] (b₀ : B)
    {H : Subgroup (FundamentalGroup B b₀)} {γ : FundamentalGroup B b₀} (hγ : γ ∈ H)
    (hne : γ ≠ 1) : ¬ (ContinuousMap.id B).IsPlusConstruction b₀ H := by
  rintro ⟨-, h, -⟩
  have hid : FundamentalGroup.map (ContinuousMap.id B) b₀ γ = γ :=
    Quotient.inductionOn γ fun _ => rfl
  exact hne (hid.symm.trans (h γ hγ))

end ContinuousMap

namespace ComplementaryLemmas.PlusConstruction

open ContinuousMap

variable {B P P' : Type v} [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace P'] {b₀ : B}
  {H : Subgroup (FundamentalGroup B b₀)} {q : C(B, P)} {q' : C(B, P')}

/-- Two plus constructions at `H` are homotopy equivalent under `B`. -/
theorem exists_homotopyEquiv (h : q.IsPlusConstruction b₀ H) (h' : q'.IsPlusConstruction b₀ H) :
    ∃ e : P ≃ₕ P', (e.toFun.comp q).Homotopic q' := by
  obtain ⟨-, hq, -, hu⟩ := h
  obtain ⟨-, hq', -, hu'⟩ := h'
  obtain ⟨a, ha, -⟩ := hu P' q' hq'
  obtain ⟨b, hb, -⟩ := hu' P q hq
  obtain ⟨c, -, hc⟩ := hu P q hq
  obtain ⟨c', -, hc'⟩ := hu' P' q' hq'
  exact ⟨⟨a, b, (hc _ (((Homotopic.refl b).comp ha).trans hb)).trans (hc (.id P) (.refl q)).symm,
    (hc' _ (((Homotopic.refl a).comp hb).trans ha)).trans (hc' (.id P') (.refl q')).symm⟩, ha⟩

/-- If `π₁(B, b₀)` is commutative, its only perfect subgroup is trivial and a plus construction is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_of_commutative (h : q.IsPlusConstruction b₀ H)
    (hB : ∀ a b : FundamentalGroup B b₀, a * b = b * a) : ∃ e : B ≃ₕ P, e.toFun.Homotopic q := by
  have := h.1
  have hH : H = ⊥ := by
    rw [← Subgroup.commutator_eq_self (H := H), Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact fun a _ => Subgroup.mem_centralizer_iff.2 fun b _ => hB b a
  exact exists_homotopyEquiv (isPlusConstruction_id_of_eq_bot b₀ hH) h

/-- Non-example: collapsing the circle to a point kills its fundamental group, but is not a plus
construction. -/
theorem not_isPlusConstruction_circle (H : Subgroup (FundamentalGroup UnitAddCircle 0)) :
    ¬ (const UnitAddCircle PUnit.unit).IsPlusConstruction 0 H := by
  intro h
  have hinj := (AddCircle.isAddQuotientCoveringMap_coe
    (1 : ℝ)).fundamentalGroupToMulOpposite_injective (e := UnitAddCircle.lineBase)
  obtain ⟨e, -⟩ := exists_homotopyEquiv_of_commutative h fun a b => hinj (by
    rw [map_mul, map_mul]
    exact MulOpposite.unop_injective (mul_comm _ _))
  have := e.contractibleSpace
  let P : Path (0 : ℝ) 1 := ⟨⟨fun t => t, continuous_subtype_val⟩, rfl, rfl⟩
  have h₁ := UnitAddCircle.winding_of_lift (m := 1) Int.cast_one.symm
    ((P.map (AddCircle.continuous_mk' 1)).cast rfl (AddCircle.coe_period 1).symm) P fun _ => rfl
  rw [Subsingleton.elim (FundamentalGroup.fromPath _) 1, map_one] at h₁
  exact absurd (Multiplicative.ofAdd.injective h₁) (by decide)

/-- Example: there is a complex with the homology of a point whose fundamental group is perfect but
not trivial, and collapsing it to a point is the plus construction at the whole group. -/
theorem exists_isPlusConstruction_const : ∃ (B : Type v) (_ : TopologicalSpace B) (b₀ : B),
    Nontrivial (FundamentalGroup B b₀) ∧ (const B PUnit.unit.{v + 1}).IsPlusConstruction b₀ ⊤ := by
  obtain ⟨B, _, b₀, h, hp, hH, hu⟩ :=
    exists_acyclic_isPerfect.{v, v} (ModuleCat.of ℤ (ULift.{v} ℤ))
  exact ⟨B, _, b₀, h, Group.IsPerfect.top_iff.2 hp, fun γ _ => Subsingleton.elim _ _, hH,
    fun Z _ f hf => hu Z f fun γ => hf γ trivial⟩

end ComplementaryLemmas.PlusConstruction

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `Σ^∞` preserves identities: `Σ^∞(1_Y) = 1`. -/
theorem SuspensionSpectrum.map_id {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) (h : ContinuousMap.id Y y₀ = y₀) :
    E.map (ContinuousMap.id Y) h = 𝟙 E.spectrum := by
  unfold SuspensionSpectrum.map
  exact (E.universal _ _).unique (E.universal _ _).exists.choose_spec
    fun V => ContinuousMap.ext fun _ => rfl

/-- `Σ^∞` preserves composition: `Σ^∞(f ∘ g) = Σ^∞f ∘ Σ^∞g`. -/
theorem SuspensionSpectrum.map_comp {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) (f g : C(Y, Y)) (hf : f y₀ = y₀) (hg : g y₀ = y₀)
    (hfg : f.comp g y₀ = y₀) :
    E.map (f.comp g) hfg = E.map g hg ≫ E.map f hf := by
  have key : ∀ (k : C(Y, Y)) (hk : k y₀ = y₀) V p,
      (E.map k hk).hom.map V (E.unit.map V p) = E.unit.map V (p.1, k p.2) := fun k hk V p =>
    DFunLike.congr_fun ((E.universal E.spectrum _).exists.choose_spec V) p
  refine (E.universal E.spectrum _).unique (E.universal E.spectrum _).exists.choose_spec
    fun V => ContinuousMap.ext fun p => ?_
  change (E.map f hf).hom.map V ((E.map g hg).hom.map V (E.unit.map V p)) = _
  rw [key, key]
  rfl

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃} {R : L.SAlgebra}

/-- `L_n^m` sends the identity of `⋁_n Σ^m G₊` to the identity of `S ∧_𝕃 𝕃Σ^∞Y`. -/
theorem LSmashStructure.comparisonMap_id (G : Type*) [Group G] [TopologicalSpace G]
    {Y : Type v} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) :
    L.comparisonMap G E ⟨ContinuousMap.id Y, ContinuousMap.isEquivariantHomotopyEquiv_id G y₀⟩ =
      𝟙 _ := by
  unfold LSmashStructure.comparisonMap
  rw [SuspensionSpectrum.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- `L_n^m` is multiplicative: `L(f ∘ g) = L f ∘ L g`. -/
theorem LSmashStructure.comparisonMap_comp (G : Type*) [Group G] [TopologicalSpace G]
    {Y : Type v} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀)
    (f g h : {f : C(Y, Y) // f.IsEquivariantHomotopyEquiv G y₀}) (hfg : h.1 = f.1.comp g.1) :
    L.comparisonMap G E h = L.comparisonMap G E g ≫ L.comparisonMap G E f := by
  obtain ⟨h, hh⟩ := h
  obtain rfl : h = f.1.comp g.1 := hfg
  unfold LSmashStructure.comparisonMap
  rw [SuspensionSpectrum.map_comp E f.1 g.1 f.2.1 g.2.1, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

/-- Every finite wedge of copies of `Sm` lies in `W^m`. -/
theorem LSmashStructure.wedgeSphereClass_wedge (Sm : R.Mod) {n : ℕ}
    (w : ColimitCocone (Discrete.functor fun _ : Fin n => Sm)) :
    L.wedgeSphereClass Sm w.cocone.pt := by
  unfold LSmashStructure.wedgeSphereClass
  exact ⟨n, w, ⟨Iso.refl _⟩⟩

/-- `W^m` is closed under weak equivalences `M → N` (not only isomorphisms of `R`-modules). -/
theorem LSmashStructure.wedgeSphereClass_of_weakEquivalence (Sm : R.Mod) {M N : R.Mod}
    (f : M ⟶ N) (hf : LSmashStructure.SAlgebra.Mod.weakEquivalences R f)
    (hN : L.wedgeSphereClass Sm N) : L.wedgeSphereClass Sm M := by
  unfold LSmashStructure.wedgeSphereClass at hN ⊢
  obtain ⟨n, w, ⟨e⟩⟩ := hN
  have := MorphismProperty.Q_inverts _ f hf
  exact ⟨n, w, ⟨asIso ((LSmashStructure.SAlgebra.Mod.weakEquivalences R).Q.map f) ≪≫ e⟩⟩

/-- Degenerate case: `M_0R = 𝓜_R(∨_0 S_R, ∨_0 S_R)` is a point (the empty wedge is initial). -/
theorem LSmashStructure.matrixSpace_subsingleton (w : L.SphereWedge R 0) :
    Subsingleton (L.matrixSpace R w) :=
  ⟨fun _ _ => w.isColimit.hom_ext fun ⟨j⟩ => j.elim0⟩

/-- A map into `M_nR` is continuous iff all its level components `T → C(M_V, M_V)` are. -/
theorem LSmashStructure.continuous_matrixSpace_iff {n : ℕ} (w : L.SphereWedge R n)
    {T : Type*} [TopologicalSpace T] (g : T → L.matrixSpace R w) :
    Continuous g ↔
      ∀ V, Continuous fun t => (g t : w.cocone.pt ⟶ w.cocone.pt).hom.hom.f.hom.map V :=
  continuous_induced_rng.trans
    (continuous_induced_rng.trans (continuous_induced_rng.trans continuous_pi_iff))

variable {w : ∀ n, L.SphereWedge R n}

/-- Non-instance: `W` excludes the unique `R`-map `∨_0 S_R → ∨_1 S_R`, so has no morphism
`⟨0⟩ → ⟨1⟩`, as soon as some `R`-endomorphism `g` of `∨_1 S_R` moves an element of
`π_k((∨_1 S_R)_V, *)` (e.g. a null map of `S_R` when that group is nontrivial): a weak equivalence
out of the initial wedge would force every such `g` to act as the identity. -/
theorem LSmashStructure.WedgeCategory.isEmpty_hom_zero_one
    (g : (w 1).cocone.pt ⟶ (w 1).cocone.pt) (V : 𝕌) (k : ℕ)
    (γ : HomotopyGroup (Fin k) _ ((w 1).cocone.pt.obj.carrier.A.obj.base V))
    (hγ : Prespectrum.Hom.mapHomotopyGroup g.hom.hom.f.hom V (Fin k) _ _
      (g.hom.hom.f.hom.map_base V) γ ≠ γ) :
    IsEmpty ((⟨0⟩ : L.WedgeCategory R w) ⟶ ⟨1⟩) := by
  refine ⟨fun e => hγ ?_⟩
  have hsurj : ∀ y (h : e.1.hom.hom.f.hom.map V ((w 0).cocone.pt.obj.carrier.A.obj.base V) = y),
      Function.Surjective (Prespectrum.Hom.mapHomotopyGroup e.1.hom.hom.f.hom V (Fin k) _ y h) := by
    rintro _ rfl
    exact (e.2 V k _).2
  obtain ⟨δ, rfl⟩ := hsurj _ (e.1.hom.hom.f.hom.map_base V) γ
  have heg : e.1 ≫ g = e.1 := (w 0).isColimit.hom_ext fun ⟨j⟩ => j.elim0
  have hcongr : ∀ (f₁ f₂ : (w 0).cocone.pt ⟶ (w 1).cocone.pt), f₁ = f₂ → ∀ y h₁ h₂,
      Prespectrum.Hom.mapHomotopyGroup f₁.hom.hom.f.hom V (Fin k) _ y h₁ δ =
        Prespectrum.Hom.mapHomotopyGroup f₂.hom.hom.f.hom V (Fin k) _ y h₂ δ := by
    rintro _ _ rfl _ _ _
    rfl
  refine Eq.trans ?_ (hcongr _ _ heg _ ((e.1 ≫ g).hom.hom.f.hom.map_base V) _)
  induction δ using Quotient.inductionOn'
  rfl

/-- Degenerate case: there is at most one morphism of `W` out of the empty wedge. -/
theorem LSmashStructure.WedgeCategory.subsingleton_hom_zero (b : L.WedgeCategory R w) :
    Subsingleton ((⟨0⟩ : L.WedgeCategory R w) ⟶ b) :=
  ⟨fun _ _ => Subtype.ext ((w 0).isColimit.hom_ext fun ⟨j⟩ => j.elim0)⟩

/-- The permutation of the summands of `∨_n S_R` by any `σ` is monomial. -/
theorem LSmashStructure.isMonomial_perm {n : ℕ} (w : L.SphereWedge R n)
    (σ : Equiv.Perm (Fin n)) : L.IsMonomial R w w
      (w.isColimit.desc (Cofan.mk w.cocone.pt fun i => w.cocone.ι.app ⟨σ i⟩)) := by
  unfold LSmashStructure.IsMonomial
  exact ⟨σ, fun _ => 𝟙 _, fun i => (w.isColimit.fac _ ⟨i⟩).trans (Category.id_comp _).symm⟩

/-- `V(S_R, S_R) = W(S_R, S_R)`: every `W`-endomorphism of the one-summand wedge is monomial,
with an arbitrary (not necessarily identity) entry. -/
theorem LSmashStructure.WedgeCategory.monomial_rankOne
    (f : (⟨1⟩ : L.WedgeCategory R w) ⟶ ⟨1⟩) : LSmashStructure.WedgeCategory.monomial f := by
  let r := (w 1).isColimit.desc (Cofan.mk (L.sphereRModule R) fun _ => 𝟙 _)
  have hr : r ≫ (w 1).cocone.ι.app ⟨0⟩ = 𝟙 _ := (w 1).isColimit.hom_ext fun ⟨j⟩ => by
    obtain rfl := Subsingleton.elim j 0
    simp only [r, Cofan.mk_pt, IsColimit.fac_assoc, Cofan.mk_ι_app, Category.comp_id]
    exact Category.id_comp _
  dsimp only [LSmashStructure.WedgeCategory.monomial, LSmashStructure.IsMonomial]
  refine ⟨Equiv.refl _, fun _ => (w 1).cocone.ι.app ⟨0⟩ ≫ f.1 ≫ r, fun i => ?_⟩
  obtain rfl := Subsingleton.elim i 0
  simp only [Equiv.refl_apply, Category.assoc, hr, Category.comp_id]

/-- Degenerate case: every map `∨_0 S_R → ∨_0 S_R` (the empty matrix) is monomial. -/
theorem LSmashStructure.isMonomial_of_rank_zero (a b : L.SphereWedge R 0)
    (f : a.cocone.pt ⟶ b.cocone.pt) : L.IsMonomial R a b f :=
  ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩

/-- Non-instance: a monomial map `∨_m S_R → ∨_n S_R` forces `m = n` (no monomial `m × n` matrix
with `m ≠ n`). -/
theorem LSmashStructure.IsMonomial.rank_eq {m n : ℕ} {a : L.SphereWedge R m}
    {b : L.SphereWedge R n} {f : a.cocone.pt ⟶ b.cocone.pt} (hf : L.IsMonomial R a b f) :
    m = n := by
  obtain ⟨σ, -, -⟩ := hf
  simpa only [Fintype.card_fin] using Fintype.card_congr σ

/-- Non-instance: a self-map of `S_R` that is not a weak equivalence is not in `R^×`, so `R^×` is a
proper submonoid of `End S_R` as soon as such a map exists. -/
theorem LSmashStructure.sphereUnits_ne_top (f : End (L.sphereRModule R))
    (hf : ¬ Spectrum.IsWeakEquivalence (f : L.sphereRModule R ⟶ _).hom.hom.f) :
    L.sphereUnits R ≠ ⊤ := fun h =>
  hf (show f ∈ L.sphereUnits R from h ▸ Submonoid.mem_top f)

end CoordinateFree
