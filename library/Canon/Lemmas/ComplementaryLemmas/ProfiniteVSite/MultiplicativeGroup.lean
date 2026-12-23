import Canon.AlgebraicGeometry.Perfectoid.Diamond.HyperbolicLocalization
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.Proper
import Mathlib.Topology.Algebra.Field

/-!
# The multiplicative group over profinite sets

For a topological field `K`, the group `𝔾_m` on the v-site of profinite sets (`S ↦ C(S, K)ˣ`) with
its action on itself over the point.  Multiplication by `q ∈ Kˣ` and a compact open `W ⊆ Kˣ` whose
translates `qᵐ W` cover `Kˣ` form a `TranslationDomain`.
-/

open CategoryTheory Opposite Limits Topology AlgebraicGeometry.Perfectoid PerfdData

namespace ComplementaryLemmas.ProfiniteVSite

variable (K : Type) [TopologicalSpace K] [Field K] [IsTopologicalDivisionRing K]

/-- The multiplicative group: the units of `C(S, K)`. -/
def gm : Profinite.{0}ᵒᵖ ⥤ Type where
  obj S := ((perfdData K).ring.obj S)ˣ
  map f := TypeCat.ofHom (Units.map ((perfdData K).ring.map f).hom.toMonoidHom)

/-- `𝔾_m ⟶ pt`. -/
abbrev toPt : gm K ⟶ pt where
  app _ := TypeCat.ofHom fun _ ↦ ⟨⟩

variable {K}

/-- The value at `t` of a section of `𝔾_m` over `S`. -/
def val {S : Profinite.{0}} (u : (gm K).obj (op S)) (t : S) : K :=
  DFunLike.coe (F := C(S, K)) u.1 t

theorem continuous_val {S : Profinite.{0}} (u : (gm K).obj (op S)) : Continuous (val u) :=
  map_continuous (F := C(S, K)) u.1

theorem val_map {S T : Profinite.{0}} (f : T ⟶ S) (u : (gm K).obj (op S)) (t : T) :
    val ((gm K).map f.op u) t = val u (f t) :=
  rfl

theorem val_ne_zero {S : Profinite.{0}} (u : (gm K).obj (op S)) (t : S) : val u t ≠ 0 := by
  intro h
  have : val u t * DFunLike.coe (F := C(S, K)) u.inv t = 1 :=
    congrArg (fun a : C(S, K) ↦ a t) u.val_inv
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem val_ext {S : Profinite.{0}} {u v : (gm K).obj (op S)} (h : ∀ t, val u t = val v t) :
    u = v :=
  Units.ext (DFunLike.ext (F := C(S, K)) _ _ h)

/-- The section of `𝔾_m` given by a continuous function without zeros. -/
noncomputable def ofVal {S : Profinite.{0}} (a : C(S, K)) (ha : ∀ t, a t ≠ 0) :
    (gm K).obj (op S) where
  val := a
  inv := (⟨fun t ↦ (a t)⁻¹, a.continuous.inv₀ ha⟩ : C(S, K))
  val_inv := ContinuousMap.ext fun t ↦ mul_inv_cancel₀ (ha t)
  inv_val := ContinuousMap.ext fun t ↦ inv_mul_cancel₀ (ha t)

variable (K) in
/-- The sections of `𝔾_m` with values in `A`. -/
def locus (A : Set K) : Subfunctor (gm K) where
  obj S := {u | ∀ t : S.unop, val u t ∈ A}
  map f _ hu t := hu (f.unop t)

theorem isOpenSubfunctor_locus {A : Set K} (hA : IsOpen A) :
    (perfdData K).IsOpenSubfunctor (locus K A) :=
  fun _ u ↦ ⟨val u ⁻¹' A, hA.preimage (continuous_val u),
    fun _ _ ↦ ⟨fun h ↦ Set.range_subset_iff.2 h, fun h t ↦ h ⟨t, rfl⟩⟩⟩

theorem sheafify_iSup_locus {ι : Type*} {A : ι → Set K} (hA : ∀ i, IsClopen (A i)) :
    (⨆ i, locus K (A i)).sheafify (perfdData K).vTopology = locus K (⋃ i, A i) := by
  ext S u
  constructor
  · intro hu t
    obtain ⟨ι, _, X, g, hg, hs⟩ := exists_finite_of_mem_vTopology hu
    obtain ⟨k, x, rfl⟩ := hs t
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le (hg k))
    exact Set.mem_iUnion.2 ⟨i, hi x⟩
  · intro hu
    have hc (i : ι) : IsClopen (val u ⁻¹' A i) := (hA i).preimage (continuous_val u)
    have (i : ι) : CompactSpace (val u ⁻¹' A i) := isCompact_iff_compactSpace.1 (hc i).1.isCompact
    let f (i : ι) : Profinite.of (val u ⁻¹' A i) ⟶ S.unop :=
      CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
    have hf : Presieve.ofArrows _ f ∈ (perfdData K).vPrecoverage.coverings S.unop := by
      refine .inl ⟨?_, fun t ↦ ?_⟩
      · rintro _ _ ⟨i⟩
        exact (hc i).2.isOpenEmbedding_subtypeVal
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hu t)
        exact ⟨_, f i, ⟨i⟩, ⟨t, hi⟩, rfl⟩
    refine (perfdData K).vTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hf)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨i, fun t ↦ t.2⟩)

/-- `{x ∈ 𝔾_m : x ∈ A}` is quasicompact for a compact `A ⊆ Kˣ`. -/
theorem isQuasiCompact_locus [T2Space K] [TotallyDisconnectedSpace K] {A : Set K}
    (hA : IsCompact A) (h0 : 0 ∉ A) : (perfdData K).IsQuasiCompact (locus K A).toFunctor := by
  have := isCompact_iff_compactSpace.1 hA
  refine isQuasiCompact_of_forall_exists (X := Profinite.of A)
    ⟨ofVal ⟨Subtype.val, continuous_subtype_val⟩ fun a h ↦ h0 (h ▸ a.2), fun a ↦ a.2⟩
    fun T u ↦ ⟨CompHausLike.ofHom _ ⟨fun t ↦ ⟨val u.1 t, u.2 t⟩,
      (continuous_val u.1).subtype_mk _⟩, Subtype.ext (val_ext fun t ↦ rfl)⟩

theorem isQuasiSeparatedMap_toPt [T2Space K] : (perfdData K).IsQuasiSeparatedMap (toPt K) := by
  intro X s _
  let z := s.app (op X) (𝟙 X)
  let a : (gm K).obj (op X) := (pullback.fst (toPt K) (toPt K)).app _ z
  let b : (gm K).obj (op X) := (pullback.snd (toPt K) (toPt K)).app _ z
  have hz {T : Profinite.{0}} (h : T ⟶ X) :
      s.app (op T) h = (pullback (toPt K) (toPt K)).map h.op z :=
    (congrArg (s.app (op T)) (Category.comp_id h).symm).trans (NatTrans.naturality_apply s h.op _)
  have hza {T : Profinite.{0}} (h : T ⟶ X) :
      (pullback.fst (toPt K) (toPt K)).app _ (s.app (op T) h) = (gm K).map h.op a := by
    rw [hz, NatTrans.naturality_apply]
  have hzb {T : Profinite.{0}} (h : T ⟶ X) :
      (pullback.snd (toPt K) (toPt K)).app _ (s.app (op T) h) = (gm K).map h.op b := by
    rw [hz, NatTrans.naturality_apply]
  have hd₁ {T : Profinite.{0}} (u : (gm K).obj (op T)) : (pullback.fst (toPt K) (toPt K)).app _
      ((pullback.diagonal (toPt K)).app _ u) = u := by
    rw [← NatTrans.comp_app_apply, pullback.diagonal_fst]; rfl
  have hd₂ {T : Profinite.{0}} (u : (gm K).obj (op T)) : (pullback.snd (toPt K) (toPt K)).app _
      ((pullback.diagonal (toPt K)).app _ u) = u := by
    rw [← NatTrans.comp_app_apply, pullback.diagonal_snd]; rfl
  let E : Set X := {x | val a x = val b x}
  have : CompactSpace E := isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_val a) (continuous_val b)).isCompact
  let i : Profinite.of E ⟶ X := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  have hi : yonedaEquiv.symm ((gm K).map i.op a) ≫ pullback.diagonal (toPt K) =
      yoneda.map i ≫ s := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change _ = s.app _ (𝟙 _ ≫ i)
    rw [Category.id_comp]
    refine pullback_ext ?_ ?_
    · rw [hd₁, hza]
    · rw [hd₂, hzb]
      exact val_ext fun t ↦ t.2
  refine isQuasiCompact_of_forall_exists (X := Profinite.of E)
    (yonedaEquiv (pullback.lift _ _ hi)) fun T w ↦ ?_
  let h : T ⟶ X := (pullback.snd (pullback.diagonal (toPt K)) s).app _ w
  have hw := congrArg (fun φ ↦ φ.app _ w)
    (pullback.condition (f := pullback.diagonal (toPt K)) (g := s))
  simp only [NatTrans.comp_app_apply] at hw
  have h₁ := (hd₁ _).symm.trans ((congrArg _ hw).trans (hza h))
  have h₂ := (hd₂ _).symm.trans ((congrArg _ hw).trans (hzb h))
  refine ⟨CompHausLike.ofHom _ ⟨fun t ↦ ⟨h t, congrArg (val · t) (h₁.symm.trans h₂)⟩,
    (ConcreteCategory.hom h).continuous.subtype_mk _⟩, pullback_ext ?_ ?_⟩
  · rw [NatTrans.naturality_apply, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    exact Eq.trans (val_ext fun t ↦ rfl) h₁.symm
  · rw [NatTrans.naturality_apply, ← yonedaEquiv_comp, pullback.lift_snd]
    exact ConcreteCategory.hom_ext (C := Profinite) _ _ fun t ↦ rfl

variable (K) in
/-- On this site `Spa(R, R°) ⟶ Spa(R, R⁺)` is the identity. -/
def idLocus : (perfdData K).PowerBoundedLocus where
  obj X := X
  ι X := 𝟙 X
  isAffinoid h := h
  isIso_ring X := by rw [op_id, CategoryTheory.Functor.map_id]; infer_instance
  isEmbedding X := by rw [CategoryTheory.Functor.map_id]; exact .id
  minimal {X Y} g _ _ hg := by
    have hb := (ConcreteCategory.bijective_of_isIso ((perfdData K).ring.map g.op))
    have hi : Function.Injective g := by
      intro x y h
      by_contra hxy
      obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated hxy
      obtain ⟨a, ha⟩ := hb.2 (LocallyConstant.charFn K hU : C(Y, K))
      have h' (t : Y) : DFunLike.coe (F := C(X, K)) a (g t) = LocallyConstant.charFn K hU t :=
        congrArg (fun a : C(Y, K) ↦ a t) ha
      have := (h' x).symm.trans ((congrArg _ h).trans (h' y))
      rw [(LocallyConstant.charFn_eq_one K x hU).2 hx,
        (LocallyConstant.charFn_eq_zero K y hU).2 hy] at this
      exact one_ne_zero this
    have hs : Function.Surjective g := by
      intro x
      by_contra hx
      have hr : IsClosed (Set.range g) :=
        (isCompact_range (ConcreteCategory.hom g).continuous).isClosed
      obtain ⟨U, hU, hxU, hUr⟩ := compact_exists_isClopen_in_isOpen hr.isOpen_compl hx
      have := hb.1 (a₁ := (LocallyConstant.charFn K hU : C(X, K))) (a₂ := 0) <|
        ContinuousMap.ext fun t ↦ (LocallyConstant.charFn_eq_zero K (g t) hU).2
          fun h ↦ hUr h ⟨t, rfl⟩
      exact one_ne_zero (((LocallyConstant.charFn_eq_one K x hU).2 hxU).symm.trans
        (congrArg (fun a : C(X, K) ↦ a x) this))
    have := CompHausLike.isIso_of_bijective g ⟨hi, hs⟩
    exact ⟨inv g, IsIso.inv_hom_id g⟩

theorem isPartiallyProper_toPt [T2Space K] : (idLocus K).IsPartiallyProper (toPt K) :=
  ⟨isQuasiSeparatedMap_toPt, fun _ _ a _ _ ↦ ⟨a, ⟨(gm K).map_id_apply _ a, rfl⟩,
    fun c hc ↦ ((gm K).map_id_apply _ c).symm.trans hc.1⟩⟩

variable (K) in
/-- The action of `𝔾_m` on itself. -/
def selfAction : GmAction (perfdData K) (toPt K) where
  act S := inferInstanceAs (MulAction ((perfdData K).ring.obj S)ˣ ((perfdData K).ring.obj S)ˣ)
  map_smul f t u := map_mul (Units.map ((perfdData K).ring.map f).hom.toMonoidHom) t u
  app_smul _ _ _ := rfl

/-- The constant section `q` of `𝔾_m`. -/
def const (q : Kˣ) (S : Profinite.{0}ᵒᵖ) : ((perfdData K).ring.obj S)ˣ :=
  Units.map (algebraMap K C(S.unop, K)).toMonoidHom q

variable (K) in
/-- The automorphisms `u ↦ q u` of `𝔾_m`. -/
def mulAut : Kˣ →* Aut (gm K) where
  toFun q :=
    { hom := { app S := TypeCat.ofHom fun u : ((perfdData K).ring.obj S)ˣ ↦ const q S * u }
      inv := { app S := TypeCat.ofHom fun u : ((perfdData K).ring.obj S)ˣ ↦ const q⁻¹ S * u }
      hom_inv_id := by
        ext S u
        exact val_ext fun t ↦ Units.inv_mul_cancel_left q (val u t)
      inv_hom_id := by
        ext S u
        exact val_ext fun t ↦ Units.mul_inv_cancel_left q (val u t) }
  map_one' := by
    ext S u
    exact val_ext fun t ↦ one_mul (val u t)
  map_mul' q r := by
    ext S u
    exact val_ext fun t ↦ mul_assoc (q : K) r (val u t)

theorem preimage_locus (q : Kˣ) (W : Set K) (m : ℤ) :
    (locus K W).preimage (mulAut K q ^ m).hom = locus K {x | (q ^ m : Kˣ) * x ∈ W} := by
  rw [← map_zpow]
  rfl

/-- The sections of `𝔾_m` with values in `⋃_{m ≥ -n} qᵐ W`. -/
theorem sheafify_translates (q : Kˣ) {W : Set K} (hW : IsClopen W) (n : ℕ) :
    (⨆ (m : ℤ) (_ : -(n : ℤ) ≤ m), (locus K W).preimage (mulAut K q ^ (-m)).hom).sheafify
        (perfdData K).vTopology =
      locus K {x | ∃ m : ℤ, -(n : ℤ) ≤ m ∧ (q ^ (-m) : Kˣ) * x ∈ W} := by
  simp only [preimage_locus]
  rw [iSup_subtype', sheafify_iSup_locus
    (A := fun m : {m : ℤ // -(n : ℤ) ≤ m} ↦ {x : K | (q ^ (-m.1) : Kˣ) * x ∈ W})
    fun m ↦ hW.preimage (continuous_const_mul _)]
  congr 1
  ext x
  simp

/-- `𝔾_m` over the point, with multiplication by `q` and a compact open `W ⊆ Kˣ` whose translates
`qᵐ W` cover `Kˣ`. -/
def translationDomain [T2Space K] [TotallyDisconnectedSpace K] (q : Kˣ) {W : Set K}
    (hW : IsClopen W) (hc : IsCompact W) (h0 : 0 ∉ W)
    (hq : ∀ x : K, x ≠ 0 → ∃ m : ℤ, (q ^ (-m) : Kˣ) * x ∈ W) :
    TranslationDomain (perfdData K) (idLocus K) (toPt K) where
  isPartiallyProper := isPartiallyProper_toPt
  γ := mulAut K q
  hom_comp := rfl
  V := locus K W
  isOpen := isOpenSubfunctor_locus hW.isOpen
  isQuasiCompact := isQuasiCompact_locus hc h0
  isOpen_translates n := by
    rw [sheafify_translates q hW]
    refine isOpenSubfunctor_locus ?_
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact isOpen_iUnion fun m ↦ isOpen_const.inter (hW.isOpen.preimage (continuous_const_mul _))
  iSup_translates := by
    simp only [preimage_locus]
    rw [sheafify_iSup_locus (A := fun m : ℤ ↦ {x : K | (q ^ (-m) : Kˣ) * x ∈ W})
      fun m ↦ hW.preimage (continuous_const_mul _)]
    exact eq_top_iff.2 fun S u _ t ↦ Set.mem_iUnion.2 (hq _ (val_ne_zero u t))

end ComplementaryLemmas.ProfiniteVSite
