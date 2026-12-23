import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.Perm.Fin

open scoped Manifold ContDiff

universe u

namespace GlobalFamily.Sanity

/-- The class of finite discrete groups (Schwede's `Fin`). -/
def finiteGroups : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop :=
  fun K _ _ => Finite K ∧ DiscreteTopology K

/-- The class `⟨e⟩` of trivial groups. -/
def trivialGroups : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop :=
  fun K _ _ => Subsingleton K

/-- The class of groups isomorphic to `C₂` (not a global family). -/
def c2Groups : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop :=
  fun K _ _ => Nonempty (K ≃* Multiplicative (ZMod 2))

/-- `C₂` with the indiscrete topology. -/
def IndiscreteC2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : DecidableEq IndiscreteC2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteC2 := ⊤

/-- The generator of `C₂`. -/
def IndiscreteC2.gen : IndiscreteC2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- A finite discrete group is a (zero-dimensional) compact Lie group. -/
theorem isCompactLieGroup_of_finite (K : Type u) [Group K] [TopologicalSpace K] [Finite K]
    [DiscreteTopology K] : IsCompactLieGroup K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
  refine ⟨inferInstance, 0, ‹_›, ?_⟩
  exact
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- The circle group is a compact Lie group (of dimension one). -/
theorem isCompactLieGroup_circle : IsCompactLieGroup Circle :=
  ⟨inferInstance, 1, inferInstance, LieGroup.of_le (n := ω) le_top⟩

/-- The infinite discrete group `ℤ` is not a compact Lie group (it is a Lie group, not compact). -/
theorem not_isCompactLieGroup_int : ¬ IsCompactLieGroup (Multiplicative ℤ) := by
  rintro ⟨hc, -⟩
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact (Infinite.not_finite (α := ℤ)) this

/-- The finite discrete groups form a global family: Schwede's global family `Fin` of finite
groups (Global homotopy theory, Remark 4.3.21). -/
theorem isGlobalFamily_finiteGroups : IsGlobalFamily finiteGroups.{u} where
  isCompactLieGroup K _ _ h := by
    obtain ⟨_, _⟩ := h
    exact isCompactLieGroup_of_finite K
  nonempty := ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance⟩
  of_continuousMulEquiv K L _ _ _ _ e h := by
    obtain ⟨_, _⟩ := h
    exact ⟨Finite.of_equiv K e.toHomeomorph.toEquiv,
      e.symm.toHomeomorph.isEmbedding.discreteTopology⟩
  subgroup K _ _ h H _ := by
    obtain ⟨_, _⟩ := h
    exact ⟨inferInstance, inferInstance⟩
  quotient K _ _ h N _ _ := by
    obtain ⟨_, _⟩ := h
    exact ⟨Finite.of_surjective _ QuotientGroup.mk_surjective,
      discreteTopology_iff_isOpen_singleton.2 fun x => isOpen_discrete _⟩

/-- The trivial groups form a global family `⟨e⟩`. -/
theorem isGlobalFamily_trivialGroups : IsGlobalFamily trivialGroups.{u} where
  isCompactLieGroup K _ _ h := by
    have : Subsingleton K := h
    exact isCompactLieGroup_of_finite K
  nonempty := ⟨PUnit, inferInstance, inferInstance, (inferInstance : Subsingleton PUnit)⟩
  of_continuousMulEquiv K L _ _ _ _ e h := by
    have : Subsingleton K := h
    exact e.toHomeomorph.symm.toEquiv.injective.subsingleton
  subgroup K _ _ h H _ := by
    have : Subsingleton K := h
    exact (inferInstance : Subsingleton H)
  quotient K _ _ h N _ _ := by
    have : Subsingleton K := h
    exact (QuotientGroup.mk_surjective (s := N)).subsingleton

/-- The empty class is not a global family. -/
theorem not_isGlobalFamily_empty : ¬ IsGlobalFamily (fun (_ : Type) _ _ => False) :=
  fun h => by
    obtain ⟨_, _, _, h⟩ := h.nonempty
    exact h

/-- The class of all topological groups is not a global family (it contains `ℤ`). -/
theorem not_isGlobalFamily_all : ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) :=
  fun h => not_isCompactLieGroup_int (h.isCompactLieGroup _ trivial)

/-- In `C₂` with the indiscrete topology, the trivial subgroup is a trivial group but is not
closed, so it is not in `⟨e⟩ ∩ C₂`. -/
theorem bot_not_mem_restrict_indiscrete :
    (⊥ : Subgroup IndiscreteC2) ∉ restrict trivialGroups IndiscreteC2 := by
  rintro ⟨hc, -⟩
  have hne : IndiscreteC2.gen ≠ 1 := by decide
  rcases (TopologicalSpace.isOpen_top_iff _).1 hc.isOpen_compl with h | h
  · have hx : IndiscreteC2.gen ∈ ((⊥ : Subgroup IndiscreteC2) : Set IndiscreteC2)ᶜ := by
      rw [Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mem_bot]
      exact hne
    rw [h] at hx
    exact hx
  · have h1 : (1 : IndiscreteC2) ∈ ((⊥ : Subgroup IndiscreteC2) : Set IndiscreteC2)ᶜ := by
      rw [h]
      trivial
    exact h1 (Subgroup.one_mem _)

/-- `⟨e⟩(m) = {e}`: the only closed subgroup of `O(m)` that is a trivial group is `{1}`. -/
theorem orthogonal_subsingleton (m : ℕ) : orthogonal trivialGroups m = {⊥} := by
  ext H
  rw [orthogonal, mem_restrict, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have : Subsingleton H := h
    exact Subgroup.eq_bot_of_subsingleton H
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Subgroup.coe_bot]
      exact isClosed_singleton
    · exact ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩

/-- `G × K ∈ E × F` for `G ∈ E` and `K ∈ F` (`T₁` groups, as compact Lie groups are). -/
theorem prod_mem_prod (E F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) (G K : Type u)
    [Group G] [TopologicalSpace G] [T1Space G] [Group K] [TopologicalSpace K] [T1Space K]
    (hG : E G) (hK : F K) : prod E F (G × K) := by
  refine ⟨G, K, inferInstance, inferInstance, inferInstance, inferInstance, hG, hK, ⊤, ?_,
    (⊤ : Subgroup (G × K)).subtype, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_top]
    exact isClosed_univ
  · rw [Subgroup.coe_subtype]
    exact continuous_subtype_val
  · exact fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  · have ho : IsOpen ((⊤ : Subgroup (G × K)) : Set (G × K)) := by
      rw [Subgroup.coe_top]
      exact isOpen_univ
    rw [Subgroup.coe_subtype]
    exact ho.isOpenMap_subtype_val
  · rw [Subgroup.ker_subtype, Subgroup.coe_bot]
    exact isClosed_singleton

/-- The trivial group lies in `E × F` for `E = F = {C₂}`: it is the quotient of `C₂ × C₂` by
itself, although it is no product `G × K` of groups `G, K ≅ C₂`. -/
theorem punit_mem_prod_c2 : prod c2Groups c2Groups PUnit := by
  refine ⟨IndiscreteC2, IndiscreteC2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩, ⊤, ?_, 1, continuous_const,
    fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ _ => isOpen_discrete _, ?_⟩
  · rw [Subgroup.coe_top]
    exact isClosed_univ
  · have : ((1 : (⊤ : Subgroup (IndiscreteC2 × IndiscreteC2)) →* PUnit).ker :
        Set (⊤ : Subgroup (IndiscreteC2 × IndiscreteC2))) = Set.univ :=
      Set.eq_univ_of_forall fun x => MonoidHom.mem_ker.2 (Subsingleton.elim _ _)
    rw [this]
    exact isClosed_univ

/-- A compact Lie group is Hausdorff. -/
theorem t2Space_of_isCompactLieGroup (K : Type u) [Group K] [TopologicalSpace K]
    (hK : IsCompactLieGroup K) : T2Space K := by
  obtain ⟨_, n, cs, hl⟩ := hK
  have : IsTopologicalGroup K :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (((⊤ : ℕ∞)) : WithTop ℕ∞)
  have : T1Space K := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin n)) K
  infer_instance

/-- A global family is closed under `generatedBy`: `G ∈ F` and `H ∈ ⟨G⟩` give `H ∈ F`. -/
theorem mem_of_generatedBy {F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop}
    (hF : IsGlobalFamily F) {G H : Type u} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (hG : F G) (h : generatedBy G H) : F H := by
  unfold generatedBy at h
  obtain ⟨S, hS, f, hc, hs, ho, hk⟩ := h
  have h1 : F (S ⧸ f.ker) := hF.quotient _ (hF.subgroup _ hG S hS) f.ker hk
  let e0 : S ⧸ f.ker ≃* H :=
    MulEquiv.ofBijective (QuotientGroup.kerLift f)
      ⟨QuotientGroup.kerLift_injective f, fun y => by
        obtain ⟨x, hx⟩ := hs y
        exact ⟨x, hx⟩⟩
  have hcont : Continuous e0 :=
    (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel f.ker)).continuous_iff.2 hc
  have hopen : IsOpenMap e0 := by
    intro U hU
    have hU' : IsOpen ((QuotientGroup.mk : S → S ⧸ f.ker) ⁻¹' U) := hU
    have hEq : (e0 : S ⧸ f.ker → H) '' U = f '' ((QuotientGroup.mk : S → S ⧸ f.ker) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨x, hq, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [hEq]
    exact ho _ hU'
  let e : S ⧸ f.ker ≃ₜ* H :=
    { e0 with
      continuous_toFun := hcont
      continuous_invFun := (e0.toEquiv.toHomeomorphOfContinuousOpen hcont hopen).symm.continuous }
  exact hF.of_continuousMulEquiv _ _ e h1

/-- A global family is contained in its square: `H ∈ F` gives `H ∈ F × F` (as the quotient of
`H × H` by the second factor). -/
theorem self_mem_prod {F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop}
    (hF : IsGlobalFamily F) {H : Type u} [Group H] [TopologicalSpace H] (hH : F H) :
    prod F F H := by
  have : T2Space H := t2Space_of_isCompactLieGroup H (hF.isCompactLieGroup H hH)
  refine ⟨H, H, inferInstance, inferInstance, inferInstance, inferInstance, hH, hH, ?_⟩
  unfold generatedBy
  let f : (⊤ : Subgroup (H × H)) →* H :=
    (MonoidHom.fst H H).comp (⊤ : Subgroup (H × H)).subtype
  have hc : Continuous f := continuous_fst.comp continuous_subtype_val
  refine ⟨⊤, ?_, f, hc, fun h => ⟨⟨(h, h), Subgroup.mem_top _⟩, rfl⟩, ?_, ?_⟩
  · rw [Subgroup.coe_top]
    exact isClosed_univ
  · exact isOpenMap_fst.comp
      (IsOpen.isOpenMap_subtype_val (by rw [Subgroup.coe_top]; exact isOpen_univ))
  · rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hc

/-- For a global family `F`, `F × F = F` exactly when `F` is multiplicative (closed under
`G × K`). -/
theorem prod_self_iff_multiplicative {F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop}
    (hF : IsGlobalFamily F) :
    (∀ (H : Type u) [Group H] [TopologicalSpace H], prod F F H ↔ F H) ↔
      ∀ (G K : Type u) [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K],
        F G → F K → F (G × K) := by
  constructor
  · intro h G K _ _ _ _ hG hK
    have : T2Space G := t2Space_of_isCompactLieGroup G (hF.isCompactLieGroup G hG)
    have : T2Space K := t2Space_of_isCompactLieGroup K (hF.isCompactLieGroup K hK)
    exact (h _).1 (prod_mem_prod F F G K hG hK)
  · intro hm H _ _
    constructor
    · rintro ⟨G, K, _, _, _, _, hG, hK, hgen⟩
      exact mem_of_generatedBy hF (hm G K hG hK) hgen
    · exact self_mem_prod hF

/-- Degenerate: for the empty class `E`, `E × F` is empty. -/
theorem not_mem_prod_empty (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop)
    (H : Type u) [Group H] [TopologicalSpace H] :
    ¬ prod (fun (K : Type u) [Group K] [TopologicalSpace K] => False) F H := by
  rintro ⟨G, K, _, _, _, _, hE, -⟩
  exact hE

/-- In `S₃`, with `g = (0 1 2)`: `⟨(0 1)⟩^g = g⁻¹ ⟨(0 1)⟩ g = ⟨(0 2)⟩` (while
`g ⟨(0 1)⟩ g⁻¹ = ⟨(1 2)⟩`). -/
theorem conjugate_swap :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).conjugate (finRotate 3) =
      Subgroup.zpowers (Equiv.swap 0 2) := by
  rw [Subgroup.conjugate, MonoidHom.map_zpowers, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
  congr 1
  decide

/-- Agreement with `Subgroup.map`: `⟨(0 1)⟩^g` is the image of `⟨(0 1)⟩` under `x ↦ g⁻¹ x g` in
`S₃`, `g = (0 1 2)`. -/
theorem conjugate_swap_eq_map :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).conjugate (finRotate 3) =
      Subgroup.map (MulAut.conj (finRotate 3)⁻¹ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
        (Subgroup.zpowers (Equiv.swap 0 1)) :=
  rfl

/-- The conjugation isomorphism `c_g = MulEquiv.subgroupMap (MulAut.conj g⁻¹) H` lands in `H^g`
and sends `h` to `g⁻¹ h g`. -/
theorem subgroupMap_conj_apply {G : Type u} [Group G] (H : Subgroup G) (g : G) (h : H) :
    ((MulEquiv.subgroupMap (MulAut.conj g⁻¹) H : H ≃* H.conjugate g) h : G) = g⁻¹ * h * g := by
  rw [MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply, inv_inv]

/-- Degenerate: conjugating by the identity does nothing, `H^1 = H`. -/
theorem conjugate_one {G : Type u} [Group G] (H : Subgroup G) : H.conjugate 1 = H := by
  ext x
  simp [Subgroup.conjugate]

open scoped Pointwise in
/-- Agreement with Mathlib's pointwise conjugation action on subgroups:
`H^g = MulAut.conj g⁻¹ • H` (`= ConjAct.toConjAct g⁻¹ • H`). -/
theorem conjugate_eq_smul {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    H.conjugate g = MulAut.conj g⁻¹ • H := by
  rw [Subgroup.pointwise_smul_def]
  rfl

end GlobalFamily.Sanity
