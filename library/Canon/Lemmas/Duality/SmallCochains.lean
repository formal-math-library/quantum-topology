/-
Small simplices for singular cochains and two open sets.
-/
import Canon.Lemmas.Duality.Support

/-!
# Small simplices for cochains

Let `A` and `B` be open subsets of a space `X`.  The cochains of `X` that vanish on `A` and on
`B` and the cochains that vanish on `A ∪ B` have the same cohomology; in terms of cochains:

* `AlgebraicTopology.exists_isVanishingOn_coboundary_union`: a cochain whose coboundary vanishes
  on `A` and on `B` can be changed by a cochain vanishing on `A` and on `B` so that its
  coboundary vanishes on `A ∪ B`;
* `AlgebraicTopology.isVanishingOn_union_of_isVanishingOn_zero`,
  `AlgebraicTopology.exists_isVanishingOn_sub_coboundary_union`: a cochain that vanishes on `A`
  and on `B` and whose coboundary vanishes on `A ∪ B` is, up to a cochain vanishing on `A ∪ B`,
  the coboundary of a cochain vanishing on `A` and on `B` (in degree zero it vanishes on
  `A ∪ B`).

Both come from the homotopy operator of the theorem on small simplices, applied on the subspace
`A ∪ B`.  The versions `…_of_isOpen_preimage` ask only that `A` and `B` be open in the subspace
`A ∪ B`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace AlgebraicTopology

section Operator

variable {W : Type u} [TopologicalSpace W] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The value of a coboundary on a simplex is the value of the cochain on the boundary of the
simplex. -/
theorem singularCoboundary_apply_eq_linearCombination (k : ℕ) (φ : singularCochain W A k)
    (τ : (TopCat.toSSet.obj (TopCat.of W)) _⦋k + 1⦌) :
    singularCoboundary R W A k φ τ =
      Finsupp.linearCombination ℤ φ (singularChainBoundary W (k + 1) (Finsupp.single τ 1)) := by
  rw [← linearCombination_singularCoboundary_eq (R := R), Finsupp.linearCombination_single,
    one_smul]

/-- The cochain `σ ↦ φ (D σ)` obtained from a cochain `φ` of degree `k + 1` and an operator `D`
from `k`-chains to `(k + 1)`-chains. -/
def cochainComp {k : ℕ} (φ : singularCochain W A (k + 1))
    (D : singularChain W k →ₗ[ℤ] singularChain W (k + 1)) : singularCochain W A k :=
  fun σ => Finsupp.linearCombination ℤ φ (D (Finsupp.single σ 1))

/-- The value of `σ ↦ φ (D σ)` on a chain `c` is the value of `φ` on `D c`. -/
theorem linearCombination_cochainComp {k : ℕ} (φ : singularCochain W A (k + 1))
    (D : singularChain W k →ₗ[ℤ] singularChain W (k + 1)) (c : singularChain W k) :
    Finsupp.linearCombination ℤ (cochainComp φ D) c = Finsupp.linearCombination ℤ φ (D c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s a =>
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one s a, map_smul, map_smul]
    rfl

variable (𝒰 : Set (Set W))

/-- A cochain vanishes on the simplices that are small for a family `𝒰` of subsets: those whose
image lies in a member of `𝒰`. -/
def IsVanishingOnSmall {k : ℕ} (φ : singularCochain W A k) : Prop :=
  ∀ σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋k⦌,
    (∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌) σ) ⊆ V) → φ σ = 0

variable {𝒰}

/-- A cochain vanishing on the small simplices takes the value zero on every chain of small
simplices. -/
theorem IsVanishingOnSmall.linearCombination_eq_zero {k : ℕ} {φ : singularCochain W A k}
    (hφ : IsVanishingOnSmall 𝒰 φ) {c : singularChain W k}
    (hc : ∀ τ ∈ c.support,
      ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋k⦌) τ) ⊆ V) :
    Finsupp.linearCombination ℤ φ c = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun τ hτ => by rw [hφ τ (hc τ hτ), smul_zero]

/-- **Small simplices for cochains, absolute form.**  Let the interiors of the members of `𝒰`
cover `W`.  A cochain whose coboundary vanishes on the small simplices differs from a cocycle by a
cochain vanishing on the small simplices; and a cocycle vanishing on the small simplices is
zero in degree zero and the coboundary of a cochain vanishing on the small simplices in positive
degrees. -/
theorem exists_small_cochain_operators (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) :
    (∀ (k : ℕ) (ψ₀ : singularCochain W A k),
        IsVanishingOnSmall 𝒰 (singularCoboundary R W A k ψ₀) →
        ∃ ψ : singularCochain W A k, singularCoboundary R W A k ψ = 0 ∧
          IsVanishingOnSmall 𝒰 (ψ - ψ₀)) ∧
      (∀ ξ : singularCochain W A 0, IsVanishingOnSmall 𝒰 ξ →
        singularCoboundary R W A 0 ξ = 0 → ξ = 0) ∧
      ∀ (m : ℕ) (ξ : singularCochain W A (m + 1)), IsVanishingOnSmall 𝒰 ξ →
        singularCoboundary R W A (m + 1) ξ = 0 →
        ∃ ζ : singularCochain W A m, IsVanishingOnSmall 𝒰 ζ ∧ singularCoboundary R W A m ζ = ξ := by
  classical
  obtain ⟨D, hD0, hD1, hD2⟩ :=
    SingularSubdivision.exists_homotopy_operator (X := TopCat.of W) (𝒰 := 𝒰) h𝒰
  -- the operators as maps of singular chains
  have hsmall : ∀ {k : ℕ} (θ : singularCochain W A (k + 1)),
      IsVanishingOnSmall 𝒰 (cochainComp θ (D k)) :=
    fun θ σ hσ => by
      change Finsupp.linearCombination ℤ θ (D _ (Finsupp.single σ 1)) = 0
      rw [hD0 _ σ hσ, map_zero]
  -- the key identity: a cochain vanishing on small simplices, on a simplex of positive degree
  have key : ∀ (k : ℕ) (θ : singularCochain W A (k + 1)), IsVanishingOnSmall 𝒰 θ →
      ∀ τ : (TopCat.toSSet.obj (TopCat.of W)) _⦋k + 1⦌,
        θ τ = Finsupp.linearCombination ℤ (singularCoboundary R W A (k + 1) θ)
            (D (k + 1) (Finsupp.single τ 1)) +
          singularCoboundary R W A k (cochainComp θ (D k)) τ := by
    intro k θ hθ τ
    have h0 := hθ.linearCombination_eq_zero (hD2 k τ)
    rw [map_sub, map_sub, Finsupp.linearCombination_single, one_smul] at h0
    rw [singularCoboundary_apply_eq_linearCombination (R := R), linearCombination_cochainComp,
      linearCombination_singularCoboundary_eq (R := R)]
    have h1 := sub_eq_zero.1 h0
    rw [sub_eq_iff_eq_add, add_comm] at h1
    exact h1
  refine ⟨fun k ψ₀ hψ₀ => ?_, fun ξ hξ hdξ => ?_, fun m ξ hξ hdξ => ?_⟩
  · refine ⟨ψ₀ - cochainComp (singularCoboundary R W A k ψ₀) (D k), ?_, ?_⟩
    · funext τ
      have h1 := key k _ hψ₀ τ
      rw [singularCoboundary_singularCoboundary, Finsupp.linearCombination_zero,
        LinearMap.zero_apply, zero_add] at h1
      rw [map_sub, Pi.sub_apply, ← h1, sub_self]
      rfl
    · have : ψ₀ - cochainComp (singularCoboundary R W A k ψ₀) (D k) - ψ₀ =
          -cochainComp (singularCoboundary R W A k ψ₀) (D k) := by abel
      rw [this]
      intro σ hσ
      rw [Pi.neg_apply, hsmall _ σ hσ, neg_zero]
  · funext σ
    have h0 := hξ.linearCombination_eq_zero (hD1 σ)
    rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at h0
    rw [h0]
    change Finsupp.linearCombination ℤ ξ
      (singularChainBoundary W (0 + 1) (D 0 (Finsupp.single σ 1))) = _
    rw [← linearCombination_singularCoboundary_eq (R := R), hdξ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
    rfl
  · refine ⟨cochainComp ξ (D m), hsmall ξ, ?_⟩
    funext τ
    have h1 := key m ξ hξ τ
    rw [hdξ, Finsupp.linearCombination_zero, LinearMap.zero_apply, zero_add] at h1
    exact h1.symm

end Operator

section Extension

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- The singular simplex of the subspace `S` given by a singular simplex of `X` with image in
`S`. -/
def restrictSimplex {S : Set X} {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ∈ S) : (TopCat.toSSet.obj (TopCat.of S)) _⦋k⦌ :=
  SingularSimplex.ofMap ⟨fun t => ⟨SingularSimplex.toMap σ t, h t⟩,
    (SingularSimplex.toMap σ).continuous.subtype_mk h⟩

theorem toMap_restrictSimplex {S : Set X} {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ∈ S) (t : stdSimplex ℝ (Fin (k + 1))) :
    (SingularSimplex.toMap (restrictSimplex σ h) t : X) = SingularSimplex.toMap σ t := by
  rw [restrictSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The inclusion of a subset, as a continuous map. -/
abbrev subsetInclusion (S : Set X) : C(S, X) := (ContinuousMap.id X).restrict S

theorem singularSimplexMap_restrictSimplex {S : Set X} {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (h : ∀ t, SingularSimplex.toMap σ t ∈ S) :
    singularSimplexMap k (subsetInclusion S) (restrictSimplex σ h) = σ :=
  SingularSimplex.ext_toMap fun t => by
    rw [toMap_singularSimplexMap]
    exact toMap_restrictSimplex σ h t

theorem restrictSimplex_singularSimplexMap {S : Set X} {k : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋k⦌)
    (h : ∀ t, SingularSimplex.toMap (singularSimplexMap k (subsetInclusion S) τ) t ∈ S) :
    restrictSimplex (singularSimplexMap k (subsetInclusion S) τ) h = τ :=
  SingularSimplex.ext_toMap fun t => Subtype.ext (toMap_restrictSimplex _ h t)

open Classical in
/-- The extension by zero to `X` of a singular cochain of the subspace `S`: its value on a
simplex with image in `S` is the value of the cochain, and zero on the other simplices. -/
def extendByZero (S : Set X) {k : ℕ} (χ : singularCochain S A k) : singularCochain X A k :=
  fun σ => if h : ∀ t, SingularSimplex.toMap σ t ∈ S then χ (restrictSimplex σ h) else 0

theorem extendByZero_apply_of_mem {S : Set X} {k : ℕ} (χ : singularCochain S A k)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (h : ∀ t, SingularSimplex.toMap σ t ∈ S) :
    extendByZero S χ σ = χ (restrictSimplex σ h) := dif_pos h

/-- The extension by zero restricts to the given cochain. -/
theorem extendByZero_singularSimplexMap {S : Set X} {k : ℕ} (χ : singularCochain S A k)
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋k⦌) :
    extendByZero S χ (singularSimplexMap k (subsetInclusion S) τ) = χ τ := by
  have h : ∀ t, SingularSimplex.toMap (singularSimplexMap k (subsetInclusion S) τ) t ∈ S :=
    fun t => (SingularSimplex.toMap τ t).2
  rw [extendByZero_apply_of_mem χ _ h, restrictSimplex_singularSimplexMap]

/-- A cochain of `X` vanishes on `S` exactly when its restriction to the subspace `S` is zero. -/
theorem isVanishingOn_iff_comp_singularSimplexMap {S : Set X} {k : ℕ}
    (φ : singularCochain X A k) :
    IsVanishingOn φ S ↔ ∀ τ, φ (singularSimplexMap k (subsetInclusion S) τ) = 0 := by
  constructor
  · intro h τ
    exact h _ fun t => (SingularSimplex.toMap τ t).2
  · intro h σ hσ
    rw [← singularSimplexMap_restrictSimplex σ hσ]
    exact h _

end Extension

section Relative

variable {X : Type u} [TopologicalSpace X] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The data used for two sets that are open in their union: on the subspace `U ∪ V` the traces
of `U` and `V` have interiors that cover, a small simplex of the subspace lies in `U` or in `V`,
and a simplex of the subspace that lies in `U` or in `V` is small. -/
private theorem cover_union {U V : Set X}
    (hU : IsOpen (subsetInclusion (U ∪ V) ⁻¹' U)) (hV : IsOpen (subsetInclusion (U ∪ V) ⁻¹' V)) :
    (⋃ S ∈ ({subsetInclusion (U ∪ V) ⁻¹' U, subsetInclusion (U ∪ V) ⁻¹' V} :
      Set (Set ↥(U ∪ V))), interior S) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rcases x.2 with hx | hx
  · refine Set.mem_biUnion (x := subsetInclusion (U ∪ V) ⁻¹' U) (by simp) ?_
    rw [hU.interior_eq]
    exact hx
  · refine Set.mem_biUnion (x := subsetInclusion (U ∪ V) ⁻¹' V) (by simp) ?_
    rw [hV.interior_eq]
    exact hx

/-- The restriction to the subspace `U ∪ V` of a cochain vanishing on `U` and on `V` vanishes on
the small simplices. -/
private theorem isVanishingOnSmall_restrict {U V : Set X} {k : ℕ} {φ : singularCochain X A k}
    (hφU : IsVanishingOn φ U) (hφV : IsVanishingOn φ V) :
    IsVanishingOnSmall {subsetInclusion (U ∪ V) ⁻¹' U, subsetInclusion (U ∪ V) ⁻¹' V}
      (singularCochainMap R A k (subsetInclusion (U ∪ V)) φ) := by
  rintro τ ⟨S, hS, hτ⟩
  rcases hS with rfl | rfl
  · exact hφU _ fun t => hτ ⟨t, rfl⟩
  · exact hφV _ fun t => hτ ⟨t, rfl⟩

/-- The extension by zero of a cochain of the subspace `U ∪ V` that vanishes on the small
simplices vanishes on `U` and on `V`. -/
private theorem isVanishingOn_extendByZero {U V : Set X} {k : ℕ}
    {χ : singularCochain ↥(U ∪ V) A k}
    (hχ : IsVanishingOnSmall {subsetInclusion (U ∪ V) ⁻¹' U, subsetInclusion (U ∪ V) ⁻¹' V} χ) :
    IsVanishingOn (extendByZero (U ∪ V) χ) U ∧ IsVanishingOn (extendByZero (U ∪ V) χ) V := by
  constructor
  · intro σ hσ
    have h : ∀ t, SingularSimplex.toMap σ t ∈ U ∪ V := fun t => Or.inl (hσ t)
    rw [extendByZero_apply_of_mem χ σ h]
    refine hχ _ ⟨_, Or.inl rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    change (SingularSimplex.toMap (restrictSimplex σ h) t : X) ∈ U
    rw [toMap_restrictSimplex]
    exact hσ t
  · intro σ hσ
    have h : ∀ t, SingularSimplex.toMap σ t ∈ U ∪ V := fun t => Or.inr (hσ t)
    rw [extendByZero_apply_of_mem χ σ h]
    refine hχ _ ⟨_, Or.inr rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    change (SingularSimplex.toMap (restrictSimplex σ h) t : X) ∈ V
    rw [toMap_restrictSimplex]
    exact hσ t

/-- The restriction to a subspace of the extension by zero is the given cochain. -/
private theorem singularCochainMap_extendByZero {S : Set X} {k : ℕ} (χ : singularCochain S A k) :
    singularCochainMap R A k (subsetInclusion S) (extendByZero S χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

/-- A cochain of `X` whose restriction to the subspace `S` is zero vanishes on `S`. -/
private theorem isVanishingOn_of_singularCochainMap_eq_zero {S : Set X} {k : ℕ}
    {φ : singularCochain X A k}
    (h : singularCochainMap R A k (subsetInclusion S) φ = 0) : IsVanishingOn φ S :=
  (isVanishingOn_iff_comp_singularSimplexMap φ).2 fun τ => congrFun h τ

/-- **Small simplices for cochains, first half, for two sets open in their union.**  Let `U` and
`V` be open in the subspace `U ∪ V`.  A cochain `Ψ₀` whose coboundary vanishes on `U` and on `V`
can be changed by a cochain vanishing on `U` and on `V` into a cochain whose coboundary vanishes
on `U ∪ V`. -/
theorem exists_isVanishingOn_coboundary_union_of_isOpen_preimage {U V : Set X}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen (Subtype.val ⁻¹' V : Set ↥(U ∪ V)))
    {k : ℕ} (Ψ₀ : singularCochain X A k)
    (hU₀ : IsVanishingOn (singularCoboundary R X A k Ψ₀) U)
    (hV₀ : IsVanishingOn (singularCoboundary R X A k Ψ₀) V) :
    ∃ Ψ : singularCochain X A k, IsVanishingOn (singularCoboundary R X A k Ψ) (U ∪ V) ∧
      IsVanishingOn (Ψ - Ψ₀) U ∧ IsVanishingOn (Ψ - Ψ₀) V := by
  obtain ⟨h1, -, -⟩ := exists_small_cochain_operators (R := R) (A := A) (cover_union hU hV)
  set ι := subsetInclusion (U ∪ V) with hι
  obtain ⟨ψ, hdψ, hψ⟩ := h1 k (singularCochainMap R A k ι Ψ₀) (by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOnSmall_restrict hU₀ hV₀)
  obtain ⟨hEU, hEV⟩ := isVanishingOn_extendByZero hψ
  refine ⟨Ψ₀ + extendByZero (U ∪ V) (ψ - singularCochainMap R A k ι Ψ₀), ?_, ?_, ?_⟩
  · apply isVanishingOn_of_singularCochainMap_eq_zero (R := R)
    rw [singularCochainMap_singularCoboundary, map_add, singularCochainMap_extendByZero,
      add_sub_cancel, hdψ]
  · rw [add_sub_cancel_left]
    exact hEU
  · rw [add_sub_cancel_left]
    exact hEV

/-- **Small simplices for cochains, first half.**  Let `U` and `V` be open.  A cochain `Ψ₀` whose
coboundary vanishes on `U` and on `V` can be changed by a cochain vanishing on `U` and on `V`
into a cochain whose coboundary vanishes on `U ∪ V`. -/
theorem exists_isVanishingOn_coboundary_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {k : ℕ} (Ψ₀ : singularCochain X A k)
    (hU₀ : IsVanishingOn (singularCoboundary R X A k Ψ₀) U)
    (hV₀ : IsVanishingOn (singularCoboundary R X A k Ψ₀) V) :
    ∃ Ψ : singularCochain X A k, IsVanishingOn (singularCoboundary R X A k Ψ) (U ∪ V) ∧
      IsVanishingOn (Ψ - Ψ₀) U ∧ IsVanishingOn (Ψ - Ψ₀) V :=
  exists_isVanishingOn_coboundary_union_of_isOpen_preimage (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) Ψ₀ hU₀ hV₀

/-- **Small simplices for cochains, second half, degree zero, for two sets open in their
union.**  Let `U` and `V` be open in the subspace `U ∪ V`.  A `0`-cochain that vanishes on `U`
and on `V` and whose coboundary vanishes on `U ∪ V` vanishes on `U ∪ V`. -/
theorem isVanishingOn_union_of_isVanishingOn_zero_of_isOpen_preimage {U V : Set X}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen (Subtype.val ⁻¹' V : Set ↥(U ∪ V)))
    (Ξ : singularCochain X A 0) (hΞU : IsVanishingOn Ξ U) (hΞV : IsVanishingOn Ξ V)
    (hd : IsVanishingOn (singularCoboundary R X A 0 Ξ) (U ∪ V)) : IsVanishingOn Ξ (U ∪ V) := by
  obtain ⟨-, h2, -⟩ := exists_small_cochain_operators (R := R) (A := A) (cover_union hU hV)
  apply isVanishingOn_of_singularCochainMap_eq_zero (R := R)
  refine h2 _ (isVanishingOnSmall_restrict hΞU hΞV) ?_
  rw [← singularCochainMap_singularCoboundary]
  exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hd τ

/-- **Small simplices for cochains, second half, degree zero.**  Let `U` and `V` be open.  A
`0`-cochain that vanishes on `U` and on `V` and whose coboundary vanishes on `U ∪ V` vanishes on
`U ∪ V`. -/
theorem isVanishingOn_union_of_isVanishingOn_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (Ξ : singularCochain X A 0) (hΞU : IsVanishingOn Ξ U) (hΞV : IsVanishingOn Ξ V)
    (hd : IsVanishingOn (singularCoboundary R X A 0 Ξ) (U ∪ V)) : IsVanishingOn Ξ (U ∪ V) :=
  isVanishingOn_union_of_isVanishingOn_zero_of_isOpen_preimage (R := R)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) Ξ hΞU hΞV hd

/-- **Small simplices for cochains, second half, positive degrees, for two sets open in their
union.**  Let `U` and `V` be open in the subspace `U ∪ V`.  A cochain `Ξ` of degree `m + 1` that
vanishes on `U` and on `V` and whose coboundary vanishes on `U ∪ V` differs from the coboundary
of a cochain vanishing on `U` and on `V` by a cochain vanishing on `U ∪ V`. -/
theorem exists_isVanishingOn_sub_coboundary_union_of_isOpen_preimage {U V : Set X}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen (Subtype.val ⁻¹' V : Set ↥(U ∪ V)))
    {m : ℕ} (Ξ : singularCochain X A (m + 1)) (hΞU : IsVanishingOn Ξ U) (hΞV : IsVanishingOn Ξ V)
    (hd : IsVanishingOn (singularCoboundary R X A (m + 1) Ξ) (U ∪ V)) :
    ∃ ζ : singularCochain X A m, IsVanishingOn ζ U ∧ IsVanishingOn ζ V ∧
      IsVanishingOn (Ξ - singularCoboundary R X A m ζ) (U ∪ V) := by
  obtain ⟨-, -, h3⟩ := exists_small_cochain_operators (R := R) (A := A) (cover_union hU hV)
  set ι := subsetInclusion (U ∪ V) with hι
  obtain ⟨ζ₀, hζ₀, hdζ₀⟩ := h3 m (singularCochainMap R A (m + 1) ι Ξ)
    (isVanishingOnSmall_restrict hΞU hΞV) (by
      rw [← singularCochainMap_singularCoboundary]
      exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hd τ)
  obtain ⟨hEU, hEV⟩ := isVanishingOn_extendByZero hζ₀
  refine ⟨extendByZero (U ∪ V) ζ₀, hEU, hEV, ?_⟩
  apply isVanishingOn_of_singularCochainMap_eq_zero (R := R)
  rw [map_sub, singularCochainMap_singularCoboundary, singularCochainMap_extendByZero, hdζ₀,
    sub_self]

/-- **Small simplices for cochains, second half, positive degrees.**  Let `U` and `V` be open.
A cochain `Ξ` of degree `m + 1` that vanishes on `U` and on `V` and whose coboundary vanishes on
`U ∪ V` differs from the coboundary of a cochain vanishing on `U` and on `V` by a cochain
vanishing on `U ∪ V`. -/
theorem exists_isVanishingOn_sub_coboundary_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {m : ℕ} (Ξ : singularCochain X A (m + 1)) (hΞU : IsVanishingOn Ξ U) (hΞV : IsVanishingOn Ξ V)
    (hd : IsVanishingOn (singularCoboundary R X A (m + 1) Ξ) (U ∪ V)) :
    ∃ ζ : singularCochain X A m, IsVanishingOn ζ U ∧ IsVanishingOn ζ V ∧
      IsVanishingOn (Ξ - singularCoboundary R X A m ζ) (U ∪ V) :=
  exists_isVanishingOn_sub_coboundary_union_of_isOpen_preimage
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) Ξ hΞU hΞV hd

end Relative

end AlgebraicTopology
