/-
The Steenrod square on singular cochains: comparison with the other part of the library.
-/
import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.Topology.StableSteenrod
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Canon.Topology.StableSteenrod

/-!
# The second square in the two parts of the library

The other part of the library's cup products, indexed by the sets of omitted vertices, are Steenrod's cup-`i`
products of this library.  So a non-zero square in its sense on the realisation of the translated
refinement gives a non-zero `Sq²` on the realisation of a spatial refinement.

* `AlgebraicTopology.cupOmitting_toOtherCochain`: the two products agree.
* `Burnside.SpatialRefinement.sq_two_realization_ne_zero`: the conclusion for realisations.
-/

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

open Canon (SingularSimplex)
open Canon.ModTwoCochain (Cochain IsRelCochain IsRelCocycle IsRelCoboundary HasSquare)
open Canon.LinkHomology (modTwoCoboundary cupOmitting valueOnFace)

variable {X : Type} [TopologicalSpace X] {n p q : ℕ}

/-- A cochain modulo two as a function of the maps of the standard simplex. -/
noncomputable def toOtherCochain (u : singularCochain X (ZMod 2) n) : Cochain X n :=
  fun σ => u (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ)

/-- A function of the maps of the standard simplex as a cochain modulo two. -/
noncomputable def ofOtherCochain (f : Cochain X n) : singularCochain X (ZMod 2) n :=
  fun σ => f ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ)

/-- Translating a cochain back and forth gives it again. -/
theorem toOtherCochain_ofOtherCochain (f : Cochain X n) :
    toOtherCochain (ofOtherCochain f) = f :=
  funext fun σ => congrArg f (Equiv.apply_symm_apply _ σ)

/-- The translation of cochains is injective. -/
theorem toOtherCochain_injective :
    Function.Injective (toOtherCochain : singularCochain X (ZMod 2) n → Cochain X n) :=
  fun u v h => funext fun σ => by
    have := congrFun h ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ)
    simpa [toOtherCochain] using this

/-- The translation commutes with coboundaries. -/
theorem toOtherCochain_coboundary (u : singularCochain X (ZMod 2) n) :
    modTwoCoboundary X n (toOtherCochain u) =
      toOtherCochain (singularCoboundary (ZMod 2) X (ZMod 2) n u) := by
  funext σ
  rw [singularCoboundary_zmod_two, Canon.LinkHomology.modTwoCoboundary_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- The part of a set of omitted vertices that the first factor of the product omits. -/
theorem cupIFront_compl (U : Finset (Fin (n + 1))) :
    cupIFront univ Uᶜ = (Canon.CupI.part U false)ᶜ ∧
      cupIBack univ Uᶜ = (Canon.CupI.part U true)ᶜ := by
  have key : ∀ x, x ∈ U → (Even (Uᶜ.filter (· < x)).card ↔
      ((x : ℕ) + (U.filter (· < x)).card).bodd = false) := fun x _ => by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Iio x) (· ∈ U)
    rw [Fin.card_Iio] at h
    have h1 : (Finset.Iio x).filter (· ∈ U) = U.filter (· < x) := by
      ext v
      simp [and_comm]
    have h2 : (Finset.Iio x).filter (fun v => v ∉ U) = Uᶜ.filter (· < x) := by
      ext v
      simp [and_comm]
    rw [h1, h2] at h
    rw [← h, show (U.filter (· < x)).card + (Uᶜ.filter (· < x)).card +
      (U.filter (· < x)).card = (Uᶜ.filter (· < x)).card +
        2 * (U.filter (· < x)).card by ring, Nat.bodd_add, Nat.bodd_mul]
    simp [Nat.even_iff, Nat.mod_two_of_bodd]
  constructor <;> ext x <;> by_cases hx : x ∈ U
  · simp [cupIFront, Canon.CupI.part, hx, key x hx]
  · simp [cupIFront, Canon.CupI.part, hx]
  · simp [cupIBack, Canon.CupI.part, hx, ← Nat.not_even_iff_odd, key x hx]
  · simp [cupIBack, Canon.CupI.part, hx]

/-- The translated cochain on a face is the cochain on the face of the complementary set. -/
theorem valueOnFace_toOtherCochain (u : singularCochain X (ZMod 2) p)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (A : Finset (Fin (n + 1))) :
    valueOnFace (toOtherCochain u) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) A =
      cochainOnFace u Aᶜ σ := by
  unfold valueOnFace cochainOnFace
  split_ifs with h
  · rfl
  · rfl

/-- **The two cup products agree**: the product that omits `k` vertices is the cup-`i` product
for `k + (i + 1) = n + 1`. -/
theorem cupOmitting_toOtherCochain {i k : ℕ} (hk : k + i = n) (u : singularCochain X (ZMod 2) p)
    (v : singularCochain X (ZMod 2) q) :
    cupOmitting k (toOtherCochain u) (toOtherCochain v) n =
      toOtherCochain (cochainCupI i p q n u v) := by
  funext σ
  obtain ⟨σ, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).surjective σ
  simp only [cupOmitting, Canon.CupI.pairSum, toOtherCochain, Equiv.symm_apply_apply,
    cochainCupI_apply]
  refine Finset.sum_nbij' compl compl (fun U hU => ?_) (fun J hJ => ?_)
    (fun U _ => compl_compl U) (fun J _ => compl_compl J) (fun U _ => ?_)
  · rw [mem_powersetCard] at hU ⊢
    exact ⟨subset_univ _, by rw [card_compl, hU.2, Fintype.card_fin]; omega⟩
  · rw [mem_powersetCard] at hJ ⊢
    exact ⟨subset_univ _, by rw [card_compl, hJ.2, Fintype.card_fin]; omega⟩
  · rw [(cupIFront_compl U).1, (cupIFront_compl U).2]
    exact congrArg₂ (· * ·) (valueOnFace_toOtherCochain u σ _) (valueOnFace_toOtherCochain v σ _)

/-- The translation keeps cochains relative to the base point. -/
theorem isRelCochain_toOtherCochain_iff {x₀ : X} {u : singularCochain X (ZMod 2) n} :
    IsRelCochain {{x₀}} (toOtherCochain u) ↔
      u ∈ relativeCochains (ZMod 2) X (ZMod 2) {x₀} n := by
  rw [mem_relativeCochains_iff_forall]
  constructor
  · intro h σ hσ
    have := h ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ)
      (Canon.ModTwoCochain.isSmall_singleton.2 (Set.range_subset_iff.2 hσ))
    simpa [toOtherCochain] using this
  · intro h σ hσ
    obtain ⟨σ, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).surjective σ
    rw [toOtherCochain, Equiv.symm_apply_apply]
    exact h σ (Set.range_subset_iff.1 (Canon.ModTwoCochain.isSmall_singleton.1 hσ))

/-- A non-zero square in the other part of the library's sense is a non-zero Steenrod square. -/
theorem exists_steenrodSq_ne_zero_of_hasSquare {x₀ : X} {m : ℕ}
    (h : HasSquare ({{x₀}} : Set (Set X)) m) (hm : 2 ≤ m) :
    ∃ z : relativeCohomology (ZMod 2) X (ZMod 2) {x₀} m,
      steenrodSq 2 {x₀} (rfl : m + 2 = m + 2) z ≠ 0 := by
  obtain ⟨f, hf, hne⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u, toOtherCochain u = f := ⟨_, toOtherCochain_ofOtherCochain f⟩
  have hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) {x₀} m := by
    refine ⟨isRelCochain_toOtherCochain_iff.1 hf.1, LinearMap.mem_ker.2 ?_⟩
    have := (toOtherCochain_coboundary u).symm.trans hf.2
    exact toOtherCochain_injective this
  refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, fun h0 => hne ?_⟩
  have h1 : cochainCupI (m - 2) m m (m + 2) u u ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) {x₀} (m + 2) :=
    (Submodule.Quotient.mk_eq_zero _ (x := (⟨cochainCupI (m - 2) m m (m + 2) u u,
      cochainCupI_self_mem_relativeCocycles (m - 2) (m + 2) hu⟩ :
      relativeCocycles (ZMod 2) X (ZMod 2) {x₀} (m + 2)))).1 h0
  obtain ⟨w, hw, hwu⟩ := h1
  refine ⟨toOtherCochain w, isRelCochain_toOtherCochain_iff.2 hw, ?_⟩
  rw [toOtherCochain_coboundary, hwu, Canon.ModTwoCochain.square,
    cupOmitting_toOtherCochain (show 4 + (m - 2) = m + 2 by omega)]

end AlgebraicTopology

namespace Canon.ModTwoCochain

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A based homeomorphism carries non-zero squares over. -/
theorem HasSquare.of_homeomorph {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) {m : ℕ}
    (h : HasSquare ({{x₀}} : Set (Set X)) m) : HasSquare ({{y₀}} : Set (Set Y)) m := by
  obtain ⟨f, hf, hne⟩ := h
  have hto : MapsFamily (X := X) (Y := Y) e {{x₀}} {{y₀}} :=
    mapsFamily_singleton (Set.mapsTo_singleton.2 he)
  have hfrom : MapsFamily (X := Y) (Y := X) e.symm {{y₀}} {{x₀}} :=
    mapsFamily_singleton (Set.mapsTo_singleton.2 (show e.symm y₀ = x₀ by
      rw [← he, Homeomorph.symm_apply_apply]))
  refine ⟨pullback (e.symm : C(Y, X)) f, hf.pullback hfrom, fun hc => hne ?_⟩
  have h' := hc.pullback hto
  have : square (pullback (e.symm : C(Y, X)) f) = pullback (e.symm : C(Y, X)) (square f) :=
    cupOmitting_pullback _ 4 f f (m + 2)
  rw [this, ← pullback_comp, show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
    ContinuousMap.ext e.symm_apply_apply, pullback_id] at h'
  exact h'

end Canon.ModTwoCochain

namespace Burnside.SpatialRefinement

open Canon.ModTwoCochain (HasSquare)

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : SpatialRefinement F k)

/-- **A non-zero square on the translated refinement is a non-zero `Sq²` on the realisation.** -/
theorem sq_two_realization_ne_zero {d : ℤ} {i : ℤ} {m : ℕ} (hm : 2 ≤ m)
    (hd : (m : ℤ) + (R.realization.suspend d).degree = i)
    (h : HasSquare ({{Canon.LinkHomology.RealizationCohomology.base R.toCubeRefinement}} :
      Set (Set R.toCubeRefinement.Realization)) m) :
    Topology.FormalSuspension.sq 2 (R.realization.suspend d) i ≠ 0 := by
  obtain ⟨e, he⟩ := R.exists_homeomorph_toCubeRefinement
  obtain ⟨z, hz⟩ := AlgebraicTopology.exists_steenrodSq_ne_zero_of_hasSquare
    (h.of_homeomorph e he) hm
  intro h0
  refine hz ?_
  have hlk : ((m + 2 : ℕ) : ℤ) + (R.realization.suspend d).degree = i + (2 : ℕ) := by
    push_cast
    omega
  let φ := Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
    (R.realization.suspend d) hd
  obtain ⟨c, hc⟩ := φ.surjective z
  have key := Topology.FormalSuspension.reducedCohomologyEquiv_sq 2 (R.realization.suspend d) hd
    hlk c
  rw [h0] at key
  exact (congrArg _ hc.symm).trans (key.symm.trans (map_zero _))

end Burnside.SpatialRefinement
