/-
Block homogeneous forms are detected by products with coordinate forms.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.AngularForm.Algebra

/-!
# Block homogeneous forms on powers of a Euclidean space

A form on `(ℝ^n)^k` of degree `deg r` in the `r`th block vanishes if its products with the
products of coordinate forms of degrees `q r = n - deg r` in the blocks vanish: evaluated on
coordinate vectors, such a product is one component of the form.

## Main definitions

* `BVBFV.coordinateForm J`: the form `dx_{J 0} ∧ ⋯` on Euclidean space.

## Main results

* `BVBFV.wedgeValue_detForm_cons`: a determinant of coordinates as first factor.
* `BVBFV.eq_zero_of_forall_wedgeValue_coordinateForm`

This file contains lemmas and auxiliary definitions only.
-/

open Module Manifold Manifold.WedgeAlgebra

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p d n k D : ℕ}

/-- The determinant of the coordinates given by a map to `ℝ^p`. -/
def coordinateDet (π : V →L[ℝ] (Fin p → ℝ)) : V [⋀^Fin p]→L[ℝ] ℝ :=
  (AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap π

/-- **A determinant of coordinates as first factor**: on vectors with the standard coordinates
followed by vectors with zero coordinates the product is that of the other factors. -/
theorem wedgeValue_detForm_cons (π : V →L[ℝ] (Fin p → ℝ)) {l : List (HomForm V)}
    (hd : degreeSum l = d) (v : Fin p → V) (w : Fin d → V)
    (hv : ∀ i, π (v i) = Pi.single i (1 : ℝ)) (hw : ∀ j, π (w j) = 0) :
    wedgeValue ((⟨p, coordinateDet π⟩ : HomForm V) :: l) (Fin.append v w) = wedgeValue l w := by
  let Φ : (Fin p → ℝ) × (Fin d → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ v).coprod (Fintype.linearCombination ℝ w))
  have hΦ₁ : ∀ i, Φ (Pi.single i (1 : ℝ), 0) = v i := fun i => by
    simp [Φ, Fintype.linearCombination_apply_single]
  have hΦ₂ : ∀ j, Φ (0, Pi.single j (1 : ℝ)) = w j := fun j => by
    simp [Φ, Fintype.linearCombination_apply_single]
  have hπΦ : π.comp Φ = ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin d → ℝ) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show π (Fintype.linearCombination ℝ v x.1 + Fintype.linearCombination ℝ w x.2) = x.1
    simp only [Fintype.linearCombination_apply, map_add, map_sum, map_smul, hv, hw, smul_zero,
      Finset.sum_const_zero, add_zero]
    exact (pi_eq_sum_univ' x.1).symm
  have hu : Fin.append v w = Φ ∘ Fin.append (fun i => (Pi.single i (1 : ℝ), (0 : Fin d → ℝ)))
      fun j => ((0 : Fin p → ℝ), Pi.single j (1 : ℝ)) := by
    refine funext fun a => ?_
    induction a using Fin.addCases with
    | left i => simp [hΦ₁]
    | right j => simp [hΦ₂]
  rw [wedgeValue_cons_wedgeForm _ l hd rfl, hu]
  have hcomp : (coordinateDet π).compContinuousLinearMap Φ =
      (AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ _ _) := by
    rw [← hπΦ]
    rfl
  have h := wedgeAt_fst (AngularForm.detForm (Pi.basisFun ℝ (Fin p)))
    ((wedgeForm d l).compContinuousLinearMap Φ) (fun i => Pi.single i (1 : ℝ))
    fun j => Pi.single j (1 : ℝ)
  rw [← hcomp, wedgeAt_compContinuousLinearMap] at h
  refine h.trans ?_
  rw [AngularForm.detForm_apply,
    show (fun i => Pi.single i (1 : ℝ)) = ⇑(Pi.basisFun ℝ (Fin p)) from
      funext fun i => (Pi.basisFun_apply ℝ (Fin p) i).symm, Basis.det_self, one_mul]
  refine (congrArg (wedgeForm d l) (funext fun j => ?_)).trans (wedgeForm_apply l w)
  exact hΦ₂ j

/-- The product of one factor. -/
theorem wedgeValue_singleton_apply (δ : V [⋀^Fin D]→L[ℝ] ℝ) (w : Fin D → V) :
    wedgeValue [(⟨D, δ⟩ : HomForm V)] w = δ w := by
  rw [wedgeValue_cons_wedgeForm _ [] (M := 0) rfl (Nat.add_zero D), wedgeAt_apply, altSum]
  simp only [show ∀ v : Fin 0 → V, wedgeForm 0 [] v = 1 from fun _ => rfl, Function.comp_def]
  have hσ : ∀ σ : Equiv.Perm (Fin D),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * δ (fun i => w (σ i)) = δ w := fun σ => by
    rw [show δ (fun i => w (σ i)) = (Equiv.Perm.sign σ : ℤ) • δ w from
      δ.toAlternatingMap.map_perm w σ, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simp
  simp [hσ, Fintype.card_perm, Nat.factorial_ne_zero]

/-- The projection to the coordinates in `J`. -/
def coordinateProj (J : Fin p → Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (J i)

/-- The coordinate form `dx_{J 0} ∧ ⋯ ∧ dx_{J (p-1)}` on Euclidean space. -/
def coordinateForm (J : Fin p → Fin n) : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ :=
  coordinateDet (coordinateProj J)

/-- The coordinate vectors of a power of Euclidean space. -/
def blockBasis (n k : ℕ) : Basis (Σ _ : Fin k, Fin n) ℝ (PowerVector n k) :=
  Pi.basis fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- The coordinate vectors. -/
theorem blockBasis_apply (r : Fin k) (a : Fin n) :
    blockBasis n k ⟨r, a⟩ = Pi.single r (EuclideanSpace.single a 1) := by
  simp [blockBasis, Pi.basis_apply]

/-- **Block homogeneous forms are detected by coordinate forms.** -/
theorem eq_zero_of_forall_wedgeValue_coordinateForm {δ : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    {deg q : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    (hhom : ∀ (c : Fin k → ℝ) (w : Fin D → PowerVector n k),
      δ (fun a r => c r • w a r) = (∏ r, c r ^ deg r) * δ w)
    {N : ℕ} (b : Basis (Fin N) ℝ (PowerVector n k))
    (h : ∀ J : ∀ r, Fin (q r) → Fin n, wedgeValue (List.ofFn (fun r =>
      (⟨q r, (coordinateForm (J r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
        HomForm (PowerVector n k))) ++ [⟨D, δ⟩]) b = 0) :
    δ = 0 := by
  classical
  suffices key : ∀ K : Fin D → Σ _ : Fin k, Fin n, Function.Injective K →
      δ (blockBasis n k ∘ K) = 0 by
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      ((blockBasis n k).ext_alternating fun K hK => ?_)
    exact key K hK
  intro K hK
  by_contra hne
  set S : Fin k → Finset (Fin D) := fun r => Finset.univ.filter fun j => (K j).1 = r
  have hcount : ∀ r, (S r).card = deg r := fun r => by
    by_contra hr
    refine hne ?_
    have h2 := hhom (Function.update (fun _ => 1) r 2) (blockBasis n k ∘ K)
    set c : Fin k → ℝ := Function.update (fun _ => 1) r 2
    have hc : (fun a s => c s • (blockBasis n k ∘ K) a s) =
        fun a => c (K a).1 • (blockBasis n k ∘ K) a := by
      funext a s
      show c s • blockBasis n k (K a) s = c (K a).1 • blockBasis n k (K a) s
      rw [show K a = ⟨(K a).1, (K a).2⟩ from rfl, blockBasis_apply]
      by_cases hs : s = (K a).1
      · rw [hs]
      · simp [Pi.single_eq_of_ne hs]
    have hsmul : δ (fun a => c (K a).1 • (blockBasis n k ∘ K) a) =
        (∏ a, c (K a).1) * δ (blockBasis n k ∘ K) :=
      δ.toMultilinearMap.map_smul_univ (fun a => c (K a).1) (blockBasis n k ∘ K)
    have hp₁ : ∏ a, c (K a).1 = 2 ^ (S r).card := by
      simp only [c, Function.update_apply, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, S]
    have hp₂ : ∏ s, c s ^ deg s = 2 ^ deg r := by
      rw [Finset.prod_eq_single r (fun s _ hs => by simp [c, Function.update_of_ne hs])
        (by simp)]
      simp [c]
    rw [hc, hsmul, hp₁, hp₂] at h2
    rcases mul_eq_mul_right_iff.1 h2 with h3 | h3
    · exact absurd (Nat.pow_right_injective le_rfl (by exact_mod_cast h3)) hr
    · exact h3
  have hcard : ∀ r, ((S r).image fun j => (K j).2)ᶜ.card = q r := fun r => by
    rw [Finset.card_compl, Finset.card_image_of_injOn fun a ha a' ha' he =>
      hK (Sigma.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 ha').2.symm)
        (heq_of_eq he)), hcount, Fintype.card_fin]
    have := hq r
    omega
  set J : ∀ r, Fin (q r) → Fin n := fun r =>
    ((S r).image fun j => (K j).2)ᶜ.orderEmbOfFin (hcard r)
  set π : ∀ r, PowerVector n k →L[ℝ] (Fin (q r) → ℝ) := fun r =>
    (coordinateProj (J r)).comp (ContinuousLinearMap.proj r)
  have hπ : ∀ r (s : Fin k) (a : Fin n),
      π r (blockBasis n k ⟨s, a⟩) = fun i => if r = s ∧ J r i = a then 1 else 0 := by
    intro r s a
    rw [blockBasis_apply]
    funext i
    show (Pi.single s (EuclideanSpace.single a (1 : ℝ)) : PowerVector n k) r (J r i) = _
    by_cases hrs : r = s
    · subst hrs
      simp [eq_comm]
    · simp [hrs]
  have hπK : ∀ r j, π r (blockBasis n k (K j)) = 0 := fun r j => by
    rw [show K j = ⟨(K j).1, (K j).2⟩ from rfl, hπ]
    funext i
    refine if_neg fun hh => ?_
    have hmem := Finset.orderEmbOfFin_mem ((S r).image fun j => (K j).2)ᶜ (hcard r) i
    rw [show ((S r).image fun j => (K j).2)ᶜ.orderEmbOfFin (hcard r) i = (K j).2 from hh.2] at hmem
    exact Finset.mem_compl.1 hmem
      (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hh.1.symm⟩, rfl⟩)
  set F : Fin k → HomForm (PowerVector n k) := fun r =>
    ⟨q r, (coordinateForm (J r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
  -- the vectors on which the product is the component
  have hrec : ∀ R : List (Fin k), R.Nodup → ∃ (M : ℕ) (W : Fin M → PowerVector n k),
      degreeSum (R.map F ++ [⟨D, δ⟩]) = M ∧
      wedgeValue (R.map F ++ [⟨D, δ⟩]) W = δ (blockBasis n k ∘ K) ∧
      ∀ j, ∀ r ∉ R, π r (W j) = 0 := by
    intro R hR
    induction R with
    | nil =>
      exact ⟨D, blockBasis n k ∘ K, by simp [degreeSum], wedgeValue_singleton_apply _ _,
        fun j r _ => hπK r j⟩
    | cons r R ih =>
      obtain ⟨hrR, hR'⟩ := List.nodup_cons.1 hR
      obtain ⟨M, W, hM, hW, hW0⟩ := ih hR'
      refine ⟨q r + M, Fin.append (fun i => blockBasis n k ⟨r, J r i⟩) W, ?_, ?_, ?_⟩
      · simp [degreeSum, F, hM]
      · rw [← hW]
        refine wedgeValue_detForm_cons (π r) hM _ W (fun i => ?_) fun j => hW0 j r hrR
        rw [hπ]
        funext i'
        rw [Pi.single_apply]
        exact if_congr ⟨fun hh => (Finset.orderEmbOfFin _ (hcard r)).injective hh.2,
          fun hh => ⟨rfl, congrArg (J r) hh⟩⟩ rfl rfl
      · intro j r' hr'
        obtain ⟨hne', hr'R⟩ := not_or.1 (List.mem_cons.not.1 hr')
        induction j using Fin.addCases with
        | left i =>
          rw [Fin.append_left, hπ]
          funext i'
          exact if_neg fun hh => hne' hh.1
        | right j => rw [Fin.append_right]; exact hW0 j r' hr'R
  obtain ⟨M, W, hM, hW, -⟩ := hrec (List.finRange k) (List.nodup_finRange k)
  have hsum : M = N := by
    have hD : D = ∑ r, deg r := by
      rw [← Finset.card_fin D, Finset.card_eq_sum_card_fiberwise (f := fun j => (K j).1)
        (t := Finset.univ) fun j _ => Finset.mem_coe.2 (Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun r _ => hcount r
    rw [← hM, degreeSum_append, degreeSum_map_mk]
    have hN : N = k * n := by
      rw [← Fintype.card_fin N, ← finrank_eq_card_basis b, finrank_pi_fintype]
      simp
    rw [hN, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [degreeSum, add_zero, hD, ← Finset.sum_add_distrib, hq]
    simp
  obtain rfl := hsum
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue ((List.finRange k).map F ++ [⟨D, δ⟩]) M
  refine hne (hW.symm.trans ?_)
  rw [← hΩ, AlternatingMap.eq_smul_basis_det b Ω, AlternatingMap.smul_apply, hΩ,
    ← List.ofFn_eq_map, h J, zero_smul]

end BVBFV
