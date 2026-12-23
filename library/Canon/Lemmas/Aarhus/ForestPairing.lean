/-
The Gaussian integral of a wheeled product of wheels elements and inverses along a forest.
-/
import Canon.Lemmas.Jacobi.GaussianParts.Integral
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse
import Canon.Lemmas.Jacobi.WheelsPairing.Lens

/-!
# The integral along a forest

Let every colour be joined by the symmetric matrix `Λ` to at most one earlier colour. Take the
exponential of `Λ / 2` times wheels elements and inverses of wheels elements, in any numbers, and
apply the wheeling maps. In the first stage of the integration by parts every plain colour is
joined to its barred copy alone and the barred colours form the forest, so the integral is the
pairing with `Λ⁻¹`, divided by the pairing of a forest.

## Main results

* `Aarhus.pairingSeries_firstMatrix_forest`: the first stage.
* `Aarhus.gaussianIntegral_wheelingOver_forest`: the integral.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Matrix GradedCompletion

variable {p : ℕ}

/-- The product of the wheels elements at a list of colours and of the inverses at another. -/
def signedWheels (pos neg : List (Colour p)) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p)) :=
  (pos.map (wheelsColour ℂ)).prod * (neg.map (invWheelsColour ℂ)).prod

/-- The barred wheels elements. -/
def barredWheels (p : ℕ) : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (p + p))) :=
  ((List.finRange p).map fun a => wheelsColour ℂ (Fin.castAdd p a)).prod

/-- Such a product is balanced. -/
theorem signedWheels_mem_balancedSeries (pos neg : List (Colour p)) :
    signedWheels pos neg ∈ balancedSeries ℂ p :=
  (balancedSeries ℂ p).mul_mem (prod_wheelsColour_mem_balancedSeries pos)
    (Submonoid.list_prod_mem _ fun G hG => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
      exact invWheelsColour_mem_balancedSeries c)

/-- A change of colours of such a product. -/
theorem map_recolourHom_signedWheels {q : ℕ} (f : Colour p → Colour q)
    (pos neg : List (Colour p)) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) (signedWheels pos neg) =
      signedWheels (pos.map f) (neg.map f) := by
  rw [signedWheels, map_mul, map_recolourHom_prod_wheelsColour, map_list_prod, signedWheels,
    List.map_map, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun c _ => map_recolourHom_invWheelsColour f c

/-- Such a product is group-like after a change of colours. -/
theorem signedWheels_mem_groupLikeSeries (pos neg : List (Colour p)) :
    signedWheels pos neg ∈ groupLikeSeries ℂ p :=
  (groupLikeSeries ℂ p).mul_mem
    (Submonoid.list_prod_mem _ fun G hG => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
      exact wheelsColour_mem_groupLikeSeries c)
    (Submonoid.list_prod_mem _ fun G hG => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
      exact invWheelsColour_mem_groupLikeSeries c)

/-- The terms of a product of two strutless series are strutless. -/
theorem component_mul_mem_strutlessPart {q : ℕ} {S : Set (Colour q)}
    {X Y : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds q))}
    (hX : ∀ d, component _ d X ∈ strutlessPart ℂ S d)
    (hY : ∀ d, component _ d Y ∈ strutlessPart ℂ S d) (d : ℕ) :
    component _ d (X * Y) ∈ strutlessPart ℂ S d := by
  rw [component_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [← Finset.mem_antidiagonal.mp hx]
  exact mul_mem_strutlessPart (hX x.1) (hY x.2)

/-- The terms of a product of wheels elements and inverses are strutless, at their colours. -/
theorem component_signedWheels_mem {q : ℕ} (pos neg : List (Colour q)) {S : Set (Colour q)}
    (hpos : ∀ c ∈ pos, c ∈ S) (hneg : ∀ c ∈ neg, c ∈ S) (d : ℕ) :
    component _ d (signedWheels pos neg) ∈ strutlessPart ℂ S d := by
  refine component_mul_mem_strutlessPart (fun e => strutlessPart_mono (fun c hc => hpos c hc) e
    (component_prod_wheelsColour_mem pos e)) (fun e => ?_) d
  induction neg generalizing e with
  | nil =>
    rw [List.map_nil, List.prod_nil, component_one]
    split_ifs with h
    · exact h ▸ one_mem_strutlessPart _
    · exact Submodule.zero_mem _
  | cons c neg ih =>
    rw [List.map_cons, List.prod_cons]
    exact component_mul_mem_strutlessPart
      (fun e => strutlessPart_mono (by simpa using hneg c List.mem_cons_self) e
        (component_invWheelsColour_mem c e))
      (ih fun x hx => hneg x (List.mem_cons_of_mem c hx)) e

/-- The entry at a plain colour and a colour that is not its barred copy vanishes. -/
theorem firstMatrix_natAdd_of_ne {Λ : Matrix (Colour p) (Colour p) ℂ} (hΛ : Λ.IsSymm)
    (v : Colour p) {c : Colour (p + p)} (hc : c ≠ Fin.castAdd p v) :
    firstMatrix Λ (Fin.natAdd p v) c = 0 := by
  induction c using Fin.addCases with
  | left a =>
    rw [(isSymm_firstMatrix hΛ).apply, firstMatrix_castAdd_natAdd, Matrix.one_apply,
      if_neg fun h => hc (by rw [h]), neg_zero]
  | right a => exact firstMatrix_natAdd_natAdd _ _ _

/-- The barred wheels elements with the one at `v` in front, and the colours of the others. -/
theorem barredWheels_eq_mul (v : Colour p) :
    barredWheels p = wheelsColour ℂ (Fin.castAdd p v) *
      signedWheels (((List.finRange p).erase v).map (Fin.castAdd p)) [] := by
  rw [barredWheels, List.Perm.prod_eq' ((List.perm_cons_erase (List.mem_finRange v)).map _)
    (List.pairwise_of_forall fun _ _ => commute_coloured _ _)]
  simp [signedWheels, List.map_map]
  rfl

/-- **A plain colour** contributes the pairing of two wheels elements or its inverse. -/
theorem pairingSeries_firstMatrix_cons {Λ : Matrix (Colour p) (Colour p) ℂ} (hΛ : Λ.IsSymm)
    (v : Colour p) (pos neg : List (Colour p)) :
    pairingSeries (firstMatrix Λ) (barredWheels p * signedWheels
        ((v :: pos).map (Fin.natAdd p)) (neg.map (Fin.natAdd p))) =
      wheelsPairing ℂ 1 * pairingSeries (firstMatrix Λ) (barredWheels p * signedWheels
        (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p))) ∧
    wheelsPairing ℂ 1 * pairingSeries (firstMatrix Λ) (barredWheels p * signedWheels
        (pos.map (Fin.natAdd p)) ((v :: neg).map (Fin.natAdd p))) =
      pairingSeries (firstMatrix Λ) (barredWheels p * signedWheels
        (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p))) := by
  set bars := signedWheels (((List.finRange p).erase v).map (Fin.castAdd p)) [] with hbars
  set G := signedWheels (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p)) with hG
  set S : Set (Colour (p + p)) := {c | c ≠ Fin.castAdd p v}
  have hplain : ∀ l : List (Colour p), ∀ c ∈ l.map (Fin.natAdd p), c ∈ S := fun l c hc => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hR : ∀ d, component _ d (bars * G) ∈ strutlessPart ℂ S d :=
    component_mul_mem_strutlessPart
      (component_signedWheels_mem _ _ (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact fun h => ((List.nodup_finRange p).mem_erase_iff.mp ha).1
          (Fin.castAdd_injective p p h)) (fun _ h => by simp at h))
      (component_signedWheels_mem _ _ (hplain pos) (hplain neg))
  have hu : ∀ c ∈ S, firstMatrix Λ (Fin.natAdd p v) c = 0 := fun c hc =>
    firstMatrix_natAdd_of_ne hΛ v hc
  have huu := firstMatrix_natAdd_natAdd Λ v v
  have hw : wheelsPairing ℂ (firstMatrix Λ (Fin.natAdd p v) (Fin.castAdd p v)) =
      wheelsPairing ℂ 1 := by
    rw [(isSymm_firstMatrix hΛ).apply, firstMatrix_castAdd_natAdd, Matrix.one_apply_eq,
      wheelsPairing_neg]
  have hsymm := isSymm_firstMatrix (Λ := Λ) hΛ
  have hlast : wheelsColour ℂ (Fin.castAdd p v) * (bars * G) = barredWheels p * G := by
    rw [← mul_assoc, hbars, ← barredWheels_eq_mul]
  constructor
  · rw [show barredWheels p * signedWheels ((v :: pos).map (Fin.natAdd p))
        (neg.map (Fin.natAdd p)) =
        wheelsColour ℂ (Fin.natAdd p v) * (wheelsColour ℂ (Fin.castAdd p v) * (bars * G)) from ?_,
      pairingSeries_wheelsColour_mul_of_eq_zero hsymm hR hu huu, hw, hlast]
    rw [hlast, ← mul_assoc, (commute_coloured (wheelsColour ℂ (Fin.natAdd p v)) _).eq, mul_assoc,
      hG, signedWheels, signedWheels]
    simp [mul_assoc]
  · rw [show barredWheels p * signedWheels (pos.map (Fin.natAdd p))
        ((v :: neg).map (Fin.natAdd p)) =
        invWheelsColour ℂ (Fin.natAdd p v) *
          (wheelsColour ℂ (Fin.castAdd p v) * (bars * G)) from ?_,
      ← hw, pairingSeries_invWheelsColour_mul hsymm hR hu huu, hlast]
    rw [hlast, ← mul_assoc, (commute_coloured (invWheelsColour ℂ (Fin.natAdd p v)) _).eq,
      mul_assoc, hG, signedWheels, signedWheels]
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc (invWheelsColour ℂ (Fin.natAdd p v)),
      (commute_coloured (invWheelsColour ℂ (Fin.natAdd p v)) _).eq, mul_assoc,
      ← mul_assoc _ _ (invWheelsColour ℂ (Fin.natAdd p v)),
      (commute_coloured _ (invWheelsColour ℂ (Fin.natAdd p v))).eq]

/-- The barred wheels elements are those in the reversed order. -/
theorem barredWheels_eq_prod_rev (p : ℕ) :
    barredWheels p =
      ((List.finRange p).map fun u => wheelsColour ℂ (Fin.castAdd p (Fin.rev u))).prod := by
  have hperm : ((List.finRange p).map Fin.rev).Perm (List.finRange p) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange p).map Fin.rev_injective)
      (List.nodup_finRange p)).mpr fun a => by simpa using ⟨a.rev, Fin.rev_rev a⟩
  rw [barredWheels, ← List.Perm.prod_eq' (hperm.map fun a => wheelsColour ℂ (Fin.castAdd p a))
    (List.pairwise_of_forall fun _ _ => commute_coloured _ _), List.map_map]
  rfl

/-- The pairs of reversed colours are the pairs of colours. -/
theorem prod_rev_Ioi {M : Type*} [CommMonoid M] (f : Fin p → Fin p → M) :
    ∏ u : Fin p, ∏ v ∈ Finset.Ioi u, f u.rev v.rev = ∏ a, ∏ b ∈ Finset.Iio a, f a b :=
  Fintype.prod_equiv Fin.revPerm _ _ fun u : Fin p =>
    Finset.prod_bij' (fun (v : Fin p) _ => v.rev) (fun (b : Fin p) _ => b.rev)
      (fun v hv => by simpa [Fin.revPerm_apply] using Finset.mem_Ioi.mp hv)
      (fun b hb => by simpa [Fin.revPerm_apply, Fin.lt_rev_iff] using Finset.mem_Iio.mp hb)
      (by simp) (by simp) (fun _ _ => rfl)

/-- The pairing of the barred wheels elements along a forest. -/
theorem pairingSeries_barredWheels {Λ : Matrix (Colour p) (Colour p) ℂ} (hΛ : Λ.IsSymm)
    (hforest : ∀ u v w : Colour p, v < u → w < u → Λ u v ≠ 0 → Λ u w ≠ 0 → v = w) :
    pairingSeries (firstMatrix Λ) (barredWheels p) =
      thetaExp ((∑ a, Λ a a) / 48) * ∏ a, ∏ b ∈ Finset.Iio a, wheelsPairing ℂ (Λ a b) := by
  have hcol : ∀ u v : Colour p, firstMatrix Λ (Fin.castAdd p u) (Fin.castAdd p v) = -Λ u v :=
    firstMatrix_castAdd_castAdd Λ
  have hf : ∀ u v w : Colour p, u < v → u < w →
      firstMatrix Λ (Fin.castAdd p u.rev) (Fin.castAdd p v.rev) ≠ 0 →
      firstMatrix Λ (Fin.castAdd p u.rev) (Fin.castAdd p w.rev) ≠ 0 → v = w := by
    intro u v w hv hw h h'
    rw [hcol, neg_ne_zero] at h h'
    exact Fin.rev_injective
      (hforest u.rev v.rev w.rev (Fin.rev_lt_rev.mpr hv) (Fin.rev_lt_rev.mpr hw) h h')
  rw [barredWheels_eq_prod_rev, pairingSeries_prod_wheelsColour (firstMatrix Λ)
    (isSymm_firstMatrix hΛ) (fun u : Colour p => Fin.castAdd p u.rev) hf, ← thetaExp_sum]
  simp only [hcol, neg_neg, wheelsPairing_neg]
  rw [prod_rev_Ioi fun a b => wheelsPairing ℂ (Λ a b), Finset.sum_div]
  exact congrArg (fun x => thetaExp x * _) (Fintype.sum_equiv Fin.revPerm _ _ fun u => rfl)

/-- **The first stage along a forest**, with every plain factor taken off. -/
theorem pairingSeries_firstMatrix_forest {Λ : Matrix (Colour p) (Colour p) ℂ} (hΛ : Λ.IsSymm)
    (hforest : ∀ u v w : Colour p, v < u → w < u → Λ u v ≠ 0 → Λ u w ≠ 0 → v = w)
    (pos neg : List (Colour p)) :
    wheelsPairing ℂ 1 ^ neg.length * pairingSeries (firstMatrix Λ)
        (barredWheels p * signedWheels (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p))) =
      wheelsPairing ℂ 1 ^ pos.length * (thetaExp ((∑ a, Λ a a) / 48) *
        ∏ a, ∏ b ∈ Finset.Iio a, wheelsPairing ℂ (Λ a b)) := by
  induction neg with
  | cons v neg ih =>
    rw [List.length_cons, pow_succ, mul_assoc, (pairingSeries_firstMatrix_cons hΛ v pos neg).2, ih]
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    induction pos with
    | cons v pos ih =>
      rw [(pairingSeries_firstMatrix_cons hΛ v pos []).1, ih, List.length_cons, pow_succ', mul_assoc]
    | nil =>
      rw [show signedWheels (([] : List (Colour p)).map (Fin.natAdd p))
          (([] : List (Colour p)).map (Fin.natAdd p)) = 1 from mul_one 1, mul_one,
        pairingSeries_barredWheels hΛ hforest, List.length_nil, pow_zero, one_mul]

/-- **The integral along a forest.** -/
theorem gaussianIntegral_wheelingOver_forest {Λ : Matrix (Colour p) (Colour p) ℂ}
    (hΛ : Λ.IsSymm) (hu : IsUnit Λ.det)
    (hforest : ∀ u v w : Colour p, v < u → w < u → Λ u v ≠ 0 → Λ u w ≠ 0 → v = w)
    (pos neg : List (Colour p))
    {W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))}
    (hW : ∀ d, component _ d W =
      wheelingOver ℂ (colourKinds p) (List.finRange p) (fun _ _ => Or.inl rfl)
        (component _ d (quadraticExp Λ * signedWheels pos neg))) :
    IsGaussian Λ W ∧
      gaussianIntegral Λ W * (wheelsPairing ℂ 1 ^ pos.length * (thetaExp ((∑ a, Λ a a) / 48) *
          ∏ a, ∏ b ∈ Finset.Iio a, wheelsPairing ℂ (Λ a b))) =
        wheelsPairing ℂ 1 ^ neg.length * pairingSeries Λ⁻¹ (signedWheels pos neg) := by
  have hC := prod_wheelsColour_mem_balancedSeries (k := ℂ) (List.finRange p)
  have hF := signedWheels_mem_balancedSeries pos neg
  have hsum := fun d => (hW d).trans (wheelingOver_eq_sum _ _ (component_mem d _))
  refine ⟨isGaussian_of_colouredDiffOp _ _ W hΛ hC hF hsum, ?_⟩
  have hG : barPlainSeries ((List.finRange p).map (wheelsColour ℂ)).prod (signedWheels pos neg) =
      barredWheels p * signedWheels (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p)) := by
    rw [barPlainSeries, map_recolourHom_prod_wheelsColour, map_recolourHom_signedWheels,
      barredWheels]
  have hmain : gaussianIntegral Λ W * pairingSeries (firstMatrix Λ)
      (barredWheels p * signedWheels (pos.map (Fin.natAdd p)) (neg.map (Fin.natAdd p))) =
      pairingSeries Λ⁻¹ (signedWheels pos neg) := by
    rw [← hG, gaussianIntegral_mul_pairingSeries_of_perturbation
      ((balancedSeries ℂ (p + p)).mul_mem (map_recolourHom_mem_balancedSeries _ hC)
        (map_recolourHom_mem_balancedSeries _ hF))
      (by
        rw [map_recolourHom_prod_wheelsColour, map_recolourHom_signedWheels]
        exact (groupLikeSeries ℂ (p + p)).mul_mem (prod_map_wheelsColour_mem_groupLikeSeries _ _)
          (signedWheels_mem_groupLikeSeries _ _))
      (gaussianPerturbation_of_colouredDiffOp _ _ W hΛ hC hF hsum),
      pairingSeries_stages hΛ hu hC hF (component_zero_prod_wheelsColour _)]
  rw [← pairingSeries_firstMatrix_forest hΛ hforest pos neg, mul_left_comm, hmain]

end Aarhus

end
