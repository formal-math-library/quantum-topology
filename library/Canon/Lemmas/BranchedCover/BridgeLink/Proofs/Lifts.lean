/-
Two links of graphs over the same pieces of the plane.
-/
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.HeightShift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sheets over pieces of the plane

A set of space given as the union of graphs over two compact pieces of the plane is carried by a
homeomorphism to every other such union with the same pieces, when the two graphs of either
family meet over the same points and are in the same order over finitely many others.

## Main results

* `BranchedCover.BridgeLink.exists_homeomorph_sheets`: the homeomorphism.
* `BranchedCover.BridgeLink.continuousOn_of_isCompact_graph`: compact graphs.
-/

open Set Diagram

noncomputable section

namespace BranchedCover.BridgeLink

theorem polygonShadow_atHeight (p : ℝ × ℝ) (z : ℝ) : polygonShadow (atHeight p z) = p := rfl

theorem atHeight_two (p : ℝ × ℝ) (z : ℝ) : atHeight p z 2 = z := rfl

/-- A function with compact graph is continuous. -/
theorem continuousOn_of_isCompact_graph {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (h : IsCompact ((fun p => atHeight p (f p)) '' U)) : ContinuousOn f U := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  refine ⟨polygonShadow '' ((fun p => atHeight p (f p)) '' U ∩ {x | x 2 ∈ t}),
    ((h.inter_right (ht.preimage (PiLp.continuous_apply 2 _ 2))).image
      continuous_polygonShadow).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, hpU⟩
    exact ⟨⟨atHeight p (f p), ⟨⟨p, hpU, rfl⟩, hp⟩, rfl⟩, hpU⟩
  · rintro ⟨⟨_, ⟨⟨q, -, rfl⟩, hq⟩, rfl⟩, hpU⟩
    exact ⟨hq, hpU⟩

/-- A positive continuous function of the plane with given values at finitely many points. -/
theorem exists_pos_extension {C : Set (ℝ × ℝ)} (hC : C.Finite) {v : ℝ × ℝ → ℝ}
    (hv : ∀ p ∈ C, 0 < v p) :
    ∃ b : ℝ × ℝ → ℝ, Continuous b ∧ (∀ p, 0 < b p) ∧ ∀ p ∈ C, b p = v p := by
  have : Finite C := hC.to_subtype
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hC.isClosed
    ⟨fun p : C => Real.log (v p), continuous_of_discreteTopology⟩
  refine ⟨fun p => Real.exp (G p), Real.continuous_exp.comp G.continuous,
    fun p => Real.exp_pos _, fun p hp => ?_⟩
  have := congrFun (congrArg DFunLike.coe hG) ⟨p, hp⟩
  show Real.exp (G p) = v p
  rw [show G p = Real.log (v p) from this, Real.exp_log (hv p hp)]

/-- **Sheets over two pieces.**  The union of the graphs of `h true`, `h false` over `U true`,
`U false` is carried onto that of `g true`, `g false`. -/
theorem exists_homeomorph_sheets {U : Bool → Set (ℝ × ℝ)} (hU : ∀ i, IsCompact (U i))
    {h g : Bool → ℝ × ℝ → ℝ} (hh : ∀ i, ContinuousOn (h i) (U i))
    (hg : ∀ i, ContinuousOn (g i) (U i))
    (hfin : {p | p ∈ U true ∩ U false ∧ h true p ≠ h false p}.Finite)
    (hord : ∀ p ∈ U true ∩ U false, (h true p = h false p ∧ g true p = g false p) ∨
      (h false p < h true p ∧ g false p < g true p)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Φ '' ((fun p => atHeight p (h true p)) '' U true ∪
          (fun p => atHeight p (h false p)) '' U false) =
        (fun p => atHeight p (g true p)) '' U true ∪
          (fun p => atHeight p (g false p)) '' U false := by
  classical
  set K := fun i => (fun p => atHeight p (h i p)) '' U i
  have hK : ∀ i, IsCompact (K i) := fun i => (hU i).image_of_continuousOn <| by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_atHeight continuous_subtype_val ?_)
    exact continuousOn_iff_continuous_domRestrict.1 (hh i)
  obtain ⟨b, hbc, hb, hbC⟩ := exists_pos_extension hfin
    (v := fun p => (g true p - g false p) / (h true p - h false p)) fun p hp => by
      rcases hord p hp.1 with ⟨e, -⟩ | ⟨e, e'⟩
      · exact absurd e hp.2
      · exact div_pos (sub_pos.2 e') (sub_pos.2 e)
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if polygonShadow x ∈ U true ∧ x 2 = h true (polygonShadow x) then g true (polygonShadow x)
    else g false (polygonShadow x)
  have hFt : ∀ p ∈ U true, F (atHeight p (h true p)) = g true p := fun p hp =>
    if_pos ⟨hp, rfl⟩
  have hFf : ∀ p ∈ U false, F (atHeight p (h false p)) = g false p := fun p hp => by
    by_cases hc : p ∈ U true ∧ h false p = h true p
    · refine (if_pos hc).trans ?_
      rcases hord p ⟨hc.1, hp⟩ with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd hc.2 e.ne
    · exact if_neg hc
  have hF : ∀ i, ContinuousOn F (K i) := fun i => by
    have hc : ContinuousOn (fun x => g i (polygonShadow x)) (K i) :=
      (hg i).comp continuous_polygonShadow.continuousOn (by rintro _ ⟨p, hp, rfl⟩; exact hp)
    refine hc.congr ?_
    rintro _ ⟨p, hp, rfl⟩
    cases i
    · exact hFf p hp
    · exact hFt p hp
  have mixed : ∀ p ∈ U true, p ∈ U false →
      g true p - b p * h true p = g false p - b p * h false p := fun p hp hp' => by
    rcases hord p ⟨hp, hp'⟩ with ⟨e, e'⟩ | ⟨e, -⟩
    · rw [e, e']
    · rw [hbC p ⟨⟨hp, hp'⟩, e.ne'⟩]
      field_simp [sub_ne_zero.2 e.ne']
      ring
  have hagree : ∀ x ∈ K true ∪ K false, ∀ y ∈ K true ∪ K false,
      polygonShadow x = polygonShadow y →
      F x - b (polygonShadow x) * x 2 = F y - b (polygonShadow y) * y 2 := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hpq <;>
      simp only [polygonShadow_atHeight, atHeight_two] at hpq ⊢ <;> subst hpq
    · rfl
    · rw [hFt p hp, hFf p hq]
      exact mixed p hp hq
    · rw [hFf p hp, hFt p hq]
      exact (mixed p hq hp).symm
    · rfl
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_heights ((hK true).union (hK false))
    ((hF true).union_of_isClosed (hF false) (hK true).isClosed (hK false).isClosed) hbc hb hagree
  refine ⟨Φ, ?_⟩
  rw [image_union, image_image, image_image]
  refine congrArg₂ _ (image_congr fun p hp => ?_) (image_congr fun p hp => ?_)
  · rw [hΦ _ (Or.inl ⟨p, hp, rfl⟩), hFt p hp, polygonShadow_atHeight]
  · rw [hΦ _ (Or.inr ⟨p, hp, rfl⟩), hFf p hp, polygonShadow_atHeight]

end BranchedCover.BridgeLink
