import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeInterval
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeMerge
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replacement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict

/-!
# Crossings after replacing the square across an erased edge

When the part of a straight dual graph in the square across an erased edge is replaced by one
vertex, each kept edge crosses the coarser decomposition once, in a small disc round its old
crossing.

## Main result

* `BordismPresentation.StringNets.IsEdgePlaces.exists_crossing`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
  {P : DualPlaces M} {h : ℂ → S} {Lp Lm : ℂ →ᵃ[ℝ] ℂ}
  {o : _root_.StringNet.Orientation M} {X : E → C}
  {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
  (H : IsEdgePlaces Δ d P h Lp Lm)
include H

/-- **The crossing of a kept edge.** -/
theorem IsEdgePlaces.exists_crossing (hM : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι)
    {L : List (Leg C)} {z : ℂ} (hz : z ∈ openUnitSquare) {c : 𝟙_ C ⟶ legsObj L}
    {G' : GraphData C S} {v : Fin G'.numVertices}
    {E₀ : Fin G'.numEdges → Fin (P.dualGraph Δ o X ψ).numEdges × ℝ × ℝ}
    (hR : IsReplacement (P.dualGraph Δ o X ψ).toGraphData h unitSquare L z c G' v E₀)
    {x : D'} (hx : o.1 (ι x) = true) {j : Fin G'.numEdges}
    (hj : (E₀ j).1 = edgeNumber M (M.edge (ι x))) :
    ∃ (g : ℂ → S) (φ χ : ℝ → ℝ), IsEmbeddedDisc σ (range Δ.point)ᶜ g ∧
      StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      StrictMonoOn χ (Icc 0 1) ∧ ContinuousOn χ (Icc 0 1) ∧ MapsTo χ (Icc 0 1) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Δ'.arc x (φ u) = g ⟨u, 1 / 2⟩ ∧
        G'.edge j (χ u) = g ⟨1 / 2, 1 - u⟩) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G'.edge j t ∈ Δ'.skeleton ↔ t = χ (1 / 2) := by
  set y := ι x with hy
  have hp := hR.isOutside j
  obtain ⟨hne, hA, hB⟩ := H.middle_mem_of_isOutside o X ψ hp
  set A := (E₀ j).2.1 with hAdef
  set B := (E₀ j).2.2 with hBdef
  obtain ⟨hA0, hA1⟩ := breaks_subset _ _ _ _ hp.1
  obtain ⟨hB0, hB1⟩ := breaks_subset _ _ _ _ hp.2.1
  rw [← hAdef] at hA0 hA1
  rw [← hBdef] at hB0 hB1
  have hedge : ∀ t, (P.dualGraph Δ o X ψ).edge (E₀ j).1 t = P.crossPath Δ y t := fun t => by
    rw [hj]
    show P.crossPath Δ (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge y)))) t = _
    rw [Equiv.symm_apply_apply, positiveDart_edge, if_pos hx]
  obtain ⟨g, a, ha, ha4, hau, hau', hdisc, hg⟩ := P.exists_crossingDisc Δ y
  obtain ⟨r, hr, hrA, hrB⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, a * r ≤ 1 / 2 - A ∧ a * r ≤ B - 1 / 2 := by
    refine ⟨min 1 (min (1 / 2 - A) (B - 1 / 2) / a), ⟨lt_min one_pos (div_pos (lt_min
      (sub_pos.2 hA) (sub_pos.2 hB)) ha), min_le_left _ _⟩, ?_, ?_⟩
    all_goals
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans ?_
      rw [mul_div_cancel₀ _ ha.ne']
      simp
  obtain ⟨φ, -, -, hφm, hφc, hφI, hφ⟩ := exists_param_of_edgeErasure hM hE x
  set b := a * r with hb
  have hb0 : 0 < b := mul_pos ha hr.1
  have hba : b ≤ a := mul_le_of_le_one_right ha.le hr.2
  have hJ := joinLo_lt_joinHi A B
  have hJ0 := (joinLo_mem A).1
  have hJ1 := (joinHi_mem B).2
  have hAB : 0 < B - A := sub_pos.2 hp.2.2.1
  set w := (joinHi B - joinLo A) / (B - A) with hw
  have hwp : 0 < w := div_pos (sub_pos.2 hJ) hAB
  have hJT : ∀ s, joinTime A B (joinLo A + (s - A) * w) = s := fun s => by
    rw [joinTime, hw]
    have := (sub_pos.2 hJ).ne'
    field_simp
    ring
  have hwe : (B - A) * w = joinHi B - joinLo A := by rw [hw, mul_div_cancel₀ _ hAB.ne']
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 2 + b * (u - 1 / 2) ∈ Ioo A B ∧
      joinLo A + (1 / 2 + b * (u - 1 / 2) - A) * w ∈ Ioo (joinLo A) (joinHi B) := fun u hu => by
    have h1 : A < 1 / 2 + b * (u - 1 / 2) := by nlinarith [hu.1]
    have h2 : 1 / 2 + b * (u - 1 / 2) < B := by nlinarith [hu.2]
    exact ⟨⟨h1, h2⟩, by nlinarith, by nlinarith⟩
  have htime : ∀ u ∈ Icc (0 : ℝ) 1, P.time y + b * (u - 1 / 2) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  set S₀ : ℂ → ℂ := fun w => squareCentre + r • (w - squareCentre) with hS₀
  have hsh : ∀ p q : ℝ, S₀ ⟨p, q⟩ = ⟨1 / 2 + r * (p - 1 / 2), 1 / 2 + r * (q - 1 / 2)⟩ :=
    fun p q => by apply Complex.ext <;> simp [S₀]
  have hgu : ∀ u ∈ Icc (0 : ℝ) 1,
      g (S₀ ⟨u, 1 / 2⟩) = Δ.arc y (P.time y + b * (u - 1 / 2)) ∧
      g (S₀ ⟨1 / 2, 1 - u⟩) = P.crossPath Δ y (1 / 2 + b * (u - 1 / 2)) := fun u hu => by
    have hu' : 1 / 2 + r * (u - 1 / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hu.1, hr.1, hr.2], by nlinarith [hu.2, hr.1, hr.2]⟩
    obtain ⟨g1, g2⟩ := hg _ hu'
    have e1 : a * (1 / 2 + r * (u - 1 / 2) - 1 / 2) = b * (u - 1 / 2) := by rw [hb]; ring
    rw [e1] at g1 g2
    rw [hsh, hsh, sub_self, mul_zero, add_zero, ← g1, ← g2]
    exact ⟨rfl, by congr 2; ring⟩
  have hshr : IsEmbeddedDisc σ (range Δ.point)ᶜ (g ∘ S₀) :=
    isEmbeddedDisc_comp hdisc (by fun_prop)
      (fun p q e => sub_left_injective (smul_right_injective ℂ hr.1.ne' (add_right_injective _ e)))
      (fun p hp => isPiece_unitSquare.convex.add_smul_sub_mem
        (interior_subset squareCentre_mem_interior) hp (Ioc_subset_Icc_self hr))
      (fun p hp => by
        rw [← interior_unitSquare] at hp ⊢
        exact isPiece_unitSquare.convex.interior.add_smul_sub_mem squareCentre_mem_interior hp
          (Ioc_subset_Icc_self hr))
      (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id hr.1 squareCentre squareCentre)
  refine ⟨g ∘ S₀, fun u => φ (P.time y + b * (u - 1 / 2)),
    fun u => joinLo A + (1 / 2 + b * (u - 1 / 2) - A) * w, hshr,
    hφm.comp (fun p _ q _ hpq => by nlinarith) htime, hφc.comp (by fun_prop) htime,
    hφI.comp htime, fun p _ q _ hpq => ?_, by fun_prop,
    fun u hu => ⟨hJ0.trans (hs u hu).2.1.le, (hs u hu).2.2.le.trans hJ1⟩,
    fun u hu => ⟨by rw [Function.comp_apply, (hgu u hu).1, hφ _ (htime u hu)], ?_⟩,
    fun t ht => ?_⟩
  · have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpq hb0) hwp
    simp only
    nlinarith
  · rw [Function.comp_apply, (hgu u hu).2, hR.edge_eq, newEdge_mid
        (Ioo_subset_Icc_self (hs u hu).2),
      hJT, hedge]
  · have hχ : joinLo A + (1 / 2 + b * (1 / 2 - 1 / 2) - A) * w = joinLo A + (1 / 2 - A) * w := by
        ring
    beta_reduce
    rw [hχ]
    have hmid := (hs (1 / 2) ⟨by norm_num, by norm_num⟩).2
    rw [hχ] at hmid
    constructor
    · intro hk
      rw [hR.edge_eq] at hk
      rcases newEdge_cases H.disc isPiece_unitSquare hp (fun _ => z) ht with
        ⟨-, hτ, e, -⟩ | ⟨b', hb', s, hs', -, e⟩ | ⟨b', hb', -, e⟩
      · rw [e, hedge] at hk
        have hk' := skeleton_subset_of_edgeErasure hM hE hk
        rw [P.crossPath_mem_skeleton_iff Δ y ⟨hA0.trans hτ.1.le, hτ.2.le.trans hB1⟩] at hk'
        exact (strictMono_joinTime hp.2.2.1).injective (hk'.trans (hJT _).symm)
      · rw [e] at hk
        exact absurd hk (H.notMem_skeleton hM hE
            (leg_mem H.disc isPiece_unitSquare (f := fun _ => z)
          (IsLegCentre.const (interior_unitSquare.symm ▸ hz)) hp hb' hs'))
      · rw [e, hedge] at hk
        have hk' := skeleton_subset_of_edgeErasure hM hE hk
        rw [P.crossPath_mem_skeleton_iff Δ y (by cases b' <;> simp)] at hk'
        cases b' <;> norm_num at hk'
    · rintro rfl
      rw [hR.edge_eq, newEdge_mid (Ioo_subset_Icc_self hmid), hJT, hedge,
        DualPlaces.crossPath, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        P.halfPath_one, ← hφ _ (Ioo_subset_Icc_self (P.time_mem y))]
      exact .inr (mem_iUnion.2 ⟨x, _, hφI (Ioo_subset_Icc_self (P.time_mem y)), rfl⟩)

end BordismPresentation.StringNets
