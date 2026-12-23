/-
A map of surfaces that is injective on null loops straightened to a piecewise affine bijection.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.BoundaryMatch
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ComponentMap
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.SpineDiscs
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Tracks
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.UpperSide
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Straightened maps of surfaces

A map by walks between connected surfaces with boundary, linear on the boundaries, such that a
loop with null image is null, is straightened: there is a piecewise affine bijection that is
linear on the boundary, with short tracks to the map and null squares over a triangulation of
bounded size.  The spine of the target gives arcs on both surfaces, which cut both into discs that
correspond.

## Main results

* `LowDimensionalTopology.Tower.exists_straightened_surface`: **straightening**.

This file contains auxiliary lemmas only.
-/

open Set Finset Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- One level holds a product. -/
theorem mul_le_iteratedExp_succ {k x a b : ℕ} (ha : a ≤ iteratedExp (k + 1) x)
    (hb : b ≤ iteratedExp (k + 1) x) : a * b ≤ iteratedExp (k + 2) x := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [iteratedExp_succ (k + 1), iteratedExp_succ k, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  rcases Nat.eq_zero_or_pos (iteratedExp k x) with h | h
  · simp [h]
  · rw [← two_mul, ← mul_pow_sub_one h.ne' 2]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.nat_succ_le.trans' (by omega))

/-- Two levels hold a power. -/
theorem pow_le_iteratedExp_add_two {k x a b : ℕ} (hx : 0 < x) (ha : a ≤ iteratedExp (k + 1) x)
    (hb : b ≤ iteratedExp (k + 1) x) : a ^ b ≤ iteratedExp (k + 3) x := by
  have hpos : 0 < iteratedExp (k + 1) x := hx.trans_le (self_le_iteratedExp _ _)
  refine (Nat.pow_le_pow_left ha b).trans ((Nat.pow_le_pow_right hpos hb).trans ?_)
  rw [iteratedExp_succ (k + 2)]
  rw [show iteratedExp (k + 1) x ^ iteratedExp (k + 1) x =
    2 ^ (iteratedExp k x * iteratedExp (k + 1) x) by rw [iteratedExp_succ k, ← pow_mul]]
  exact Nat.pow_le_pow_right two_pos (mul_le_iteratedExp_succ
    (iteratedExp_le_iteratedExp (Nat.le_succ k) le_rfl) le_rfl)

/-- **Straightening a map of surfaces that is injective on null loops.** -/
theorem exists_straightened_surface {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DecidableEq W] {T : Finset (Finset V)} {R : Finset (Finset W)}
    {h f : V → W} {π : V → V → List W} {L A d : ℕ}
    (hd : Module.finrank ℝ V ≤ d ∧ Module.finrank ℝ W ≤ d)
    (hT : IsSurface T) (hTc : IsConnected T) (hTb : (boundary T).Nonempty)
    (hTP : HasUniqueWeights T)
    (hR : IsSurface R) (hRc : IsConnected R) (hRb : (boundary R).Nonempty)
    (hRP : HasUniqueWeights R)
    (hbij : BijOn h (TriangleSurface.vertices (boundary T))
      (TriangleSurface.vertices (boundary R)))
    (hedge : ∀ x ∈ TriangleSurface.vertices (boundary T),
      ∀ y ∈ TriangleSurface.vertices (boundary T),
        ({x, y} : Finset V) ∈ boundary T ↔ ({h x, h y} : Finset W) ∈ boundary R)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    (hnull : ∀ (w : List V) (a : V), w.head? = some a → w.getLast? = some a →
      triangleFill T a a a → w.IsChain (fun x y => triangleFill T x x y) →
      (∃ n, MovesWithin (triangleFill R) n (walkImage f π w) [f a]) →
      ∃ n, MovesWithin (triangleFill T) n w [a]) :
    ∃ (G : V → W) (T₂ : Finset (Finset V)) (a : V → V) (b : V → W) (τ : V → List W),
      HasPiecesOn (iteratedExp 64 (T.card + R.card + L + d + 10)) G
        (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      BijOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ r ∈ R, convexHull ℝ (r : Set W)) ∧
      HasPiecesOn (iteratedExp 64 (T.card + R.card + L + d + 10))
        (Function.invFunOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
        (⋃ r ∈ R, convexHull ℝ (r : Set W)) ∧
      EqOn G (linearExtend (boundary T) h) (⋃ e ∈ boundary T, convexHull ℝ (e : Set V)) ∧
      T₂.card ≤ iteratedExp 64 (T.card + R.card + L + d + 10) ∧
      (∀ s ∈ T₂, AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ T₂, ∀ u ∈ T₂, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
        convexHull ℝ ((s : Set V) ∩ u)) ∧
      (⋃ s ∈ T₂, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (∀ s ∈ T₂, ∃ t ∈ T, ∃ r ∈ R, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) ∧
        G '' convexHull ℝ (s : Set V) ⊆ convexHull ℝ (r : Set W) ∧
        ∃ F : V →ᵃ[ℝ] W, EqOn G F (convexHull ℝ (s : Set V))) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ t ∈ T, ∃ u, IsWeight t u ∧
        ∑ x ∈ t, u x • x = z ∧ 0 < u (a z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ r ∈ R, ∃ v, IsWeight r v ∧
        ∑ x ∈ r, v x • x = G z ∧ 0 < v (b z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), IsTrack (triangleFill R)
        (iteratedExp 64 (T.card + R.card + L + d + 10)) (τ z) (b z) (f (a z))) ∧
      (∀ z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V), b z = h (a z) ∧ τ z = [h (a z)]) ∧
      ∀ s ∈ T₂, ∀ z ∈ convexHull ℝ (s : Set V), ∀ z' ∈ convexHull ℝ (s : Set V),
        (∃ t ∈ T, a z ∈ t ∧ a z' ∈ t) ∧ (∃ r ∈ R, b z ∈ r ∧ b z' ∈ r) ∧
        ∃ n, MovesWithin (triangleFill R) n
          (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z] := by
  classical
  obtain ⟨o⟩ : Nonempty (LinearOrder W) := ⟨linearOrderOfSTO WellOrderingRel⟩
  obtain rfl : ‹DecidableEq W› = o.toDecidableEq := Subsingleton.elim _ _
  set n := T.card + R.card + L + d + 10 with hn
  obtain ⟨rank, free, hlt, hfree⟩ := exists_collapse_of_isSurface hR hRc hRb
  have hK : IsCollapse R rank free := ⟨hR.card_eq, hlt, hfree⟩
  -- the refined spine below, with a mirror above
  obtain ⟨R₁, ρ₁, ω₁, hS₁, hP₁, hA₁, hU₁, hc₁, hχ₁, hV₁, hold₁, hval₁, hlink₁, hends₁,
      ⟨hcar₁, T₁, ρt, ωt, hM⟩, hcard₁⟩ :=
    exists_spine hR hRc hRP hK
      (fun S ρ ω => CarriesCocycles R S ρ ∧
        ∃ T₁ ρt ωt, IsMirror T h f S ρ ω T₁ ρt ωt)
      ⟨carriesCocycles_refl R, T, id, 1, isMirror_refl hT hTc hTb hTP hbij hedge hf⟩
      fun S ρ ω a b g hS hP _ hab he ⟨hcar, _, _, _, hM⟩ =>
        ⟨hcar.split (hP.exists_split hS hab he).1, hM.exists_split hTP hS hP hab he g⟩
  have hσ : IsCocycle R (collapseValue R free) := hK.isCocycle_collapseValue
  have hnorm₁ : ∀ e ∈ edges R₁, ∀ x ∈ e, ∀ y ∈ e,
      (transfer (collapseValue R free) ρ₁ ω₁ x y).norm ≤ 1 := fun e he x hx y hy => by
    rcases hval₁ e he x hx y hy with h | ⟨i, -, h | h⟩ <;> simp [h]
  obtain ⟨S', ρ', ω', M', lab', hS', hP', hA', hU', hc', hχ', hVS', hdisj', hkeep', hMk', hzero',
    hmid', hbd', hkeep₁, hcar', hcard'⟩ := exists_midpoints hS₁ hP₁ hσ hA₁ hnorm₁
  have hb₁ : (boundary R₁).Nonempty := by
    obtain ⟨e, he⟩ := hM.boundary_nonempty
    obtain ⟨x, hx⟩ := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; omega : 0 < e.card)
    obtain ⟨d, hd, -⟩ := TriangleSurface.mem_vertices.1
      (hM.bijOn.mapsTo (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩))
    exact ⟨d, hd⟩
  obtain ⟨hB, hdisc, hsep⟩ := isLetteredSurface_spine hK hA₁ hP₁ hb₁ hχ₁ hV₁ hold₁ hval₁
    hlink₁ hends₁ hS' hA' (hcar' hcar₁) (hc' hc₁) hχ' hVS' hdisj' hkeep' hMk' hzero' hmid' hbd'
    hkeep₁
  -- the upper side
  obtain ⟨T₂, ρ₂, ω₂, S, ρ, ω, M, lab, hP₂, hA₂, hB₂, hk₂, hdisj, hVS, hkeep, hmid, hbd, hS,
      hc, hP, hA, hU, hMk, hzero, hflat, hclass, hcard⟩ :=
    exists_upperSide hTc hR hK hπ hbij hTb hf hπb hnull hA₁ hold₁ hnorm₁ hlink₁ hM
  obtain ⟨hmatch, hagree, hinside, hrim⟩ := exists_boundaryMatch hK hπ hTP hf hπb hA₁ hP₁ hM hP₂
    hB₂ hk₂ hdisj hVS hkeep hmid hbd hdisj' hVS' hkeep' hmid' hbd'
  have hfR : ∀ a ∈ TriangleSurface.vertices T, triangleFill R (f a) (f a) (f a) := fun a ha =>
    triangleFill_map_of_boundary hTc hπ hbij hTb hf ha
  have hLA := hmatch.isLetteredSurface hB hS hc
    ((isCocycle_pullbackValue hσ hπ hfR).transfer hA) hMk hzero hflat hclass
  obtain ⟨G, hGp, hGc, hGb, hGinv, hGlin, hGarc, hGcomp⟩ :=
    exists_componentMap hd hP hP' hLA hB hmatch hdisc hsep
  have hUS' : (⋃ s ∈ S', convexHull ℝ (s : Set W)) = ⋃ r ∈ R, convexHull ℝ (r : Set W) :=
    hU'.trans hU₁
  rw [hU] at hGp hGc hGb hGinv
  rw [hUS'] at hGb hGinv
  have hGh : EqOn G (linearExtend (boundary T) h)
      (⋃ e ∈ boundary T, convexHull ℝ (e : Set V)) := by
    rw [← hrim]
    refine fun z hz => (hGlin hz).trans ?_
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨e₀, he₀, -, hsub⟩ := hinside e he
    obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hze
    rw [linearExtend_sum (hasUniqueWeights_boundary hP) he hu,
      linearExtend_sum_of_subset (hasUniqueWeights_boundary hTP) he₀ hsub h hu]
  obtain ⟨T₃, a, b, τ, hcard₃, hind, hface, hU₃, hcell, ha, hb, hτ, hτb, hsq⟩ :=
    exists_tracks hd hTP hRP hK hπ hfR hbij hf hπb hP hP' hA hA' hU hUS' hrim hinside hagree hLA
      hB hmatch hGp hGc hGb.mapsTo hGh hGarc fun u hu => by
        obtain ⟨u', hu', h₁, h₂, h₃, h₄, h₅⟩ := hGcomp u hu
        exact ⟨u', hu', h₁, hdisc u' hu', h₂, h₃, h₄, h₅⟩
  -- the numerals
  have hn₁ : n ≤ iteratedExp 1 n := self_le_iteratedExp _ _
  have hsmall : ∀ k {m : ℕ}, m ≤ n → m ≤ iteratedExp k n := fun k m hm =>
    hm.trans (self_le_iteratedExp _ _)
  have hmono : ∀ {j k : ℕ}, j ≤ k → iteratedExp j n ≤ iteratedExp k n := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have hdouble : ∀ {j k : ℕ}, j < k → 2 * iteratedExp j n ≤ iteratedExp k n := fun {j} _ h =>
    (two_mul_iteratedExp_le j (by omega)).trans (hmono h)
  have hC : 2 ^ R.card ≤ iteratedExp 1 n := by
    rw [iteratedExp_succ, iteratedExp_zero]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hR₁ : R₁.card ≤ iteratedExp 4 n := hcard₁.trans (mul_le_iteratedExp_succ (k := 2)
    (pow_le_iteratedExp_add_two (k := 0) (by omega) (hsmall _ (by omega)) hC)
    ((mul_le_iteratedExp_succ (k := 0) (hsmall _ (by omega)) (hsmall _ (by omega))).trans
      (hmono (by omega))))
  have hV : (TriangleSurface.vertices R₁).card ≤ iteratedExp 5 n := by
    refine le_trans ?_ (mul_le_iteratedExp_succ (k := 3) (a := 3) (hsmall _ (by omega)) hR₁)
    exact (Finset.card_biUnion_le_card_mul R₁ id 3 fun t ht => (hS₁.card_eq t ht).le).trans_eq
      (mul_comm _ _)
  have hexp : 2 * ((TriangleSurface.vertices R₁).card * 2 ^ R.card) + (L + 1) * 2 ^ R.card ≤
      iteratedExp 8 n := by
    have h₁ := mul_le_iteratedExp_succ (k := 4) hV (hC.trans (hmono (by omega)))
    have h₂ : 2 * ((TriangleSurface.vertices R₁).card * 2 ^ R.card) ≤ iteratedExp 7 n :=
      mul_le_iteratedExp_succ (k := 5) (hsmall _ (by omega)) h₁
    have h₃ : (L + 1) * 2 ^ R.card ≤ iteratedExp 7 n :=
      (mul_le_iteratedExp_succ (k := 0) (hsmall _ (by omega)) hC).trans (hmono (by omega))
    have := hdouble (show 7 < 8 by omega)
    omega
  have hmid₃ : 3 * (T.card + 2 * (TriangleSurface.vertices R₁).card) ≤ iteratedExp 8 n := by
    refine mul_le_iteratedExp_succ (k := 6) (hsmall _ (by omega)) ?_
    show T.card + 2 * (TriangleSurface.vertices R₁).card ≤ iteratedExp 7 n
    have := hdouble (show 6 < 7 by omega)
    have : 2 * (TriangleSurface.vertices R₁).card ≤ iteratedExp 6 n :=
      mul_le_iteratedExp_succ (k := 4) (hsmall _ (by omega)) hV
    have := hsmall 6 (m := T.card) (by omega)
    omega
  have hSc : S.card ≤ iteratedExp 12 n := hcard.trans (mul_le_iteratedExp_succ (k := 10)
    (hsmall _ (by omega)) (mul_le_iteratedExp_succ (k := 9)
      (pow_le_iteratedExp_add_two (k := 7) (by omega) (hsmall _ (by omega)) hexp)
      (hmid₃.trans (hmono (by omega)))))
  have hS'c : S'.card ≤ iteratedExp 12 n := hcard'.trans ((mul_le_iteratedExp_succ (k := 3)
    (hsmall _ (by omega)) hR₁).trans (hmono (by omega)))
  have hsum : S.card + S'.card + d + 10 ≤ iteratedExp 14 n := by
    have := hsmall 13 (m := d + 10) (by omega)
    have := hdouble (show 12 < 13 by omega)
    have := hdouble (show 13 < 14 by omega)
    omega
  have hN : iteratedExp 40 (S.card + S'.card + d + 10) ≤ iteratedExp 54 n := by
    rw [iteratedExp_add 40 14 n]
    exact iteratedExp_mono_right _ hsum
  refine ⟨G, T₃, a, b, τ, hGp.mono (hN.trans (hmono (by omega))), hGc, hGb,
    hGinv.mono (hN.trans (hmono (by omega))), hGh, ?_, hind, hface, hU₃, hcell, ha, hb,
    fun z hz => (hτ z hz).mono ?_, hτb, hsq⟩
  · refine hcard₃.trans (le_trans ?_ (hmono (show 6 + 55 ≤ 64 by omega)))
    rw [iteratedExp_add 6 55 n]
    refine iteratedExp_mono_right _ ?_
    have := hmono (show 14 ≤ 54 by omega)
    have := hdouble (show 54 < 55 by omega)
    omega
  · refine le_trans (mul_le_iteratedExp_succ (k := 14)
      ((mul_le_iteratedExp_succ (k := 0) (hsmall _ (by omega)) (hsmall _ (by omega))).trans
        (hmono (by omega))) ?_) (hmono (by omega))
    have h₁ : S.card + S'.card ≤ iteratedExp 13 n := by
      have := hdouble (show 12 < 13 by omega)
      omega
    have : 3 * (S.card + S'.card) ≤ iteratedExp 14 n :=
      mul_le_iteratedExp_succ (k := 12) (hsmall _ (by omega)) h₁
    show 3 * (S.card + S'.card) + 4 ≤ iteratedExp 15 n
    have := hdouble (show 14 < 15 by omega)
    have := hsmall 14 (m := 4) (by omega)
    omega

end LowDimensionalTopology.Tower
