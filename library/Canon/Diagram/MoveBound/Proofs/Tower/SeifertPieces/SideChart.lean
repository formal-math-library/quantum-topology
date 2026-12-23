/-
Bounded coordinates of a torus of a level with the fibre as first circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFrame
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandTriangulation
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LineWinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFunctional
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassFrame
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Entry
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.FirstVector

/-!
# Coordinates with the fibre first

On a torus of a level with more than one torus and a group that is not commutative a bounded class
that winds trivially along the fibre has bounded periods, not both zero.  So the vector of the
fibre is bounded, and a bounded change of bounded coordinates makes it the first one.

## Main results

* `LowDimensionalTopology.Tower.IsFibreClass.exists_fibreChart`: the change of coordinates.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_fibreChart_of_two_tori`: bounded coordinates.
-/

open Set Topology Complex Diagram
open Manifold3 (tetrahedraSpace)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Coordinates with the fibre first**, from a nonzero pair of periods of size `R` of a map to
the circle that winds trivially along the fibre. -/
theorem IsFibreClass.exists_fibreChart {X T : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {N R : ℕ} {c : ℂ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : IsFibreClass X h) (hc : IsTorusChart N T c d)
    (hTX : T ⊆ X) (hT : connectedComponentIn (frontier X) (c 0) = T) {c' : C(ℂ, X)}
    (hc' : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) {F : C(X, Circle)} {G : C(ℂ, ℝ)}
    {q : ℤ × ℤ} {k : ℤ} (hG : IsPeriodicLift c' F G (k • q)) (hk : k ≠ 0) (hq : q ≠ 0)
    (hq1 : q.1.natAbs ≤ R) (hq2 : q.2.natAbs ≤ R)
    (hkill : circleHom F (c' 0) (h (c' 0)) = 1) :
    ∃ χ δ, IsTorusChart (firstVectorSize N R) T χ δ ∧ χ 0 = c 0 ∧
      ∀ (z : ℂ) (x : X), (x : EuclideanSpace ℝ (Fin 3)) = χ z → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) = χ (z + (s : ℝ))) ∧
          fromPath (qmk l) = h x := by
  obtain ⟨a, b, hab, hloop⟩ := hh.exists_chartPeriod hc hTX hT
  -- the periods vanish on the vector of the fibre
  have h0 : a * q.1 + b * q.2 = 0 := by
    obtain ⟨l, hl, hlh⟩ := hloop 0 (c' 0) (hc' 0)
    have hline := circleHom_line F hG.1 (k := k • q) hG.2 a b l fun s => Subtype.ext (by
      rw [hc', hl, zero_add, Complex.real_smul])
    rw [hlh, hkill] at hline
    have h1 := ofAdd_eq_one.1 hline.symm
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
    exact (mul_eq_zero.1
      (show k * (a * q.1 + b * q.2) = 0 by linear_combination h1)).resolve_left hk
  have ha : a.natAbs ≤ R := by
    have hd : a ∣ q.2 := hab.dvd_of_dvd_mul_left ⟨-q.1, by linarith⟩
    rcases eq_or_ne q.2 0 with hz | hz
    · rw [hz, mul_zero, add_zero] at h0
      rcases mul_eq_zero.1 h0 with rfl | hz'
      · simp
      · exact absurd (Prod.ext hz' hz) hq
    · exact (Int.natAbs_le_of_dvd_ne_zero hd hz).trans hq2
  have hb : b.natAbs ≤ R := by
    have hd : b ∣ q.1 := hab.symm.dvd_of_dvd_mul_left ⟨-q.2, by linarith⟩
    rcases eq_or_ne q.1 0 with hz | hz
    · rw [hz, mul_zero, zero_add] at h0
      rcases mul_eq_zero.1 h0 with rfl | hz'
      · simp
      · exact absurd (Prod.ext hz hz') hq
    · exact (Int.natAbs_le_of_dvd_ne_zero hd hz).trans hq1
  obtain ⟨L, δ, hχ, hL⟩ := hc.exists_firstVector hab ha hb
  refine ⟨_, δ, hχ, by simp, fun z x hx => ?_⟩
  obtain ⟨l, hl, hlh⟩ := hloop (L z) x hx
  refine ⟨l, fun s => ?_, hlh⟩
  rw [hl, Function.comp_apply, map_add,
    show ((s : ℝ) : ℂ) = (s : ℝ) • (1 : ℂ) by simp, map_smul, hL]

/-- **Coordinates with the fibre first on a torus** of a level with more than one torus and a group
that is not commutative. -/
theorem IsSeifertLevel.exists_fibreChart_of_two_tori {t : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
    (hX : IsSeifertLevel t X h) (hne : ¬ IsConnected (frontier X))
    (hcomm : ∃ (x : X) (a b : FundamentalGroup X x), ¬ Commute a b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier X) :
    ∃ χ δ, IsTorusChart (iteratedExp 95 (t + 10)) (connectedComponentIn (frontier X) x) χ δ ∧
      ∀ (z : ℂ) (y : X), (y : EuclideanSpace ℝ (Fin 3)) = χ z → ∃ l : Path y y,
        (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) = χ (z + (s : ℝ))) ∧
          fromPath (qmk l) = h y := by
  classical
  have hfrX := hX.polyhedron.isCompact.isClosed.frontier_subset
  -- a second torus
  obtain ⟨xb, hxb, hab⟩ : ∃ xb ∈ frontier X,
      connectedComponentIn (frontier X) x ≠ connectedComponentIn (frontier X) xb := by
    by_contra! hall
    refine hne ⟨⟨x, hx⟩, ?_⟩
    rw [show frontier X = connectedComponentIn (frontier X) x from
      subset_antisymm (fun y hy => hall y hy ▸ mem_connectedComponentIn hy)
        (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  -- the bounded class of the pair
  have hreg := subset_closure_interior_of_manifold hX.isManifold
  obtain ⟨d₀, d₁, P, P₁, σ, hP, -, -, -⟩ := exists_matched_triangulations (N := 1) (K := 1)
    (W := ℝ) (g := id) (f := fun _ => 0) hX.polyhedron hX.polyhedron hreg hreg
    (hasPiecesOn_affine (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))) _) continuousOn_id
    (bijOn_id _) (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) _)
    continuousOn_const
  rw [Module.finrank_self] at hP
  set B₀ := iteratedExp 40 (t + 1 + 1 + 1 + 10)
  obtain ⟨L, e, hLlen, -, -, heP, hLF⟩ := hP.exists_frame
  have hLc : ∀ m ∈ L, m ∈ (d₀.1, d₀.2 ++ L).2 := fun m hm => List.mem_append_right _ hm
  obtain ⟨z, G, hz, hG, hzb, -, hkill, hnone⟩ :=
    exists_bounded_pairClass hX hne hcomm e hLc hLF hx hxb hab
  set M := pairClassBound d₀.1 with hMdef
  set F : C(X, Circle) := G.comp (e.symm : C(X, tetrahedraSpace (d₀.1, d₀.2 ++ L)))
  set T := connectedComponentIn (frontier X) x with hT
  have hTX : T ⊆ X := (connectedComponentIn_subset _ _).trans hfrX
  -- the torus, the pair and the periods
  obtain ⟨c, d, p, hc, hp, hp1, hp2, ⟨k, hk, θ, hθc, hrep⟩, -⟩ :=
    hX.exists_classTorus_of_cocycle (c := (d₀.1, d₀.2 ++ L)) P e heP hG hLc hzb hkill hx
      (fun u hu => (hLF u).1 (connectedComponentIn_subset _ _ hu)) (hnone x (Or.inl rfl))
  set K := L.length + 2 * M
  set R := iteratedExp 14 (t + K + 10) with hR
  let c' : C(ℂ, X) := ⟨fun z => ⟨c z, hTX (hc.apply_mem z)⟩, hc.continuous.subtype_mk _⟩
  let Gl : C(ℂ, ℝ) := ⟨fun u => k * periodFunctional p u + θ (c u),
    (by fun_prop : Continuous fun u => (k : ℝ) * periodFunctional p u).add
      (hθc.comp_continuous hc.continuous hc.apply_mem)⟩
  have hGl : IsPeriodicLift c' F Gl (k • p) := by
    refine ⟨fun u => ?_, fun u a b => ?_⟩
    · show _ = G (e.symm (c' u))
      rw [hrep (c' u) (hc.apply_mem u)]
      obtain ⟨m, n, hmn⟩ := (hc.eq_iff (d (c u)) u).1 (hc.section_spec _ (hc.apply_mem u)).1
      refine exp_turn_eq.2 ⟨-k * (p.1 * m + p.2 * n), ?_⟩
      show (k : ℝ) * periodFunctional p u + θ (c u) =
        k * periodFunctional p (d (c u)) + θ (c u) + _
      rw [show d (c u) = u + (m + n * I) by rw [← hmn]; ring, periodFunctional_add]
      push_cast
      ring
    · show (k : ℝ) * periodFunctional p (u + (a + b * I)) + θ (c (u + (a + b * I))) = _
      rw [periodFunctional_add, hc.apply_add]
      show _ = (k : ℝ) * periodFunctional p u + θ (c u) + _ + _
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      ring
  have hTc : connectedComponentIn (frontier X) (c 0) = T :=
    (connectedComponentIn_eq (hc.apply_mem 0)).symm
  obtain ⟨χ, δ, hχ, -, hloop⟩ := hX.isFibreClass.exists_fibreChart (R := R) hc hTX hTc
    (c' := c') (fun _ => rfl) hGl hk
    (fun h0 => by simp [h0, isCoprime_zero_left] at hp)
    (by rw [Int.abs_eq_natAbs] at hp1; exact_mod_cast hp1)
    (by rw [Int.abs_eq_natAbs] at hp2; exact_mod_cast hp2) (hkill _)
  refine ⟨χ, δ, hχ.mono ?_, hloop⟩
  -- the bound
  set v := t + 1 + 1 + 1 + 10
  have hv : 10 ≤ v := by omega
  have h2v : ∀ i j, i < j → 2 * iteratedExp i v ≤ iteratedExp j v := fun i j h =>
    (two_mul_iteratedExp_le i (by omega)).trans (iteratedExp_le_iteratedExp h le_rfl)
  have hMv : M ≤ iteratedExp (40 + 22) v := pairClassBound_le hv hP.card_label_le
  have hLv : L.length ≤ iteratedExp (40 + 22) v := by
    have := h2v 40 41 (by omega)
    have := h2v 41 42 (by omega)
    have := h2v 42 43 (by omega)
    have := h2v 43 (40 + 22) (by omega)
    have hB₀ : B₀ = iteratedExp 40 v := rfl
    omega
  have hRv : R ≤ iteratedExp (14 + 65) v := by
    rw [hR, iteratedExp_add]
    refine iteratedExp_mono_right 14 ?_
    have := h2v (40 + 22) 63 (by omega)
    have := h2v 63 64 (by omega)
    have := h2v 64 65 (by omega)
    have := self_le_iteratedExp (40 + 22) v
    omega
  have hvle : v ≤ iteratedExp 1 (t + 10) := by
    rw [show iteratedExp 1 (t + 10) = 2 ^ (t + 10) from rfl, pow_add]
    have := Nat.lt_two_pow_self (n := t)
    omega
  refine (firstVectorSize_le hv hRv hRv).trans ((iteratedExp_mono_right _ hvle).trans ?_)
  rw [← iteratedExp_add]

end LowDimensionalTopology.Tower
