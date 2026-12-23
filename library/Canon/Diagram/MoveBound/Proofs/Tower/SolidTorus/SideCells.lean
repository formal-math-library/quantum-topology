/-
The cells of a solid torus from a flat disc and a curve off it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CutBall
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CutSphere

/-!
# The cells of a solid torus

Cutting along a flat essential disc leaves a ball.  An essential curve of the frontier off the disc
lifts to the ball, where it bounds no disc over the frontier, so the cone on the lift gives the
second disc and the two balls.  All cells are straightened with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_cells_of_flat_disc`: **the cells**.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology Diagram NormalSurface NormalSurfaces
open NormalSurfaces.Retriangulate Manifold3 NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The sizes of the cut piece, of its disc and of the lifted curve lie below one tower. -/
theorem sideCells_bound_le (L w n : ℕ) :
    1400 * (L * (w + 1) ^ 7) ≤ iteratedExp 20 (L + w + n + 30) ∧
      L * (7 * (w * (6 + 128 * 200 ^ 12 + 2) ^ 12)) ≤ iteratedExp 20 (L + w + n + 30) ∧
      (6 * (1400 * (L * (w + 1) ^ 7)) ^ 2 + 128 * n + 2) ^ 12 ≤
        iteratedExp 20 (L + w + n + 30) := by
  set x := L + w + n + 30 with hx
  have hx0 : 0 < x := by omega
  have hbig : ∀ {k a}, 1 ≤ k → a ≤ 128 * x + 1400 → a ≤ iteratedExp k x := fun {k a} hk ha => by
    refine ha.trans (le_trans ?_ (iteratedExp_le_iteratedExp hk le_rfl))
    rw [iteratedExp_succ, iteratedExp_zero]
    have key : ∀ y, 30 ≤ y → 128 * y + 1400 ≤ 2 ^ y := fun y hy => by
      induction y, hy using Nat.le_induction with
      | base => norm_num
      | succ y _ ih => rw [pow_succ]; omega
    exact key x (by omega)
  have hC : (6 + 128 * 200 ^ 12 + 2) ^ 12 ≤ iteratedExp 2 x := by
    have key : ∀ a b c : ℕ, a * b ≤ c → (2 ^ a) ^ b ≤ 2 ^ c := fun a b c hc =>
      (pow_mul 2 a b).symm.trans_le (Nat.pow_le_pow_right two_pos hc)
    refine (Nat.pow_le_pow_left (show 6 + 128 * 200 ^ 12 + 2 ≤ 2 ^ 104 by norm_num) 12).trans ?_
    rw [iteratedExp_succ 1, iteratedExp_succ 0, iteratedExp_zero]
    exact key 104 12 _
      ((show 104 * 12 ≤ 2 ^ 11 by norm_num).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hm : 1400 * (L * (w + 1) ^ 7) ≤ iteratedExp 8 x :=
    iteratedExp_mul_le hx0 (hbig (by norm_num) (by omega))
      (iteratedExp_mul_le hx0 (hbig (by norm_num) (by omega))
        (iteratedExp_pow_le (k := 1) hx0 (hbig le_rfl (by omega)) (hbig le_rfl (by omega))))
  have hup : ∀ {k a}, k ≤ 20 → a ≤ iteratedExp k x → a ≤ iteratedExp 20 x := fun hk ha =>
    ha.trans (iteratedExp_le_iteratedExp hk le_rfl)
  refine ⟨hup (by norm_num) hm, hup (k := 8) (by norm_num)
    (iteratedExp_mul_le hx0 (hbig (by norm_num) (by omega))
      (iteratedExp_mul_le hx0 (hbig (by norm_num) (by omega))
        (iteratedExp_mul_le hx0 (hbig (by norm_num) (by omega)) hC))), ?_⟩
  have hsq : 6 * (1400 * (L * (w + 1) ^ 7)) ^ 2 ≤ iteratedExp 13 x :=
    iteratedExp_mul_le (k := 11) hx0 (hbig (by norm_num) (by omega))
      (iteratedExp_pow_le hx0 hm (hbig (by norm_num) (by omega)))
  have hsum : 6 * (1400 * (L * (w + 1) ^ 7)) ^ 2 + 128 * n + 2 ≤ iteratedExp 14 x := by
    refine le_trans ?_ (two_mul_iteratedExp_le 13 hx0)
    have := hbig (k := 13) (a := 128 * n + 2) (by norm_num) (by omega)
    omega
  exact hup (by norm_num) (iteratedExp_pow_le hx0 hsum (hbig (by norm_num) (by omega)))

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {w n : ℕ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {X R : Set Space3}

/-- **The cells.**  A flat essential disc and an essential curve of the frontier off it cut a
piece of space with a torus as frontier into two straightened balls. -/
theorem exists_cells_of_flat_disc
    (hball : ∀ (t : ℕ) (C : Set Space3), IsPolyhedronWith t C → IsConnected C →
      (interior C).Nonempty → Nonempty (frontier C ≃ₜ sphere (0 : Space3) 1) →
      ∃ (h : Space3 ≃ₜ Space3) (c : AffineBasis (Fin 4) ℝ Space3),
        HasPieces (iteratedExp 30 (t + 30)) h ∧
          h '' frontier C = frontier (convexHull ℝ (range c)))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (h : IsLabelledNumbers V x) (hw : ∀ t, ∑ k, x (t, k) ≤ w)
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hP : InjOn P (tetrahedraSpace d)) (himg : P '' tetrahedraSpace d = X)
    (hfront : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
      (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
    (hXc : IsCompact X) (hXne : (interior X).Nonempty) (hreg : X ⊆ closure (interior X))
    (hman : TopManifold.IsTopologicalManifold 3 X)
    (htorus : Nonempty (frontier X ≃ₜ Circle × Circle)) (hess : IsEssentialDisc (flatSet V x))
    (hR : IsPolyhedronWith n R) {γ : C(Circle, frontier X)} (hγ : Injective γ)
    (hγR : range (fun t => (γ t : Space3)) = R) (hγess : ¬ γ.Nullhomotopic)
    (hoff : Disjoint R (P '' placedBand V x {0})) :
    ∃ (A : Fin 2 → Set Space3) (S : Set Space3) (c : AffineBasis (Fin 4) ℝ Space3)
      (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)),
      X = A 0 ∪ A 1 ∧ A 0 ∩ A 1 = P '' placedBand V x {0} ∪ S ∧
      Disjoint (P '' placedBand V x {0}) S ∧ frontier X ∩ S = R ∧
      (∀ i, frontier (A i) = frontier X ∩ A i ∪ (P '' placedBand V x {0} ∪ S)) ∧
      (∀ i, IsStraightened (iteratedExp 160 ((tetraList d).length + w + n + 30)) c (A i)
        (frontier (A i))) ∧
      IsStraightened (iteratedExp 160 ((tetraList d).length + w + n + 30)) b
        (P '' placedBand V x {0}) (frontier X ∩ P '' placedBand V x {0}) ∧
      IsStraightened (iteratedExp 160 ((tetraList d).length + w + n + 30)) b S (frontier X ∩ S) ∧
      ∀ i, ((frontier X ∩ A i) \ (P '' placedBand V x {0} ∪ S)).Nonempty ∧
        IsPreconnected ((frontier X ∩ A i) \ (P '' placedBand V x {0} ∪ S)) := by
  obtain ⟨X₁, E, E', q, m, rfl, hX₁, hconn, hne, hsph, hq, hqc, hqimg, ⟨e, he, heX, hqe⟩, hfr,
    hinj, hD, hE, hE', hEE, hEi, hE'i, hqE, hqE'⟩ :=
    exists_cut_ball hV h hw hplace hP himg hfront hXc hXne hreg hman htorus hess
  obtain ⟨hb₁, hb₂, hb₃⟩ := sideCells_bound_le (tetraList d).length w n
  set y := (tetraList d).length + w + n + 30 with hy
  set D := P '' placedBand V x {0}
  have hDp : IsPolyhedronWith ((tetraList d).length * (7 * (w * (6 + 128 * 200 ^ 12 + 2) ^ 12)))
      D := by
    have hxi : ∀ i, x i ≤ w := fun i =>
      (Finset.single_le_sum (f := fun k => x (i.1, k)) (fun k _ => Nat.zero_le _)
        (Finset.mem_univ i.2)).trans (hw i.1)
    simpa using isPolyhedronWith_placedDiscs hxi P
  -- the lift of the curve
  have hsub : frontier X ⊆ X := hXc.isClosed.frontier_subset
  have hRX : R ⊆ frontier X := hγR ▸ range_subset_iff.2 fun t => (γ t).2
  have hRD : ∀ a ∈ R, a ∉ D := fun a ha => disjoint_left.1 hoff ha
  set Z := X₁ ∩ q ⁻¹' R with hZdef
  have hZeq : Z = e '' R := by
    refine subset_antisymm (fun a ha => ?_) ?_
    · have hqa : q a ∈ X := hsub (hRX ha.2)
      have hoffe : q (e (q a)) ∉ D := by
        rw [hqe _ hqa]
        exact hRD _ ha.2
      exact ⟨q a, ha.2, hinj ⟨heX hqa, hoffe⟩ ⟨ha.1, hRD _ ha.2⟩ (hqe _ hqa)⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨heX (hsub (hRX hr)), by rw [mem_preimage, hqe r (hsub (hRX hr))]; exact hr⟩
  have hZsub : Z ⊆ X₁ \ q ⁻¹' D := fun a ha => ⟨ha.1, hRD _ ha.2⟩
  have hZi : InjOn q Z := hinj.mono hZsub
  have hZc : IsCompact Z := hX₁.isCompact.of_isClosed_subset
    (hqc.preimage_isClosed_of_isClosed hX₁.isClosed hR.isCompact.isClosed) inter_subset_left
  have hqZ : q '' Z = R := by
    rw [hZeq, image_image]
    exact (EqOn.image_eq fun r hr => hqe r (hsub (hRX hr))).trans (image_id R)
  have hec : ContinuousOn e R := by
    rw [← hqZ]
    refine (Jordan.continuousOn_invFunOn hZc (hqc.mono inter_subset_left) hZi).congr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine (hZi (hZeq ▸ mem_image_of_mem e ha.2) ha ?_).trans (hZi.leftInvOn_invFunOn ha).symm
    exact hqe _ (hsub (hRX ha.2))
  have hcurve : ∀ t, e (γ t) ∈ Z := fun t => hZeq ▸ mem_image_of_mem e (hγR ▸ mem_range_self t)
  have hJ : Jordan.IsJordanCurve Z := by
    refine ⟨fun t => e (γ t), hec.comp_continuous (continuous_subtype_val.comp γ.continuous)
      fun t => hγR ▸ mem_range_self t, fun s t hst => hγ (Subtype.ext ?_), ?_⟩
    · rw [← hqe _ (hsub (γ s).2), ← hqe _ (hsub (γ t).2)]
      exact congrArg q hst
    · rw [hZeq, ← hγR, ← range_comp]
      rfl
  have hnodisc : ∀ Y, IsDiscWithRim Y Z → Y ⊆ X₁ → ¬ MapsTo q Y (frontier X) := by
    rintro _ ⟨j, hjc, hji, rfl, hjZ⟩ hY₁ hYfr
    refine hγess ?_
    let F : C(closedBall (0 : ℂ) 1, frontier X) :=
      ⟨fun z => ⟨q (j z), hYfr (mem_image_of_mem j z.2)⟩,
        ((hqc.comp_continuous (hjc.comp_continuous continuous_subtype_val fun z => z.2)
          fun z => hY₁ (mem_image_of_mem j z.2))).subtype_mk _⟩
    let Λ : C(Circle, frontier X) := F.comp
      ⟨fun z => ⟨z, sphere_subset_closedBall z.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hΛ : Λ.Nullhomotopic := nullhomotopic_of_disc F fun _ => rfl
    have hjZ' : ∀ z : Circle, j z ∈ Z := fun z => hjZ ▸ mem_image_of_mem j z.2
    have hΛi : Injective Λ := fun u v huv => Subtype.ext (hji (sphere_subset_closedBall u.2)
      (sphere_subset_closedBall v.2)
      (hZi (hjZ' u) (hjZ' v) (congrArg (fun a : frontier X => (a : Space3)) huv)))
    have hrange : ∀ t, γ t ∈ range Λ := fun t => by
      obtain ⟨z, hz, hzt⟩ := hjZ.superset (hcurve t)
      refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
      show q (j z) = _
      rw [hzt, hqe _ (hsub (γ t).2)]
    let e₀ : Circle ≃ₜ range Λ :=
      ((Λ.continuous.isClosedEmbedding hΛi).isEmbedding).toHomeomorph
    let σ : C(Circle, Circle) := ⟨fun t => e₀.symm ⟨γ t, hrange t⟩,
      e₀.symm.continuous.comp (γ.continuous.subtype_mk hrange)⟩
    convert hΛ.comp_left σ using 1
    exact ContinuousMap.ext fun t =>
      (congrArg Subtype.val (e₀.apply_symm_apply ⟨γ t, hrange t⟩)).symm
  have hZp : IsPolyhedronWith (iteratedExp 20 y) Z := by
    rw [hZeq]
    exact (hR.image (he.mono_set (hRX.trans hsub)) hec).mono hb₃
  obtain ⟨A, S, c, b, hA, hAA, hDS, hSR, hfrA, hAs, hDs, hSs, hside⟩ := exists_cells_of_cutBall
    hball (hX₁.mono hb₁) hconn hne hsph (hq.mono hb₁) hqc hqimg hfr hinj hD (hDp.mono hb₂) hE hE'
    hEE hEi hE'i hqE hqE' hZp (fun a ha => ⟨ha.1, hRX ha.2, hRD _ ha.2⟩) hJ hnodisc
  have hK : iteratedExp 130 (iteratedExp 20 y + 30) ≤ iteratedExp 160 y := by
    refine (iteratedExp_mono_right 130 (show _ ≤ iteratedExp 21 y from ?_)).trans ?_
    · refine le_trans ?_ (two_mul_iteratedExp_le 20 (by omega))
      have := self_le_iteratedExp 20 y
      omega
    · rw [← iteratedExp_add]
      exact iteratedExp_le_iteratedExp (by norm_num) le_rfl
  exact ⟨A, S, c, b, hA, hAA, hDS, hSR.trans hqZ, hfrA, fun i => (hAs i).mono hK, hDs.mono hK,
    hSs.mono hK, hside⟩

end LowDimensionalTopology.Tower
