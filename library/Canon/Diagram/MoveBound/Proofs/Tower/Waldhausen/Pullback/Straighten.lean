/-
The straightened map of the surface of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.StraightenedComponents
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BandTriangles
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FrontierMatch
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SlideLifts
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.StraightenCertificate
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfacePairs
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceWalkMap

/-!
# Straightening a pulled cut

The surfaces of a pulled cut and of its target are triangulated by their crossing points, the first
is mapped to the second by walks, and on each component that map is straightened.  With the map of
the frontier this gives the straightened cut.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_straightened`: **the straightened cut.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The quantities of a straightened surface lie below towers of fixed height. -/
theorem straighten_arith {k s w a b n m : ℕ} (ha : a ≤ 2 * (s * w)) (hb : b ≤ 2 * (s * s))
    (hn : n ≤ s) (hm : m ≤ s) :
    ∃ A, iteratedExp k (a + b + (w + 1) * (4 * w + 2) + (n + 1 + (m + 1)) + 10) ≤ A ∧
      a * iteratedExp k (a + b + (w + 1) * (4 * w + 2) + (n + 1 + (m + 1)) + 10) ≤ A ∧
      ∀ p ≤ A, ∃ N, ((2 * ((p + w) * (2 ^ 4 * (n + 2))) + 1) ^ (n + 1) + 1) ^ (n + 2) ≤ N ∧
        2 * ((w + 1) * (4 * w + 2) + A + 1) ≤ N ∧
          ∀ K, k + 8 ≤ K → s + N ≤ iteratedExp K (s + w + 10) := by
  set x := s + w + 10 with hx
  have hx0 : 0 < x := by omega
  set M := a + b + (w + 1) * (4 * w + 2) + (n + 1 + (m + 1)) + 10 with hM
  have hpow : ∀ i ≤ 10, x ^ i ≤ iteratedExp 3 x := fun i hi =>
    iteratedExp_pow_le (k := 0) hx0 (by simp) (by simp only [iteratedExp_zero]; omega)
  have hM3 : M ≤ iteratedExp 3 x := by
    refine le_trans ?_ (hpow 4 (by norm_num))
    have h1 : s * w ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    have h2 : s * s ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (w + 1) * (4 * w + 2) ≤ 4 * (x * x) := by nlinarith
    have h6 : 10 * (x * x) ≤ x ^ 4 := by
      calc 10 * (x * x) ≤ (x * x) * (x * x) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = x ^ 4 := by ring
    nlinarith
  have hEk : iteratedExp k M ≤ iteratedExp (k + 3) x := by
    rw [iteratedExp_add k 3]
    exact iteratedExp_mono_right k hM3
  have haM : a ≤ iteratedExp (k + 3) x :=
    le_trans (by omega) (hM3.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  have hmul : a * iteratedExp k M ≤ iteratedExp (k + 5) x := iteratedExp_mul_le hx0 haM hEk
  have hE5 : iteratedExp k M ≤ iteratedExp (k + 5) x :=
    hEk.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
  have hx5 : x ^ 5 ≤ iteratedExp (k + 5) x :=
    (hpow 5 (by norm_num)).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
  have hAA : iteratedExp (k + 5) x ^ iteratedExp (k + 5) x ≤ iteratedExp (k + 8) x :=
    iteratedExp_pow_le hx0 le_rfl le_rfl
  generalize iteratedExp (k + 5) x = A at hmul hE5 hx5 hAA
  have hxA : x ^ 3 ≤ A ∧ 1000 ≤ A := by
    have h3 : x ^ 3 ≤ x ^ 5 := Nat.pow_le_pow_right hx0 (by norm_num)
    have h10 : 10 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact ⟨h3.trans hx5, by omega⟩
  obtain ⟨hxA, hA⟩ := hxA
  have hx1 : x ≤ A := le_trans (Nat.le_self_pow (by norm_num) x) hxA
  have hA3 : A ^ 3 = A * (A * A) := by ring
  refine ⟨A, hE5, hmul, fun p hp => ⟨A ^ ((3 * n + 4) * (n + 2)), ?_, ?_, ?_⟩⟩
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have hbase : 2 * ((p + w) * (2 ^ 4 * (n + 2))) + 1 ≤ A ^ 3 := by
      have h1 : (p + w) * (2 ^ 4 * (n + 2)) ≤ (A + A) * (2 ^ 4 * A) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      have h2 : 100 * (A * A) ≤ A * (A * A) := Nat.mul_le_mul_right _ (by omega)
      have h4 : 1 ≤ A * A := Nat.mul_pos (by omega) (by omega)
      rw [hA3]
      nlinarith
    calc (2 * ((p + w) * (2 ^ 4 * (n + 2))) + 1) ^ (n + 1) + 1
        ≤ (A ^ 3) ^ (n + 1) + (A ^ 3) ^ (n + 1) :=
          Nat.add_le_add (Nat.pow_le_pow_left hbase _)
            (Nat.one_le_pow _ _ (Nat.pow_pos (by omega)))
      _ = 2 * A ^ (3 * n + 3) := by rw [← pow_mul]; ring
      _ ≤ A * A ^ (3 * n + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = A ^ (3 * n + 4) := by ring
  · refine le_trans ?_ (Nat.pow_le_pow_right (show A > 0 by omega)
      (show 3 ≤ (3 * n + 4) * (n + 2) from
        le_trans (by norm_num : 3 ≤ 4 * 2) (Nat.mul_le_mul (by omega) (by omega))))
    have h1 : (w + 1) * (4 * w + 2) ≤ A * (4 * A) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 16 * (A * A) ≤ A * (A * A) := Nat.mul_le_mul_right _ (by omega)
    have h4 : A ≤ A * A := Nat.le_mul_self A
    rw [hA3]
    nlinarith
  · intro K hK
    refine le_trans ?_ (hAA.trans (iteratedExp_le_iteratedExp hK le_rfl))
    have hexp : (3 * n + 4) * (n + 2) + 1 ≤ A := by
      have h1 : (3 * n + 4) * (n + 2) + 1 ≤ x * x * 4 := by
        have := Nat.mul_le_mul (show 3 * n + 4 ≤ 3 * x by omega) (show n + 2 ≤ x by omega)
        have : 1 ≤ x * x := Nat.mul_pos hx0 hx0
        linarith [show 3 * x * x = 3 * (x * x) from mul_assoc 3 x x]
      have h5 : x * x * 4 ≤ x ^ 3 := by
        rw [pow_succ, sq]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (h1.trans h5).trans hxA
    refine le_trans ?_ (Nat.pow_le_pow_right (show A > 0 by omega) hexp)
    rw [pow_succ]
    have h1 : A ^ 1 ≤ A ^ ((3 * n + 4) * (n + 2)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [pow_one] at h1
    have h2 : 2 * A ^ ((3 * n + 4) * (n + 2)) ≤ A ^ ((3 * n + 4) * (n + 2)) * A := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Affine maps on the members of a finite family are pieces on their union. -/
theorem hasPiecesOn_iUnion {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset ι} {Z : ι → Set V} {F : V → W}
    (h : ∀ i ∈ S, ∃ M : V →ᵃ[ℝ] W, EqOn F M (Z i)) :
    HasPiecesOn S.card F (⋃ i ∈ S, Z i) := by
  choose M hM using h
  refine ⟨fun k => M (S.equivFin.symm k).1 (S.equivFin.symm k).2, fun z hz => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
  refine ⟨S.equivFin ⟨i, hi⟩, ?_⟩
  simpa using hM i hi hzi

/-- A map of the frontier and a map of a triangulated surface that meet over the boundary of the
target are one map of both, onto the boundary and the surface of the target. -/
theorem IsMatchedPiece.glued_facts {s : ℕ} {dY d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g Gx : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {U : Set (Fin (d.1 + 1) → ℝ)} {U' : Set (Fin (dY.1 + 1) → ℝ)}
    {G₀ : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {S : Finset (Finset (Fin (d.1 + 1) → ℝ))}
    (hp : IsMatchedPiece s dY X g d P f π) (hGfr : EqOn Gx g (frontier X))
    (hG : ∀ z ∈ U, Gx (P z) = G₀ z) (hG₀ : BijOn G₀ U U')
    (himage : (fun z => g (P z)) '' (U ∩ P ⁻¹' frontier X) =
      U' ∩ edgeSet (tetrahedraSpace dY))
    (hcover : (⋃ t ∈ S, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = U)
    (haff : ∀ t ∈ S, ∃ M : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
      EqOn Gx M (P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)))) :
    ContinuousOn Gx (frontier X ∪ P '' U) ∧ HasPiecesOn (s + S.card) Gx (frontier X ∪ P '' U) ∧
      BijOn Gx (frontier X ∪ P '' U) (edgeSet (tetrahedraSpace dY) ∪ U') ∧
      ∀ z ∈ frontier X ∪ P '' U, Gx z ∈ edgeSet (tetrahedraSpace dY) ↔ z ∈ frontier X := by
  have hedgeY : ∀ z ∈ U, G₀ z ∈ edgeSet (tetrahedraSpace dY) → P z ∈ frontier X := by
    intro z hz he
    obtain ⟨u, ⟨hu, hfu⟩, hue⟩ := himage.superset ⟨hG₀.mapsTo hz, he⟩
    have h : G₀ u = G₀ z := by
      rw [← hG u hu, hGfr hfu]
      exact hue
    exact hG₀.injOn hu hz h ▸ hfu
  have hPU : P '' U = ⋃ t : S, P '' convexHull ℝ ((t : Finset (Fin (d.1 + 1) → ℝ)) : Set _) := by
    rw [← hcover, image_iUnion₂, iUnion_subtype]
  have hclosed : ∀ t : S,
      IsClosed (P '' convexHull ℝ ((t : Finset (Fin (d.1 + 1) → ℝ)) : Set _)) := fun t =>
    (((t : Finset (Fin (d.1 + 1) → ℝ)).finite_toSet.isCompact_convexHull ℝ).image
      P.continuous_of_finiteDimensional).isClosed
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hPU]
    exact (hp.continuousOn.congr hGfr).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion hclosed fun t => by
        obtain ⟨M, hM⟩ := haff t.1 t.2
        exact M.continuous_of_finiteDimensional.continuousOn.congr hM)
      isClosed_frontier (isClosed_iUnion_of_finite hclosed)
  · refine (hp.pieces.congr hGfr.symm).union ?_
    rw [← hcover, image_iUnion₂]
    exact hasPiecesOn_iUnion haff
  · rintro p (hp' | ⟨z, hz, rfl⟩)
    · exact Or.inl (hGfr hp' ▸ hp.bijOn.mapsTo hp')
    · exact Or.inr (hG z hz ▸ hG₀.mapsTo hz)
  · rintro p hp' p' hp'' he
    by_cases hf₀ : p ∈ frontier X <;> by_cases hf₁ : p' ∈ frontier X
    · rw [hGfr hf₀, hGfr hf₁] at he
      exact hp.bijOn.injOn hf₀ hf₁ he
    · obtain ⟨z, hz, rfl⟩ := hp''.resolve_left hf₁
      refine absurd (hedgeY z hz ?_) hf₁
      rw [← hG z hz, ← he, hGfr hf₀]
      exact hp.bijOn.mapsTo hf₀
    · obtain ⟨z, hz, rfl⟩ := hp'.resolve_left hf₀
      refine absurd (hedgeY z hz ?_) hf₀
      rw [← hG z hz, he, hGfr hf₁]
      exact hp.bijOn.mapsTo hf₁
    · obtain ⟨z, hz, rfl⟩ := hp'.resolve_left hf₀
      obtain ⟨z', hz', rfl⟩ := hp''.resolve_left hf₁
      rw [hG z hz, hG z' hz'] at he
      rw [hG₀.injOn hz hz' he]
  · rintro p (hp' | hp')
    · obtain ⟨z, hz, rfl⟩ := hp.bijOn.surjOn hp'
      exact ⟨z, Or.inl hz, hGfr hz⟩
    · obtain ⟨z, hz, rfl⟩ := hG₀.surjOn hp'
      exact ⟨P z, Or.inr ⟨z, hz, rfl⟩, hG z hz⟩
  · rintro p (hp' | ⟨z, hz, rfl⟩)
    · exact ⟨fun _ => hp', fun _ => hGfr hp' ▸ hp.bijOn.mapsTo hp'⟩
    · exact ⟨fun h => hedgeY z hz (hG z hz ▸ h), fun h => hGfr h ▸ hp.bijOn.mapsTo h⟩

/-- **The straightened cut.**  A pulled cut over the cut of its target has a map of its surface
onto that of the target, linear on a triangulation, that extends the map of the frontier and is
tied to the walks of the cut by slides. -/
theorem IsPulledCut.exists_straightened {s w j : ℕ} {dY d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ}
    {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
    {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
    (hY : IsTetrahedronList dY) (hlen : (tetraList dY).length ≤ s) (hlab : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) :
    ∃ G, IsStraightenedCut (iteratedExp 72 (s + w + 10)) dY V y X g d P (placedBand Vd x {0})
      d₁ q f₁ π₁ G := by
  classical
  obtain ⟨pos, hswap, hside⟩ := hy.exists_side hY
  obtain ⟨hdman, hfr, -, -⟩ := hU.exists_frontierTrace hY hp hy
  obtain ⟨T, hTS, hTP, hTn, hTcov, hTv, hTt, hTe, hTb, hTu⟩ :=
    exists_bandTriangles hp.isList hU.label hU.numbers hU.weight_le hdman
  obtain ⟨R, hRS, hRP, hRn, hRcov, hRv, hRt, hRe, hRb, hRu⟩ :=
    exists_bandTriangles hY hy.label hy.numbers hy.weight_le hman
  obtain ⟨hbij, hedge, hmatch, hrim, himage⟩ :=
    hU.exists_frontierMatch hY hp hy hTP hRP hTv hTe hTb hTu hRv hRe hRb hRu
  obtain ⟨κ, hκv, hκ, hκs, hκf, hκw, hκn⟩ :=
    hy.exists_surfacePairs hY hswap hside hRP hRcov hRv hRt hRe
  obtain ⟨GY, _, σ, hσ⟩ := exists_walkValue (isFaceRel_listFace (c := dY))
  obtain ⟨A, A', F, ρ, hB, hFb, hρb, hnull⟩ := hU.exists_surfaceBinding hY hp hy hswap hside hσ
    hTP hTcov hTt (fun e he => (hTb e (Finset.mem_filter.1 he).1).1 he) hκ hκs hκf hκn hmatch
    (fun z hz z' hz' h => (hedge z hz z' hz').1 h)
  obtain ⟨Nw, hwm⟩ := hB.isWalkMap
  set U := placedBand Vd x {0} with hUdef
  have hUd : ∀ z ∈ U, z ∈ tetrahedraSpace d := fun z hz => by
    obtain ⟨-, -, -, -, -, u, hu, rfl, -⟩ := hB.lift z hz
    exact hU.mapsTo_collapse hu.1
  have hUfr : ∀ z ∈ U, P z ∈ frontier X →
      z ∈ ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ)) :=
    fun z hz hfz => hTu.superset ⟨hz, (hfr z (hUd z hz)).2 hfz⟩
  have hdim : Module.finrank ℝ (Fin (d.1 + 1) → ℝ) ≤ d.1 + 1 + (dY.1 + 1) ∧
      Module.finrank ℝ (Fin (dY.1 + 1) → ℝ) ≤ d.1 + 1 + (dY.1 + 1) := by
    simp
  obtain ⟨G₀, T₂, a, b, τ, -, -, hG₀bij, hG₀b, hT₂n, hT₂a, -, hT₂cov, hT₂p, ha, hb, hτ, hτb, hsq,
      hlift, hreach⟩ :=
    exists_straightened_components hdim hTS hTP hRS hRP (fun z hz => by
      rw [hTcov] at hz ⊢
      obtain ⟨p, hpc, hpf⟩ := hU.meets_frontier z hz
      exact ⟨p, hpc, hUfr p (connectedComponentIn_subset _ _ hpc) hpf⟩)
      (fun z hz => by
        rw [hRcov] at hz ⊢
        obtain ⟨p, hpc, hpe⟩ := hy.meets_boundary z hz
        exact ⟨p, hpc, hRu.superset ⟨connectedComponentIn_subset _ _ hpc, hpe⟩⟩)
      hbij hedge hwm hFb hρb hnull
  rw [hTcov] at hG₀bij ha hb hτ
  rw [hRcov] at hG₀bij
  rw [hTcov] at hT₂cov
  have hd₁ : d.1 ≤ s := hp.card_label_le
  obtain ⟨Ab, hE, haE, hN⟩ := straighten_arith (k := 64) (s := s) (w := w) (a := T.card)
    (b := R.card) (n := d.1) (m := dY.1)
    (hTn.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right w hp.card_tetraList_le)))
    (hRn.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hlen))) hd₁ hlab
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := hN T₂.card (hT₂n.trans haE)
  -- the map
  have hinv : ∀ z ∈ U, invFunOn P (tetrahedraSpace d) (P z) = z := fun z hz =>
    hp.injOn.leftInvOn_invFunOn (hUd z hz)
  set Gx : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ :=
    (frontier X).piecewise g fun p => G₀ (invFunOn P (tetrahedraSpace d) p) with hGx
  have hGfr : EqOn Gx g (frontier X) := fun p hp => piecewise_eq_of_mem _ _ _ hp
  have hG : ∀ z ∈ U, Gx (P z) = G₀ z := fun z hz => by
    by_cases hfz : P z ∈ frontier X
    · rw [hGfr hfz, hG₀b (hUfr z hz hfz), hrim z hz hfz]
    · rw [hGx, piecewise_eq_of_notMem _ _ _ hfz, hinv z hz]
  have hbdU : ∀ z ∈ U, P z ∈ frontier X → a z ∈ TriangleSurface.vertices
      (TriangleSurface.boundary T) := fun z hz hfz => by
    obtain ⟨t, ht, u, hu, huz, hua⟩ := ha z hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hUfr z hz hfz)
    obtain ⟨v, hv, hvz⟩ := mem_convexHull_iff_exists_weight.1 hze
    obtain ⟨-, t', ht', het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1
    obtain ⟨hv', hsum⟩ := hv.mono het
    have huv := hTP ht ht' hu hv' (by rw [huz, hsum, hvz])
    refine TriangleSurface.mem_vertices.2 ⟨e, he, by_contra fun h => ?_⟩
    rw [huv, hv.support _ h] at hua
    exact lt_irrefl 0 hua
  obtain ⟨T', κ', c, c', l, r, hcn, hcc, hct, hcm, hca, hce, hck, hcs, hcf⟩ :=
    hB.exists_certificate (N := N) (B := Ab) (Gx := Gx) hp hswap hside hU hσ hTS.card_eq hTcov
      hTt hRt hκf (fun r hr => (hκv r hr).2.2) hκw hT₂a hT₂cov hT₂p ha hb
      (fun z hz => (hτ z hz).mono hE)
      (fun z hz hfz => by
        obtain ⟨hb', hτ'⟩ := hτb z (hUfr z hz hfz)
        rw [← hFb _ (hbdU z hz hfz)] at hb' hτ'
        exact ⟨hb', hτ'⟩)
      hsq hG hN₁ hN₂
  obtain ⟨hslide, htwin⟩ :=
    hB.exists_slideLifts hY hy hswap hside hU hσ hTcov hTt hκ hκs hκf hκw hlift hreach
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    hp.glued_facts hGfr hG hG₀bij himage hcc hca
  have hN₄ := hN₃ 72 le_rfl
  exact ⟨Gx, h₁, (h₂.mono (Nat.add_le_add_left hcn s)).mono hN₄, hGfr, h₃, h₄,
    ⟨T', κ', c, c', l, r, hcn.trans ((Nat.le_add_left N s).trans hN₄), hcc, hct, hcm, hca, hce,
      fun t ht z hz => by
        obtain ⟨e₁, e₂, e₃, e₄, e₅, k, hk, hw⟩ := hck t ht z hz
        exact ⟨e₁, e₂, e₃, e₄, e₅, k, hk.trans ((Nat.le_add_left N s).trans hN₄), hw⟩,
      hcs, hcf⟩, hslide, htwin⟩

end LowDimensionalTopology.Tower
