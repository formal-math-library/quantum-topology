/-
A piece pulled to the cut of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutTargetMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Ladder
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Relisted
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetFilling
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.ComposedEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutPiece
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutTracks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.Equivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FineCover
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FrontierMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.Preimage
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.Straighten
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TrackLabels
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.ImageSquares

/-!
# Pulling a piece to the cut of its target

The piece is cut along the preimage of the surface of the target and its frontier goes to the
boundary of the list of the cut target by the lift of the straightened map.  Tracks from that map
to the walks and the equivalence of the cut groupoids list the cut piece anew as a piece pulled
from the cut target.

## Main results

* `LowDimensionalTopology.Tower.exists_pulled_cut_of_straightened`: **the pulled cut.**
* `LowDimensionalTopology.Tower.exists_pulled_cut`: a matched piece cut over the cut of its target, the
  step of `LowDimensionalTopology.Tower.exists_level_step`.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A point of a segment in a simplex has the carrier of an end under a map into weights that is
affine on the simplex. -/
theorem ne_zero_of_segment {N K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : (Fin N → ℝ) →ₗ[ℝ] E} {g : E → Fin K → ℝ} {S : Set (Fin N → ℝ)}
    (hg : ∃ A : E →ᵃ[ℝ] Fin K → ℝ, EqOn g A (R '' S)) (hnn : ∀ u ∈ S, ∀ i, 0 ≤ g (R u) i)
    {z r : Fin N → ℝ} {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) (hz : z ∈ S) (hr : r ∈ S)
    (hv : μ • z + (1 - μ) • r ∈ S) {i : Fin K} (hi : g (R z) i ≠ 0) :
    g (R (μ • z + (1 - μ) • r)) i ≠ 0 := by
  obtain ⟨A, hA⟩ := hg
  have hzi : 0 < g (R z) i := lt_of_le_of_ne (hnn z hz i) hi.symm
  have hri := hnn r hr i
  rw [hA (mem_image_of_mem R hz)] at hzi
  rw [hA (mem_image_of_mem R hr)] at hri
  rw [hA (mem_image_of_mem R hv), map_add, map_smul, map_smul,
    Convex.combo_affine_apply (by ring)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (add_pos_of_pos_of_nonneg (mul_pos hμ.1 hzi) (mul_nonneg (by linarith [hμ.2]) hri)).ne'

/-- A map that is affine on each of finitely many sets has as many pieces on what they cover. -/
theorem hasPiecesOn_card {α : Type*} {T : Finset α} {K : ℕ}
    {g : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {C : α → Set (EuclideanSpace ℝ (Fin 3))}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ ⋃ t ∈ T, C t)
    (hg : ∀ t ∈ T, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] Fin K → ℝ, EqOn g A (C t)) :
    HasPiecesOn T.card g S := by
  choose A hA using hg
  refine ⟨fun i => A _ (T.equivFin.symm i).2, fun z hz => ?_⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hS hz)
  refine ⟨T.equivFin ⟨t, ht⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hA t ht hzt

/-- A point of two simplices off the faces opposite a vertex of each, or the middle of two
vertices of one simplex, lies on segments from the two vertices. -/
theorem exists_common_segment {N : ℕ} {t t' : Finset (Fin N → ℝ)} {z z' v : Fin N → ℝ}
    (hz : z ∈ t) (hz' : z' ∈ t') (hv : v ∈ convexHull ℝ (t : Set (Fin N → ℝ)))
    (hv' : v ∈ convexHull ℝ (t' : Set (Fin N → ℝ)))
    (h : z' ∈ t ∨ v ∉ convexHull ℝ ((t : Set (Fin N → ℝ)) \ {z}) ∧
      v ∉ convexHull ℝ ((t' : Set (Fin N → ℝ)) \ {z'})) :
    ∃ v, (∃ r ∈ convexHull ℝ (t : Set (Fin N → ℝ)),
        ∃ μ ∈ Ioc (0 : ℝ) 1, v = μ • z + (1 - μ) • r) ∧
      ∃ t₂ : Finset (Fin N → ℝ), (t₂ = t ∨ t₂ = t') ∧ z' ∈ convexHull ℝ (t₂ : Set (Fin N → ℝ)) ∧
        ∃ r ∈ convexHull ℝ (t₂ : Set (Fin N → ℝ)),
          ∃ μ ∈ Ioc (0 : ℝ) 1, v = μ • z' + (1 - μ) • r := by
  rcases h with h | ⟨h, h'⟩
  · refine ⟨(1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • z',
      ⟨z', subset_convexHull ℝ _ h, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
      t, Or.inl rfl, subset_convexHull ℝ _ h, z, subset_convexHull ℝ _ hz, 1 / 2,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num [add_comm]
  · exact ⟨v, exists_eq_segment_of_notMem hz hv h, t', Or.inr rfl, subset_convexHull ℝ _ hz',
      exists_eq_segment_of_notMem hz' hv' h'⟩

/-- The numbers of a pulled cut lie below one tower. -/
theorem pulled_cut_bounds {s w t : ℕ} {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hΦ : ∀ n, Φ n ≤ iteratedExp 3 (s + n + 10)) (hsw : s ≤ w)
    (hw : w ≤ iteratedExp 700 (s + 10)) (ht : t ≤ iteratedExp 8 (18 * w + 11)) :
    t ≤ iteratedExp 800 (s + 10) ∧ w ≤ iteratedExp 800 (s + 10) ∧
      64 ^ (s + 2) ^ 2 * w ≤ iteratedExp 800 (s + 10) ∧
      64 ^ (s + 2) ^ 2 + (64 ^ (s + 2) ^ 2 * (w + 2) + 1) ≤ iteratedExp 800 (s + 10) ∧
      (Φ (6 * w + 6) + 6 * w + 6) ^ 5 * 64 ^ (s + 2) ^ 2 + 64 ^ (s + 2) ^ 2 +
        (2 * (w + 2) * 64 ^ (s + 2) ^ 2 + 2 * (64 ^ (s + 2) ^ 2 * (w + 2) + 1) + 3) + 2 ≤
          iteratedExp 800 (s + 10) := by
  set B₀ := 64 ^ (s + 2) ^ 2
  set E := (Φ (6 * w + 6) + 6 * w + 6) ^ 5
  set W := iteratedExp 800 (s + 10)
  have hx : 0 < s + 10 := by omega
  have hc : ∀ k, ∀ n ≤ 1024, n ≤ iteratedExp (k + 1) (s + 10) := fun k n hn =>
    hn.trans ((show 1024 ≤ iteratedExp 1 (s + 10) by
      rw [iteratedExp_succ, iteratedExp_zero]
      exact (show 1024 = 2 ^ 10 by norm_num) ▸
        Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (iteratedExp_le_iteratedExp (by omega) le_rfl))
  have up : ∀ {a j k}, j ≤ k → a ≤ iteratedExp j (s + 10) → a ≤ iteratedExp k (s + 10) :=
    fun h ha => ha.trans (iteratedExp_le_iteratedExp h le_rfl)
  have hwc : 18 * w + 11 ≤ iteratedExp 705 (s + 10) :=
    up (show 704 ≤ 705 by omega) (iteratedExp_linear_le hx (hc 700 18 (by norm_num))
      (up (by omega) hw) (hc 700 11 (by norm_num)))
  have hB : B₀ ≤ iteratedExp 6 (s + 10) := by
    refine up (show 6 ≤ 6 by omega) (iteratedExp_pow_le (k := 3) hx (hc 2 64 (by norm_num)) ?_)
    refine up (show 3 ≤ 3 by omega) (iteratedExp_pow_le (k := 0) hx ?_ ?_) <;>
      rw [iteratedExp_zero] <;> omega
  have hΦw : Φ (6 * w + 6) ≤ iteratedExp 708 (s + 10) := by
    refine (hmono (show 6 * w + 6 ≤ 18 * w + 11 by omega)).trans ((hΦ _).trans ?_)
    rw [show 708 = 3 + 705 from rfl, iteratedExp_add]
    refine (iteratedExp_mono_right 3 ?_).trans (le_refl _)
    calc s + (18 * w + 11) + 10 ≤ 19 * w + 21 := by omega
      _ ≤ _ := up (show 704 ≤ 705 by omega) (iteratedExp_linear_le hx (hc 700 19 (by norm_num))
        (up (by omega) hw) (hc 700 21 (by norm_num)))
  have hsum : Φ (6 * w + 6) + 6 * w + 6 ≤ iteratedExp 710 (s + 10) := by
    have : 2 * iteratedExp 709 (s + 10) ≤ iteratedExp 710 (s + 10) :=
      two_mul_iteratedExp_le 709 hx
    have := up (show 708 ≤ 709 by omega) hΦw
    have := up (show 705 ≤ 709 by omega) hwc
    omega
  have hEb : E ≤ iteratedExp 713 (s + 10) :=
    iteratedExp_pow_le hx hsum (hc 709 5 (by norm_num))
  have hT' : t ≤ iteratedExp 713 (s + 10) := by
    refine ht.trans ?_
    rw [show 713 = 8 + 705 from rfl, iteratedExp_add]
    exact iteratedExp_mono_right 8 hwc
  have hEB : E * B₀ ≤ iteratedExp 715 (s + 10) :=
    iteratedExp_mul_le hx hEb (up (by omega) hB)
  have hBw : B₀ * (w + 2) ≤ iteratedExp 715 (s + 10) :=
    iteratedExp_mul_le hx (up (show 6 ≤ 713 by omega) hB)
      ((show w + 2 ≤ 18 * w + 11 by omega).trans (up (by omega) hwc))
  have h719 : 16 * iteratedExp 715 (s + 10) ≤ W := by
    have h1 : 2 * iteratedExp 715 (s + 10) ≤ iteratedExp 716 (s + 10) :=
      two_mul_iteratedExp_le 715 hx
    have h2 : 2 * iteratedExp 716 (s + 10) ≤ iteratedExp 717 (s + 10) :=
      two_mul_iteratedExp_le 716 hx
    have h3 : 2 * iteratedExp 717 (s + 10) ≤ iteratedExp 718 (s + 10) :=
      two_mul_iteratedExp_le 717 hx
    have h4 : 2 * iteratedExp 718 (s + 10) ≤ iteratedExp 719 (s + 10) :=
      two_mul_iteratedExp_le 718 hx
    have h5 : iteratedExp 719 (s + 10) ≤ W := iteratedExp_le_iteratedExp (by omega) le_rfl
    clear_value W E B₀
    omega
  have hB' := up (show 6 ≤ 715 by omega) hB
  have hw' := up (show 705 ≤ 715 by omega) hwc
  have hpos : 11 ≤ iteratedExp 715 (s + 10) := hc 714 11 (by norm_num)
  have hBw' : B₀ * w ≤ B₀ * (w + 2) := Nat.mul_le_mul_left B₀ (by omega)
  have hcomm : 2 * (w + 2) * B₀ = 2 * (B₀ * (w + 2)) := by ring
  rw [hcomm]
  exact ⟨hT'.trans (iteratedExp_le_iteratedExp (by omega) le_rfl), by omega, by omega, by omega,
    by omega⟩

variable {s w j : ℕ} {dY d d₁ dZ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {LZ Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
  {G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop} {Φ : ℕ → ℕ}

/-- A straightened cut of given numbers is one of larger numbers. -/
theorem IsStraightenedCut.mono {w' : ℕ} {U : Set (Fin (d.1 + 1) → ℝ)}
    (h : IsStraightenedCut w dY V y X g d P U d₁ q f₁ π₁ G) (hw : w ≤ w') :
    IsStraightenedCut w' dY V y X g d P U d₁ q f₁ π₁ G :=
  { h with
    pieces := h.pieces.mono hw
    certificate :=
      have ⟨T, κ, a, a', l, r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h.certificate
      ⟨T, κ, a, a', l, r, h₁.trans hw, h₂, h₃, h₄, h₅, h₆, fun t ht z hz =>
        have ⟨e₁, e₂, e₃, e₄, e₅, k, hk, e₆⟩ := h₇ t ht z hz
        ⟨e₁, e₂, e₃, e₄, e₅, k, hk.trans hw, e₆⟩, h₈, h₉⟩ }

/-- At a point of the frontier of a cut piece some vertex of the cut target carries weight and
has the end of the track on its side. -/
theorem IsPulledCut.exists_track_label (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
    (hc : IsBandCollapse dY V y dZ LZ Q) (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    {z : Fin (d₁.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d₁)
    (hzfr : q z ∈ placedBand Vd x {0} ∨ P (q z) ∈ frontier X) {u : Fin (dZ.1 + 1) → ℝ}
    (hu : u ∈ tetrahedraSpace dZ ∧ Q u = G (P (q z))) {k : Fin (dY.1 + 1)}
    (hk : G (P (q z)) k ≠ 0)
    (hkside : (P (q z) ∈ frontier X → ∃ b, z b ≠ 0 ∧ k = f₁ b) ∧
      (z ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos → P (q z) ∉ frontier X →
        IsPositiveLabel (IsCrossed V y) pos (G (P (q z))) k) ∧
      (z ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) → P (q z) ∉ frontier X →
        IsPositiveLabel (IsCrossed V y) (swap pos) (G (P (q z))) k))
    (hold : P (q z) ∈ frontier X → ∀ b, z b = 0 ∨ LZ u (f₁ b) = 0 ∨
      IsSideLabel (placedBand V y {0}) (LZ u) (f₁ b))
    (hpos : z ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos → ∀ i i', IsCrossed V y i i' →
      pos i i' → G (P (q z)) i' = 0 ∨ LZ u i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ u) i)
    (hneg : z ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) → ∀ i i', IsCrossed V y i i' →
      pos i' i → G (P (q z)) i' = 0 ∨ LZ u i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ u) i) :
    ∃ c : Fin (dZ.1 + 1), u c ≠ 0 ∧ (c : ℕ) ∈ dZ.2.flatten ∧ LZ (Pi.single c 1) k ≠ 0 ∧
      IsSideLabel (placedBand V y {0}) (LZ (Pi.single c 1)) k := by
  obtain ⟨hu, hQ⟩ := hu
  obtain ⟨hkold, hkpos, hkneg⟩ := hkside
  have hne : LZ u k ≠ 0 := fun h => hk (hQ ▸ (hc.supp _ hu _).2 h)
  refine hc.exists_vertex_sideLabel hY hy hu ?_
  by_cases hX : P (q z) ∈ frontier X
  · obtain ⟨b, hb, rfl⟩ := hkold hX
    exact ((hold hX b).resolve_left hb).resolve_left hne
  rcases hU.mem_endSheet_or hside hswap hz (hzfr.resolve_right hX) with h | h
  · obtain ⟨i', hi, hi', hp'⟩ := hkpos h hX
    exact ((hpos h _ i' hi hp').resolve_left hi').resolve_left hne
  · obtain ⟨i', hi, hi', hp'⟩ := hkneg h hX
    exact ((hneg h _ i' hi hp').resolve_left hi').resolve_left hne

/-- **A piece pulled to the cut of its target**, from the preimage of the surface and its
straightened map. -/
theorem exists_pulled_cut_of_straightened (hY : IsTetrahedronList dY)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding e)
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    {φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y)}
    (hZ : IsTetrahedronList dZ) (hZlen : (tetraList dZ).length ≤ s) (hZlab : dZ.1 ≤ s)
    (hφ : ∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = LZ z)
    (hmem : ∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
      LZ (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4))
    (hc : IsBandCollapse dY V y dZ LZ Q)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (hmono : Monotone Φ) (hΦ : ∀ n, Φ n ≤ iteratedExp 3 (s + n + 10))
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l')
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hG : IsStraightenedCut w dY V y X g d P (placedBand Vd x {0}) d₁ q f₁ π₁ G)
    (hsw : s ≤ w) (hw : w ≤ iteratedExp 700 (s + 10)) :
    ∃ (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ)
      (r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (∀ {m : ℕ} (ι : (Fin (dY.1 + 1) → ℝ) → Fin m → ℝ) (ι₁ : (Fin (dZ.1 + 1) → ℝ) → Fin m → ℝ)
        (p : (Fin m → ℝ) → Fin m → ℝ), Injective ι → EqOn (p ∘ ι₁) (ι ∘ Q) (tetrahedraSpace dZ) →
        IsCutOver (iteratedExp 2048 (s + 10)) (ι '' edgeSet (tetrahedraSpace dY)) p X (ι ∘ g) X₁
          (ι₁ ∘ g₁) r) ∧
      ∃ d' P' f' π', IsPulledPiece (iteratedExp 2048 (s + 10)) dZ X₁ g₁ d' P' f' π' := by
  classical
  have hmark := hy.isMarking hY
  have hFoff := hmark.isFaceRel_offFaces
  obtain ⟨hpoly, hreg, hman₁, hirr, hfr, r, -, hover⟩ := exists_cut_piece hp.isList hU.label
    hU.numbers hU.two_sided hp.injOn hp.image_eq hp.subset_closure_interior hp.frontier_faces
    hp.isManifold hp.isIrreducible hU.meets_frontier hU.isList hU.card_tetraList_le
    hU.isBandCollapse
  obtain ⟨g₁, hg₁c, hg₁bij, hg₁Q, hg₁old, hg₁pos, hg₁neg⟩ :=
    hU.exists_frontierMap hY hy hp hG hc hswap hside hman hemb
  obtain ⟨Tc, a, κ, l, hTcw, hTcover, hTcprop, htrack, hsquare⟩ :=
    hU.exists_cut_tracks hY hy hp hG hswap hside hmono hfill
  set Fr := {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)}
  set R := P.comp L
  have hRcoe : ⇑R = P ∘ L := rfl
  have hinj : InjOn (P ∘ L) (tetrahedraSpace d₁) := hp.injOn.comp hU.injOn_place fun u hu =>
    cutComplement_subset_space hp.isList hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
  -- the fine cover of the frontier
  obtain ⟨T, hTcard, hTun, hTprop⟩ := exists_fine_cover (w := 18 * w + 1) (n := d₁.1 + 1)
    (N := dY.1 + 1) (dZ := dZ) (by omega) (by have := hU.card_label_le; omega) Q
    (fun m hm => hc.injOn_member hm) Tc (by omega)
    (fun C hC => ⟨(hTcprop C hC).1, (hTcprop C hC).2.1⟩)
    R (hTcover ▸ hinj.mono fun u hu => hu.1) g₁ (hTcover ▸ hg₁c)
    (hTcover ▸ by rintro _ ⟨u, hu, rfl⟩; exact (hg₁Q u hu.1 hu.2).1)
    (fun C hC => (hTcprop C hC).2.2.imp fun A hA v hv => by
      obtain ⟨hv₁, hv₂⟩ := hTcover.subset (mem_biUnion hC hv)
      exact ((hg₁Q v hv₁ hv₂).2).trans (hA hv))
  have hTFr : ∀ t ∈ T, convexHull ℝ (t : Set (Fin (d₁.1 + 1) → ℝ)) ⊆ Fr := fun t ht v hv =>
    hTcover.subset (hTun.subset (mem_biUnion ht hv))
  have hpieces : HasPiecesOn T.card g₁ (frontier ((P ∘ L) '' tetrahedraSpace d₁)) := by
    rw [hfr]
    refine hasPiecesOn_card (T := T)
      (C := fun t => R '' convexHull ℝ (t : Set (Fin (d₁.1 + 1) → ℝ))) ?_
      fun t ht => (hTprop t ht).2.2.2.1
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 (hTun.superset (hTcover.superset hu))
    exact mem_iUnion₂.2 ⟨t, ht, mem_image_of_mem R hut⟩
  -- the walks
  obtain ⟨ζ, ρ, τ, hζ, hvert, hζnull, hζlift, hζto, hτ, hτsquare⟩ :=
    hy.exists_cut_walkMap hY hZ φ hφ hmem hZlen hZlab
  obtain ⟨hnull, hlift, hto⟩ := cut_equivalence hY hp hy hmark hfill hU hG
  obtain ⟨-, hwalk, hnull', hlift', hto'⟩ := exists_composed_equivalence hY hy hp hU hζ
    (fun i hi => (hvert i hi).1) hζnull hζlift hζto hnull hlift hto
  -- the tracks
  have hlabel : ∀ z ∈ Fr, ∃ c : Fin (dZ.1 + 1), g₁ (P (L z)) c ≠ 0 ∧ (c : ℕ) ∈ dZ.2.flatten ∧
      LZ (Pi.single c 1) (κ z) ≠ 0 ∧
      IsSideLabel (placedBand V y {0}) (LZ (Pi.single c 1)) (κ z) := fun z hz =>
    hU.exists_track_label hY hy hc hswap hside hz.1 hz.2 (hg₁Q z hz.1 hz.2) (htrack z hz.1 hz.2).2.1
      (htrack z hz.1 hz.2).2.2.2 (hg₁old z hz.1) (hg₁pos z) (hg₁neg z)
  choose! cz hcz using hlabel
  have hmiss : ∀ {p : Fin (dY.1 + 1) → ℝ} {i}, IsSideLabel (placedBand V y {0}) p i →
      ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r) • p + r • Pi.single i 1 ∉ placedBand V y {0} := fun h r hr =>
    Set.disjoint_left.1 h.2 ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩
  set B₀ := 64 ^ (s + 2) ^ 2 with hB₀
  set E := (Φ (6 * w + 6) + 6 * w + 6) ^ 5 with hE
  set τZ : (Fin (d₁.1 + 1) → ℝ) → List (Fin (dZ.1 + 1)) := fun z =>
    τ (cz z) (κ z) ++ (walkImage ζ ρ (l z)).reverse
  have hτZ : ∀ z ∈ Fr, IsTrack (listFace dZ) (B₀ + (B₀ * (w + 2) + 1)) (τZ z) (cz z)
      (ζ (f₁ (a z))) := fun z hz => by
    obtain ⟨-, hκ, hl, -⟩ := htrack z hz.1 hz.2
    obtain ⟨-, hflat, hne, hsl⟩ := hcz z hz
    obtain ⟨m, hm, -, hmκ⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
      (hc.mapsTo (hg₁Q z hz.1 hz.2).1)
    refine (hτ _ _ hflat hne (hmiss hsl)).append
      (hζ.isTrack_walkImage isFaceRel_listFace hl.head hl.last (hl.edges hFoff)
        hl.length_le).reverse
      (listFace_self_iff.2 (hvert _ (List.mem_flatten.2 ⟨m, hm,
        not_not.1 fun hn => hκ ((hg₁Q z hz.1 hz.2).2 ▸ hmκ _ hn)⟩)).1)
  have hsquareZ : ∀ t ∈ T, ∀ t' ∈ T, ∀ z ∈ t, ∀ z' ∈ t',
      (∃ v ∈ convexHull ℝ (t : Set (Fin (d₁.1 + 1) → ℝ)),
        v ∈ convexHull ℝ (t' : Set (Fin (d₁.1 + 1) → ℝ)) ∧
        (z' ∈ t ∨ v ∉ convexHull ℝ ((t : Set (Fin (d₁.1 + 1) → ℝ)) \ {z}) ∧
          v ∉ convexHull ℝ ((t' : Set (Fin (d₁.1 + 1) → ℝ)) \ {z'}))) →
      MovesWithin (listFace dZ)
        (E * B₀ + B₀ + (2 * (w + 2) * B₀ + 2 * (B₀ * (w + 2) + 1) + 3) + 2)
        (τZ z ++ (walkImage ζ ρ (π₁ (a z) (a z')) ++ (τZ z').reverse)) [cz z, cz z'] := by
    rintro t ht t' ht' z hz z' hz' ⟨v, hv, hv', hcase⟩
    obtain ⟨v, ⟨r, hr, μ, hμ, e⟩, t₂, ht₂', hz₂, r', hr', μ', hμ', e'⟩ :=
      exists_common_segment hz hz' hv hv' hcase
    have ht₂ : t₂ ∈ T := by rcases ht₂' with rfl | rfl <;> assumption
    have hz₁ := subset_convexHull ℝ (t : Set (Fin (d₁.1 + 1) → ℝ)) hz
    have hzF : z ∈ Fr := hTFr t ht (subset_convexHull ℝ _ hz)
    have hzF' : z' ∈ Fr := hTFr t' ht' (subset_convexHull ℝ _ hz')
    have hcarrier : ∀ {t₁} {z r : Fin (d₁.1 + 1) → ℝ} {μ : ℝ}, t₁ ∈ T →
        r ∈ convexHull ℝ (t₁ : Set (Fin (d₁.1 + 1) → ℝ)) →
        z ∈ convexHull ℝ (t₁ : Set (Fin (d₁.1 + 1) → ℝ)) → μ ∈ Ioc (0 : ℝ) 1 →
        v = μ • z + (1 - μ) • r → v ∈ Fr ∧ ∀ c, g₁ (P (L z)) c ≠ 0 → g₁ (P (L v)) c ≠ 0 := by
      intro t₁ z r μ ht₁ hr hz hμ e
      have hv : v ∈ convexHull ℝ (t₁ : Set (Fin (d₁.1 + 1) → ℝ)) :=
        e ▸ convex_convexHull ℝ _ hz hr hμ.1.le (by linarith [hμ.2]) (by ring)
      refine ⟨hTFr t₁ ht₁ hv, fun c hc => ?_⟩
      subst e
      refine ne_zero_of_segment (g := g₁) (hTprop t₁ ht₁).2.2.2.1 (fun u hu i => ?_) hμ hz hr hv hc
      obtain ⟨-, -, h1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
        (hg₁Q u (hTFr t₁ ht₁ hu).1 (hTFr t₁ ht₁ hu).2).1
      exact h1.1 i
    obtain ⟨hvF, hsupp⟩ := hcarrier ht hr hz₁ hμ e
    obtain ⟨-, hsupp'⟩ := hcarrier ht₂ hr' hz₂ hμ' e'
    obtain ⟨hc₁, -, hne, hsl⟩ := hcz z hzF
    obtain ⟨hc₂, -, hne', hsl'⟩ := hcz z' hzF'
    obtain ⟨m, hm, -, hm0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
      (hg₁Q v hvF.1 hvF.2).1
    have hmem' : ∀ {c}, g₁ (P (L v)) c ≠ 0 → (c : ℕ) ∈ m := fun h =>
      not_not.1 fun hn => h (hm0 _ hn)
    have hface : listFace dZ (cz z) (cz z) (cz z') :=
      ⟨m, hm, hmem' (hsupp _ hc₁), hmem' (hsupp _ hc₁), hmem' (hsupp' _ hc₂)⟩
    obtain ⟨C₁, hC₁, hsub₁⟩ := (hTprop t ht).2.2.1
    obtain ⟨C₂, hC₂, hsub₂⟩ := (hTprop t₂ ht₂).2.2.1
    have hsq := hsquare z z' v ⟨C₁, hC₁, r, hsub₁ hr, hsub₁ hz₁, μ, hμ, e⟩
      ⟨C₂, hC₂, r', hsub₂ hr', hsub₂ hz₂, μ', hμ', e'⟩
    obtain ⟨-, -, hl, -⟩ := htrack z hzF.1 hzF.2
    obtain ⟨-, -, hl', -⟩ := htrack z' hzF'.1 hzF'.2
    exact hζ.movesWithin_image_square hFoff isFaceRel_listFace hl hl'
      (hU.isWalkMap.ends (a z) (a z')) hsq
      (hτsquare _ _ _ _ hface hne (hmiss hsl) hne' (hmiss hsl')).2
  -- the bounds
  set W := iteratedExp 800 (s + 10)
  obtain ⟨hTW, hwW, hBwW, htrackW, hsqW⟩ := pulled_cut_bounds hmono hΦ hsw hw hTcard
  obtain ⟨d', P', f', π', hpulled⟩ := exists_relisted_piece (w := W) (g := g₁) (P := R)
    (f := ζ ∘ f₁) (π := fun a b => walkImage ζ ρ (π₁ a b)) hU.isList
    (hU.card_tetraList_le.trans hwW) (hRcoe ▸ hinj) rfl (hpoly.mono hwW) hreg hman₁ hirr
    (hpieces.mono hTW) (hfr ▸ hg₁c) (hfr ▸ hg₁bij)
    (hwalk.mono hBwW ((mul_comm w B₀).trans_le hBwW)) hnull' hlift' hto' T hTW cz a τZ
    (by rw [hTun, hTcover]; exact hfr.symm)
    (fun t ht => ⟨(hTprop t ht).1, (hTprop t ht).2.1⟩) (fun t ht u hu => (hTFr t ht hu).1)
    (fun t ht => (hTprop t ht).2.2.2.1)
    (fun t ht z hz => ⟨(htrack z (hTFr t ht (subset_convexHull ℝ _ hz)).1
      (hTFr t ht (subset_convexHull ℝ _ hz)).2).1, (hcz z (hTFr t ht (subset_convexHull ℝ _ hz))).1,
      (hτZ z (hTFr t ht (subset_convexHull ℝ _ hz))).mono htrackW⟩)
    (fun t ht t' ht' z hz z' hz' h => (hsquareZ t ht t' ht' z hz z' hz' h).mono hsqW)
  have h2048 : iteratedExp 32 (W + 10) ≤ iteratedExp 2048 (s + 10) := by
    refine (iteratedExp_mono_right 32 (show W + 10 ≤ iteratedExp 801 (s + 10) from ?_)).trans ?_
    · have h := two_mul_iteratedExp_le 800 (show 0 < s + 10 by omega)
      have := self_le_iteratedExp 800 (s + 10)
      have h' : 2 * iteratedExp 800 (s + 10) ≤ iteratedExp 801 (s + 10) := h
      omega
    · rw [← iteratedExp_add]
      exact iteratedExp_le_iteratedExp (by omega) le_rfl
  refine ⟨_, g₁, r, fun {m} ι ι₁ p hι hpι => ?_, d', P', f', π', hpulled.mono h2048⟩
  refine (hover (ι ∘ g) (ι₁ ∘ g₁) (ι ∘ G) p _ (hι.comp_injOn hG.bijOn.injOn)
    (fun z hz => congrArg ι (hG.eqOn hz)) (fun z hz => ?_) fun u hu hufr => ?_).mono
    (hwW.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  · rw [comp_apply, hι.mem_set_image]
    exact hG.mem_edgeSet_iff z hz
  · obtain ⟨hmem, hQz⟩ := hg₁Q u hu hufr
    exact (hpι hmem).trans (congrArg ι hQz)

/-- **A matched piece cut over the cut of its target.** -/
theorem exists_pulled_cut
    (s j : ℕ) (dY d : ℕ × List (List ℕ)) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ)
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    (π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1)))
    (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
    (y : Fin (tetraList dY).length × Fin 10 → ℕ) (dZ : ℕ × List (List ℕ))
    (Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
    (φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y))
    (LZ : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
    (hY : IsTetrahedronList dY) (hlen : (tetraList dY).length ≤ s) (hlab : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding e)
    (_ : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    (hZ : IsTetrahedronList dZ) (hZlen : (tetraList dZ).length ≤ s) (hZlab : dZ.1 ≤ s)
    (hφ : ∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = LZ z)
    (hmem : ∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
      LZ (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4))
    (hQ : MapsTo Q (tetrahedraSpace dZ) (tetrahedraSpace dY))
    (hQsurj : SurjOn Q (tetrahedraSpace dZ) (tetrahedraSpace dY))
    (hQinj : InjOn Q (tetrahedraSpace dZ \ Q ⁻¹' placedBand V y {0}))
    (hQsupp : ∀ (z : tetrahedraSpace dZ) i, Q z i = 0 ↔ LZ z i = 0)
    (hQtwo : ∀ w ∈ placedBand V y {0}, (tetrahedraSpace dZ ∩ Q ⁻¹' {w}).ncard = 2)
    (hQband : ∀ z : tetrahedraSpace dZ, (Q z ∈ placedBand V y {0} ↔
        (φ z : Fin (dY.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
      (Q z ∈ placedBand V y {0} ↔
        ∀ v, (z : Fin (dZ.1 + 1) → ℝ) v ≠ 0 → Q (Pi.single v 1) ∈ placedBand V y {0})) :
    ∃ (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ)
      (r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (∀ {m : ℕ} (ι : (Fin (dY.1 + 1) → ℝ) → Fin m → ℝ) (ι₁ : (Fin (dZ.1 + 1) → ℝ) → Fin m → ℝ)
        (p : (Fin m → ℝ) → Fin m → ℝ), Injective ι → EqOn (p ∘ ι₁) (ι ∘ Q) (tetrahedraSpace dZ) →
        IsCutOver (iteratedExp 2048 (s + 10)) (ι '' edgeSet (tetrahedraSpace dY)) p X (ι ∘ g) X₁
          (ι₁ ∘ g₁) r) ∧
      ∃ d' P' f' π', IsPulledPiece (iteratedExp 2048 (s + 10)) dZ X₁ g₁ d' P' f' π' := by
  have hc := IsBandCollapse.of_homeomorph hφ hQ hQsurj hQinj hQsupp hQtwo hQband
  obtain ⟨hmark, ⟨pos, hswap, hside⟩, Φ, hmono, hΦ, hfill⟩ := exists_targetFilling hY hlen hman hy
  obtain ⟨Vd, x, d₁, L, q, f₁, π₁, hU⟩ :=
    hp.exists_isPulledCut hY hman hy hmark hswap hside hmono hΦ hfill
  obtain ⟨G, hG⟩ := hU.exists_straightened hY hlen hlab hman hp hy
  set w := iteratedExp 512 (s + 10)
  set w' := iteratedExp 586 (s + 10)
  have hs : s ≤ w := (Nat.le_add_right s 10).trans (self_le_iteratedExp 512 _)
  have hww : w ≤ w' := iteratedExp_le_iteratedExp (by omega) le_rfl
  have hGw : iteratedExp 72 (s + w + 10) ≤ w' := by
    have h1 : 2 * iteratedExp 512 (s + 10) ≤ iteratedExp 513 (s + 10) :=
      two_mul_iteratedExp_le 512 (by omega)
    refine (iteratedExp_mono_right 72 (show s + w + 10 ≤ iteratedExp 514 (s + 10) from ?_)).trans ?_
    · have h2 : 2 * iteratedExp 513 (s + 10) ≤ iteratedExp 514 (s + 10) :=
        two_mul_iteratedExp_le 513 (by omega)
      have h3 := self_le_iteratedExp 513 (s + 10)
      omega
    · rw [← iteratedExp_add]
  exact exists_pulled_cut_of_straightened hY hman hemb hp hy hZ hZlen hZlab hφ hmem hc hswap hside
    hmono hΦ hfill (hU.mono hww) (hG.mono hGw) (hs.trans hww)
    (iteratedExp_le_iteratedExp (by omega) le_rfl)

end LowDimensionalTopology.Tower
