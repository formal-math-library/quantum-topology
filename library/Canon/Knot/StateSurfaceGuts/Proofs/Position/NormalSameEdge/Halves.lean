/-
The half discs cut off by chords that return to their edges.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.Bands
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.HalfDisc

/-!
# Chords that return to their edges

In a prime system one chord of a spanning band with both ends on one edge makes all of them so,
since the two sides of a square are in one face each.  Each chord then cuts off a half disc with
an arc of its edge.

## Main definitions

* `SkeinStructure.Guts.SpanningBand.Halves`: the half discs.

## Main results

* `SkeinStructure.Guts.SpanningBand.exists_halves`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

namespace SpanningBand

variable {D : DiscSystem P m} {c : C(Circle × I, X)} (K : SpanningBand D c)

/-- The half discs between the chords and arcs of the edges of their ends, with these arcs. -/
structure Halves where
  /-- The half disc, with the chord on the bottom of the square. -/
  half : K.times → C(I × I, closedBall (0 : ℂ) 1)
  /-- The arc of the edge. -/
  rim : K.times → C(I, closedBall (0 : ℂ) 1)
  injective_half : ∀ w, Function.Injective (half w)
  injective_rim : ∀ w, Function.Injective (rim w)
  half_bottom : ∀ w u, half w (u, 0) = K.chord w u
  half_roof : ∀ w y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) →
    half w y = rim w ⟨roofPlace y, roofPlace_mem y⟩
  rim_mem : ∀ w p, rim w p ∈ connectedComponentIn (D.edges (K.disc w)) (K.chord w 0)
  norm_half : ∀ w y, ‖(half w y : ℂ)‖ = 1 → y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1
  subset_half : ∀ w, ∀ S : Set (closedBall (0 : ℂ) 1), IsPreconnected S →
    Disjoint S (range (K.chord w)) → (S ∩ range (half w)).Nonempty → S ⊆ range (half w)
  antisymm : ∀ w v, K.disc w = K.disc v →
    K.chord v 0 ∈ range (half w) → K.chord v 1 ∈ range (half w) →
    K.chord w 0 ∈ range (half v) → K.chord w 1 ∈ range (half v) →
    K.chord v 0 = K.chord w 0 ∨ K.chord v 0 = K.chord w 1

/-- The lines of a square between strips have one face. -/
theorem face_piece (w : K.times) (x : I) {u : I} (hu : u = 0 ∨ u = 1) :
    D.face (K.piece w (x, u)) = D.face (K.piece w (0, u)) := by
  refine (connectedComponentIn_eq ?_).symm
  refine (isPreconnected_range ((K.piece w).continuous.comp (Continuous.prodMk_left u)
    )).subset_connectedComponentIn ⟨0, rfl⟩ ?_ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨(K.mem_iff _).2 hu, K.piece_mem_cut w _⟩

/-- **With one chord all chords return to their edges.** -/
theorem chord_mem_component (hD : D.IsPrime) {w₀ : K.times}
    (h₀ : K.chord w₀ 1 ∈ connectedComponentIn (D.edges (K.disc w₀)) (K.chord w₀ 0)) (w : K.times) :
    K.chord w 1 ∈ connectedComponentIn (D.edges (K.disc w)) (K.chord w 0) := by
  refine K.forall_of_next
    (Q := fun w => K.chord w 1 ∈ connectedComponentIn (D.edges (K.disc w)) (K.chord w 0))
    h₀ (fun w hw => ?_) w
  refine hD.edge_eq _ (!K.post (K.next w)) _ (K.chord_mem_edges _ (Or.inl rfl)) _
    (K.chord_mem_edges _ (Or.inr rfl)) ?_
  rw [← K.piece_one, ← K.piece_one, K.face_piece w 1 (Or.inl rfl), K.face_piece w 1 (Or.inr rfl),
    K.piece_zero, K.piece_zero,
    DiscSystem.face_side_eq (K.post w) (K.chord_mem_edges w (Or.inl rfl)) hw]

/-- Two pairs of angles of one disc, each on one edge, each pair within the other. -/
private theorem eq_of_mutual {i : Fin m} {j j' : Fin (D.sides i)} {a b a' b' : ℝ}
    (ha : a ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i))
    (hb : b ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i))
    (ha' : a' ∈ Icc (π * (2 * (j' : ℕ)) / D.sides i) (π * (2 * (j' : ℕ) + 1) / D.sides i))
    (hb' : b' ∈ Icc (π * (2 * (j' : ℕ)) / D.sides i) (π * (2 * (j' : ℕ) + 1) / D.sides i))
    (h1 : DiscSystem.rimPoint a' ∈ DiscSystem.rimPoint '' uIcc a b)
    (h2 : DiscSystem.rimPoint b' ∈ DiscSystem.rimPoint '' uIcc a b)
    (h3 : DiscSystem.rimPoint a ∈ DiscSystem.rimPoint '' uIcc a' b')
    (h4 : DiscSystem.rimPoint b ∈ DiscSystem.rimPoint '' uIcc a' b') :
    DiscSystem.rimPoint a' = DiscSystem.rimPoint a ∨
      DiscSystem.rimPoint a' = DiscSystem.rimPoint b := by
  have hsub := uIcc_subset_Icc ha hb
  have hsub' := uIcc_subset_Icc ha' hb'
  obtain rfl : j' = j := by
    obtain ⟨d, hd, e⟩ := h1
    exact D.eq_of_mem_edgeArc ⟨a', ha', rfl⟩ ⟨d, hsub hd, e⟩
  have key : ∀ {s : Set ℝ} {x : ℝ},
      s ⊆ Icc (π * (2 * (j' : ℕ)) / D.sides i) (π * (2 * (j' : ℕ) + 1) / D.sides i) →
      x ∈ Icc (π * (2 * (j' : ℕ)) / D.sides i) (π * (2 * (j' : ℕ) + 1) / D.sides i) →
      DiscSystem.rimPoint x ∈ DiscSystem.rimPoint '' s → x ∈ s := fun hs hx h =>
    ((D.rimPoint_injOn i j').mem_image_iff hs hx).1 h
  have e : uIcc a' b' = uIcc a b :=
    Subset.antisymm (uIcc_subset_uIcc (key hsub ha' h1) (key hsub hb' h2))
      (uIcc_subset_uIcc (key hsub' ha h3) (key hsub' hb h4))
  have hmin : min a' b' = min a b ∧ max a' b' = max a b := by
    simpa [uIcc, Icc_eq_Icc_iff] using e
  obtain ⟨hn, hx⟩ := hmin
  rcases le_total a' b' with h | h
  · rw [min_eq_left h] at hn
    rcases min_choice a b with h' | h' <;> rw [h'] at hn <;> simp [hn]
  · rw [max_eq_left h] at hx
    rcases max_choice a b with h' | h' <;> rw [h'] at hx <;> simp [hx]

/-- **If one chord returns to its edge, the chords cut off half discs.** -/
theorem exists_halves (hD : D.IsPrime) {w₀ : K.times}
    (h₀ : K.chord w₀ 1 ∈ connectedComponentIn (D.edges (K.disc w₀)) (K.chord w₀ 0)) :
    Nonempty K.Halves := by
  have hsame := K.chord_mem_component hD h₀
  have hk : ∀ i, D.sides i ≠ 0 := fun i => (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne'
  choose j hj₀ hjc _ using fun w : K.times =>
    DiscSystem.exists_face_side_eq_edgeFace (K.chord_mem_edges w (Or.inl rfl)) (hk (K.disc w))
  have hj₁ : ∀ w, K.chord w 1 ∈ D.edgeArc (K.disc w) (j w) := fun w => hjc w ▸ hsame w
  choose a ha haw using hj₀
  choose b hb hbw using hj₁
  have hne : ∀ w, a w ≠ b w := fun w e => zero_ne_one (α := I)
    (K.injective_chord w (by rw [← haw w, ← hbw w, e]))
  have hlt : ∀ w, |b w - a w| < 2 * π := fun w => by
    have h1 : (1 : ℝ) ≤ D.sides (K.disc w) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (hk _))
    have h2 : π * (2 * (j w : ℕ) + 1) / D.sides (K.disc w) -
        π * (2 * (j w : ℕ)) / D.sides (K.disc w) ≤ π := by
      rw [← sub_div, div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have := abs_sub_le_of_uIcc_subset_uIcc
      ((uIcc_subset_Icc (ha w) (hb w)).trans Icc_subset_uIcc)
    rw [abs_of_nonneg (show 0 ≤ π * (2 * (j w : ℕ) + 1) / D.sides (K.disc w) -
      π * (2 * (j w : ℕ)) / D.sides (K.disc w) by
        linarith [(ha w).1, (ha w).2])] at this
    linarith [Real.pi_pos]
  choose H hHi hHb hHr hHn hHin hHout hHS using fun w => exists_halfDisc (K.injective_chord w)
    (K.norm_chord w) (haw w).symm (hbw w).symm (hne w) (hlt w)
  have harc : ∀ w (p : I), a w + (b w - a w) * p ∈
      Icc (π * (2 * (j w : ℕ)) / D.sides (K.disc w))
        (π * (2 * (j w : ℕ) + 1) / D.sides (K.disc w)) := fun w p => by
    convert (convex_Icc _ _) (ha w) (hb w) (sub_nonneg.2 p.2.2) p.2.1 (sub_add_cancel 1 _) using 1
    simp only [smul_eq_mul]
    ring
  refine ⟨{
    half := H
    rim := fun w => ⟨fun p => DiscSystem.rimPoint (a w + (b w - a w) * p),
      DiscSystem.continuous_rimPoint.comp (by fun_prop)⟩
    injective_half := hHi
    injective_rim := fun w p q h => Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 (hne w).symm)
      (add_left_cancel (D.rimPoint_injOn _ (j w) (harc w p) (harc w q) h)))
    half_bottom := hHb
    half_roof := hHr
    rim_mem := fun w p => by
      rw [hjc w]
      exact ⟨_, harc w p, rfl⟩
    norm_half := fun w y => (hHn w y).1
    subset_half := hHS
    antisymm := fun w v hd h1 h2 h3 h4 => ?_ }⟩
  have hr : ∀ w u v, (u = 0 ∨ u = 1) → K.chord v u ∈ range (H w) →
      K.chord v u ∈ DiscSystem.rimPoint '' uIcc (a w) (b w) := fun w u v hu h =>
    let ⟨d, hd, e⟩ := hHout w _ h ((K.norm_chord v u).2 hu)
    ⟨d, hd, e.symm⟩
  have h1' := hr w 0 v (Or.inl rfl) h1
  have h2' := hr w 1 v (Or.inr rfl) h2
  have h3' := hr v 0 w (Or.inl rfl) h3
  have h4' := hr v 1 w (Or.inr rfl) h4
  rw [← haw v] at h1' ⊢
  rw [← hbw v] at h2'
  rw [← haw w] at h3' ⊢
  rw [← hbw w] at h4' ⊢
  have hav := ha v
  have hbv := hb v
  revert hav hbv
  generalize j v = j'
  revert j'
  rw [← hd]
  intro j' hav hbv
  exact eq_of_mutual (ha w) (hb w) hav hbv h1' h2' h3' h4'

end SpanningBand

end SkeinStructure.Guts

end
