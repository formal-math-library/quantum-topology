import Canon.Lemmas.ComplementaryLemmas.SkeinStated.RingSurfaces
import Canon.Lemmas.Skein.Stated.GluedBigons
import Canon.Skein.Stated.SurfaceIsotopy

/-!
# Surfaces isotopic to a part of themselves

The bigon is glued from its lower and its upper half. Each half is the image of the whole bigon
under a map that is isotopic to the identity, one edge being pushed into the inside. The full twist
of an annulus is not isotopic to the identity in this sense.

## Main results

* `ComplementaryLemmas.SurfaceIsotopy.isIsotopicToId_half`: the half of the bigon.
* `ComplementaryLemmas.SurfaceIsotopy.not_isIsotopicToId_twist`: the twist of the annulus.
* `ComplementaryLemmas.SurfaceIsotopy.fillsToId_half`: the other half of the bigon filled up.
* `ComplementaryLemmas.SurfaceIsotopy.not_fillsToId_twist`: a twist that no filling undoes. -/

noncomputable section

open Set unitInterval Topology
open scoped Manifold

namespace ComplementaryLemmas.SurfaceIsotopy

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (S : ArcMarkedSurface 𝓝₀ F)

theorem isIsotopicToId_id (moved : Set S.Edge) : IsIsotopicToId S moved (.id F) :=
  .refl _ ⟨IsEmbedding.id, fun _ _ t => ⟨t, rfl⟩, fun _ _ _ hx => hx⟩

end General

open GluedBigons (bigon half sgn side_fst side_snd)
open SquareEdgeChart (Square)

/-- The bigon is pushed into one of its halves. -/
def push (b : Bool) : C(I × Square, Square) where
  toFun p := (p.2.1, ⟨(1 - p.1 / 2) * (p.2.2 : ℝ) - p.1 / 2 * sgn b, by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := p.2.2.2.1
    have h3 := p.2.2.2.2
    rcases GluedBigons.sgn_eq b with h | h <;> rw [h] <;> constructor <;> nlinarith⟩)
  continuous_toFun := by fun_prop

theorem push_injective (b : Bool) (s : I) :
    Function.Injective fun w => push b (s, w) := fun v w h => by
  have h1 : (push b (s, v)).1 = (push b (s, w)).1 := congrArg Prod.fst h
  have h2 : (1 - s / 2) * (v.2 : ℝ) - s / 2 * sgn b = (1 - s / 2) * (w.2 : ℝ) - s / 2 * sgn b :=
    congrArg (fun p : Square => (p.2 : ℝ)) h
  have h3 : (1 - (s : ℝ) / 2) ≠ 0 := by linarith [s.2.2]
  exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ h3 (by linarith)))

/-- A point of the square lies on the side `b` if its height is that of the side. -/
theorem mem_side_iff (b : Bool) (w : Square) : w ∈ range (bigon.edge b) ↔ (w.2 : ℝ) = -sgn b := by
  constructor
  · rintro ⟨t, rfl⟩
    exact side_snd b t
  · intro h
    have h1 := w.1.2.1
    have h2 := w.1.2.2
    rcases GluedBigons.sgn_eq b with hb | hb
    · refine ⟨⟨(w.1 + 1) / 2, by linarith, by linarith⟩,
        Prod.ext (Subtype.ext ?_) (Subtype.ext h.symm)⟩
      change sgn b * (2 * (((w.1 : ℝ) + 1) / 2) - 1) = w.1
      rw [hb]
      ring
    · refine ⟨⟨(1 - w.1) / 2, by linarith, by linarith⟩,
        Prod.ext (Subtype.ext ?_) (Subtype.ext h.symm)⟩
      change sgn b * (2 * ((1 - (w.1 : ℝ)) / 2) - 1) = w.1
      rw [hb]
      ring

/-- **Each half of the bigon is isotopic to the whole bigon**: the edge that becomes the seam is
pushed into the inside, and the other edge stays where it is. -/
theorem isIsotopicToId_half (b : Bool) : IsIsotopicToId bigon {!b} (half b) := by
  have hsnd : ∀ (s : I) (w : Square), ((push b (s, w)).2 : ℝ) =
    (1 - s / 2) * (w.2 : ℝ) - s / 2 * sgn b :=
    fun _ _ => rfl
  have hb' : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
  refine ⟨⟨⟨push b, fun w => Prod.ext rfl (Subtype.ext ?_), fun w => Prod.ext rfl (Subtype.ext ?_)⟩,
    fun s => ⟨?_, fun (c : Bool) hc t => ?_, ?_⟩⟩⟩
  · refine (hsnd 0 w).trans ?_
    simp
  · refine (hsnd 1 w).trans ?_
    change _ = ((w.2 : ℝ) - sgn b) / 2
    simp only [Icc.coe_one]
    ring
  · exact (Continuous.isClosedEmbedding (by fun_prop) (push_injective b s)).isEmbedding
  · obtain rfl : c = b := by
      have hc : c ≠ !b := hc
      cases b <;> cases c <;> first | rfl | exact absurd rfl hc
    rw [mem_side_iff]
    change (1 - (s : ℝ) / 2) * ((GluedBigons.side c t).2 : ℝ) - s / 2 * sgn c = -sgn c
    rw [side_snd]
    ring
  · rintro _ rfl x ⟨hx, hxe⟩
    have hs := s.2.2
    have hs' := s.2.1
    rw [mem_side_iff, hb', neg_neg] at hxe
    refine ⟨?_, fun h => hxe ?_⟩
    · change push b (s, x) ∈ _
      rw [SquareEdgeChart.mem_boundary] at hx ⊢
      refine hx.imp (fun h => ?_) id
      rw [hsnd]
      rcases GluedBigons.sgn_eq b with h' | h' <;> rw [h'] at hxe ⊢ <;> rcases h with h | h
      · exact Or.inl (by rw [h]; ring)
      · exact absurd h hxe
      · exact absurd h hxe
      · exact Or.inr (by rw [h]; ring)
    · rw [mem_side_iff, hb', neg_neg] at h
      change (1 - (s : ℝ) / 2) * (x.2 : ℝ) - s / 2 * sgn b = sgn b at h
      have h1 := x.2.2.1
      have h2 := x.2.2.2
      rcases GluedBigons.sgn_eq b with h' | h' <;> rw [h'] at h ⊢ <;> nlinarith

/-- When the other half of the bigon is filled up, the inclusion of the half and the identity of the
bigon both become isotopic to the identity. -/
theorem fillsToId_half (b : Bool) : FillsToId bigon (!b) (half b) (.id Square) :=
  ⟨.id _, IsEmbedding.id, isIsotopicToId_half b, isIsotopicToId_id _ _⟩

open AnnulusTwist AnnulusPunctures

/-- The full twist of the annulus is not isotopic to the identity, if an arc of the one boundary
circle stays in itself and the other circle is not turned round. -/
theorem not_isIsotopicToId_twist : ¬IsIsotopicToId ringTwo {true} twist := by
  rintro ⟨K⟩
  refine ringTwo_not_homotopic ⟨K.toContinuousMap, K.map_zero_left, K.map_one_left, fun t => ?_⟩
  obtain ⟨-, h1, h2⟩ := K.prop t
  exact ⟨h1 false Bool.false_ne_true, h2 true rfl⟩

/-- No way of filling up makes both the identity and the twist of the annulus isotopic to the
identity. -/
theorem not_fillsToId_twist : ¬FillsToId ringThree (2 : Fin 3) (.id Ann) twist := by
  rintro ⟨f, -, ⟨K⟩, ⟨K'⟩⟩
  refine ringThree_not_homotopic f ⟨K.toContinuousMap, K'.toContinuousMap, K.map_zero_left,
    K.map_one_left, K'.map_zero_left, K'.map_one_left, fun t a ha s => ⟨?_, ?_⟩⟩
  · refine (K.prop t).2.1 a ?_ s
    rintro rfl
    simp at ha
  · exact (K'.prop t).2.1 a (Set.notMem_empty a) s

end ComplementaryLemmas.SurfaceIsotopy
