import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Heights
import Canon.Lemmas.BordismPresentation.StringNet.Normal.TurnedSides

/-!
# Normal forms for another orientation of the edges

The band along an edge read from its other side has the turned value, so the normal form of a
graph for one orientation of the edges is the one for another, read for that orientation.

## Main results

* `BordismPresentation.StringNets.IsBandValue.halfTurn`: the band read from the other side.
* `BordismPresentation.StringNets.IsNormalAt.reorient`: the normal form for another orientation.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

/-- A half turn carries the points on the bottom of the square to the top and back, and the later
of two points on one side stays the later one. -/
theorem RimBefore.halfTurn {z w : ℂ} (h : RimBefore z w) (hz : z.im = 0 ∨ z.im = 1)
    (hw : w.im = 0 ∨ w.im = 1) :
    (z.im = w.im → RimBefore (⟨1, 1⟩ - z) (⟨1, 1⟩ - w)) ∧
      (z.im ≠ w.im → RimBefore (⟨1, 1⟩ - w) (⟨1, 1⟩ - z)) := by
  obtain ⟨s, t, hs, hst, ht, rfl, rfl⟩ := h
  have h0 : ∀ {t : ℝ}, 0 ≤ t → t < 1 → (rim t).im = 0 → t ≤ 1 / 4 := fun {t} _ h1 h => by
    by_contra hc
    simp only [rim] at h
    split_ifs at h <;> simp at h <;> linarith
  have h1 : ∀ {t : ℝ}, (rim t).im = 1 → 1 / 2 ≤ t ∧ t ≤ 3 / 4 := fun {t} h => by
    simp only [rim] at h
    split_ifs at h <;> simp at h <;> constructor <;> linarith
  have up : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 4 → rim (t + 1 / 2) = ⟨1, 1⟩ - rim t := fun {t} a b => by
    have := rim_add_half ⟨a, by linarith⟩
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    apply Complex.ext <;> simp [squareCentre] <;> ring
  have down : ∀ {t : ℝ}, 1 / 2 ≤ t → t ≤ 3 / 4 → rim (t - 1 / 2) = ⟨1, 1⟩ - rim t :=
    fun {t} a b => by
      have := up (t := t - 1 / 2) (by linarith) (by linarith)
      rw [sub_add_cancel] at this
      rw [this, sub_sub_cancel]
  have hs1 := hst.trans ht
  have ht0 := hs.trans hst.le
  constructor
  · intro e
    rcases hz with hz | hz
    · have a := h0 hs hs1 hz
      have b := h0 ht0 ht (e ▸ hz)
      exact ⟨s + 1 / 2, t + 1 / 2, by linarith, by linarith, by linarith, up hs a, up ht0 b⟩
    · obtain ⟨a, a'⟩ := h1 hz
      obtain ⟨b, b'⟩ := h1 (e ▸ hz)
      exact ⟨s - 1 / 2, t - 1 / 2, by linarith, by linarith, by linarith, down a a', down b b'⟩
  · intro e
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact absurd (hz.trans hw.symm) e
    · have a := h0 hs hs1 hz
      obtain ⟨b, b'⟩ := h1 hw
      exact ⟨t - 1 / 2, s + 1 / 2, by linarith, by linarith, by linarith, down b b', up hs a⟩
    · obtain ⟨a, a'⟩ := h1 hz
      have b := h0 ht0 ht hw
      linarith
    · exact absurd (hz.trans hw.symm) e

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- **The band read after a half turn** has the turned value, its two lines exchanged. -/
theorem IsBandValue.halfTurn {G : GraphData C S} {h : ℂ → S} {B T : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)} (H : IsBandValue G h B T c) :
    IsBandValue G (fun z => h (⟨1, 1⟩ - z)) T B
      (linePairing.turn (oppositeLine B) (oppositeLine T) rfl rfl c) := by
  obtain ⟨Lb, Lt, hL, h0, h1, hb, ht, hv⟩ := H
  obtain ⟨E, hdet, happ, himg⟩ := exists_halfTurn
  have hE : ∀ z : ℂ, E z = ⟨1, 1⟩ - z := fun z => (happ z).trans (by apply Complex.ext <;> simp)
  have hsymm : ∀ z : ℂ, E.symm z = ⟨1, 1⟩ - z := fun z =>
    E.injective (by rw [E.apply_symm_apply, hE]; simp)
  have hsq : E '' unitSquare = unitSquare := by
    have := himg 0 1 0 1
    norm_num at this
    exact this
  have key := (hasValue_comp_affine_iff (g := h) E hdet).2 (hsq.symm ▸ hv)
  have eb : (Lb.map (moveLeg E.symm)).map Leg.colour = oppositeLine B :=
    (map_colour_moveLeg _ _).trans hb
  have et : (Lt.map (moveLeg E.symm)).map Leg.colour = oppositeLine T :=
    (map_colour_moveLeg _ _).trans ht
  have hv' := hasValue_turn eb et (hasValue_congr key List.map_append c (by simp [eb, et])
    ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _)))
  rw [show h ∘ E = fun z => h (⟨1, 1⟩ - z) from funext fun z => congrArg h (hE z)] at hv'
  refine ⟨_, _, ?_, fun x hx => ?_, fun x hx => ?_, et, eb, hv'⟩
  · obtain ⟨pb, pt, pbt⟩ := List.pairwise_append.1 hL
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (pt.imp_of_mem fun {x y} hx hy h => ?_),
      List.pairwise_map.2 (pb.imp_of_mem fun {x y} hx hy h => ?_), fun x hx y hy => ?_⟩
    · rw [moveLeg, moveLeg, hsymm, hsymm]
      exact (h.halfTurn (.inr (h1 x hx)) (.inr (h1 y hy))).1 ((h1 x hx).trans (h1 y hy).symm)
    · rw [moveLeg, moveLeg, hsymm, hsymm]
      exact (h.halfTurn (.inl (h0 x hx)) (.inl (h0 y hy))).1 ((h0 x hx).trans (h0 y hy).symm)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      rw [moveLeg, moveLeg, hsymm, hsymm]
      exact ((pbt b hb a ha).halfTurn (.inl (h0 b hb)) (.inr (h1 a ha))).2
        (by rw [h0 b hb, h1 a ha]; norm_num)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp [hsymm, h1 a ha]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp [hsymm, h0 a ha]

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The band of the reversed dart. -/
theorem IsBandValue.flip {G : GraphData C S} {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {d : D}
    {B T : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)}
    (H : IsBandValue G (bandDisc Δ η d) B T c) :
    IsBandValue G (bandDisc Δ η (M.flip d)) T B
      (linePairing.turn (oppositeLine B) (oppositeLine T) rfl rfl c) := by
  obtain ⟨Lb, Lt, hL, h0, h1, hb, ht, hv⟩ := H.halfTurn
  exact ⟨Lb, Lt, hL, h0, h1, hb, ht, hasValue_congr_map hv isPiece_unitSquare
    fun w hw => (bandDisc_flip Δ hη d hw).symm⟩

variable {k} {o : _root_.StringNet.Orientation M}

/-- **The normal form of a graph for another orientation of the edges** is the same one, read for
that orientation. -/
theorem IsNormalAt.reorient {G : GraphData C S} {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    {z : _root_.StringNet.space k C M o base.1} (H : IsNormalAt k Δ o G η z)
    (o' : _root_.StringNet.Orientation M) :
    IsNormalAt k Δ o' G η (_root_.StringNet.reorient k M o o' base.1 z) := by
  obtain ⟨T, B, c, φ, hb, hf, rfl⟩ := H
  refine ⟨_, _, _, _, fun d hd => ?_, fun f => ?_, reorient_sidesClass o o' k base.1 c φ⟩
  · have key : ∀ a : Bool,
        (a = true → IsBandValue G (bandDisc Δ η d) (B (M.edge d)) (T (M.edge d)) (c (M.edge d))) →
        (a = false → IsBandValue G (bandDisc Δ η d) (T (M.edge d)) (B (M.edge d))
          (linePairing.turn (oppositeLine (B (M.edge d))) (oppositeLine (T (M.edge d))) rfl rfl
            (c (M.edge d)))) →
        IsBandValue G (bandDisc Δ η d) (cond a (B (M.edge d)) (T (M.edge d)))
          (cond a (T (M.edge d)) (B (M.edge d))) (turnedValue a (c (M.edge d)))
      | true, h, _ => h rfl
      | false, _, h => h rfl
    have ha := _root_.StringNet.beq_eq_agree M o o' d
    rw [hd] at ha
    refine key _ (fun e => hb d (by simpa [e] using ha)) fun e => ?_
    have hd' : o.1 (M.flip d) = true := by
      rw [o.2]
      simpa [e] using ha
    have := (hb (M.flip d) hd').flip hη
    rw [M.flip_flip] at this
    have he : M.edge (M.flip d) = M.edge d := M.edge_flip_eq d
    rw [he] at this
    exact this
  · obtain ⟨L, hL, e, hv⟩ := hf f
    exact ⟨L, hL, e.trans (by rw [sideWord_turned o o' T B]), by simpa [castLine] using hv⟩

end BordismPresentation.StringNets
