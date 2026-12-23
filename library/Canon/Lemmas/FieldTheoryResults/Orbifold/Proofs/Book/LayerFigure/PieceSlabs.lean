/-
Slab values in the pieces of a diagram, from its germs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunSlabs

/-!
# Slabs of pieces

Between two heights of a slab a morphism is the piece morphism when each piece of the slab, its
ribbons run in their directions, has it as slab value between the stretched heights.  A germ of
the diagram with no event, one turn or one crossing gives one.

## Main definitions

* `FieldTheoryResults.Orbifold.HasPieceMorphism`: the value between two heights in all pieces of a slab.

## Main results

* `FieldTheoryResults.Orbifold.hasPieceMorphism_still`, `hasPieceMorphism_cup`, `hasPieceMorphism_cap`,
  `hasPieceMorphism_crossing`: slabs with at most one event.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece stretchLevel stretchLevel_strictMono stretchLevel_mem_Icc)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {A B : Boundary V}

open Classical in
/-- **The value between the heights `z` and `z'` in the pieces between `a` and `b`**, with windows
and levels given in heights of the diagram. -/
def HasPieceMorphism (hθ : TensorCat.IsRibbon θ) (E : Diagram A B) (a b : ℝ) (W : Finset (ℝ × ℝ))
    (L : Set ℝ) (z z' : ℝ) (u v : List (V × Bool))
    (f : listObj signedObj u ⟶ listObj signedObj v) : Prop :=
  ∀ ⦃X Y : Boundary V⦄ (T : Diagram X Y), IsPiece T E a b → (∀ r, T.graph.annular r = false) →
    (∀ r, T.graph.dir r = true) →
    HasSlabMorphism hθ T (W.image fun w => (stretchLevel a b w.1, stretchLevel a b w.2))
      (stretchLevel a b '' L) (stretchLevel a b z) (stretchLevel a b z') u v f

variable {hθ : TensorCat.IsRibbon θ} {E : Diagram A B} {a b p q z z' : ℝ} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {ι : Type z} {G : Germ E p q ι} {es l r : List ι} {i j : ι}

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] [Category.{v} V]
  [MonoidalCategory V] [RightRigidCategory V] in
open Classical in
/-- Stretched heights avoid the stretched windows that the heights avoid. -/
theorem stretch_window_notMem (hab : a < b) (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2) :
    ∀ x ∈ Icc (stretchLevel a b z) (stretchLevel a b z'),
      ∀ w ∈ W.image (fun w => (stretchLevel a b w.1, stretchLevel a b w.2)),
        x ∉ Icc w.1 w.2 := by
  intro x hx w hw hxw
  obtain ⟨y, rfl⟩ : ∃ y, stretchLevel a b y = x := ⟨a + (b - a) * x, by
    simp [stretchLevel, (sub_pos.2 hab).ne']⟩
  obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hw
  exact hW y ((stretchLevel_mem_Icc hab).1 hx) w₀ hw₀ ((stretchLevel_mem_Icc hab).1 hxw)

/-- **A slab without events.** -/
theorem hasPieceMorphism_still (hab : a < b) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < b ∧ a < (G.branch k).top)
    (hspec : G.left ++ G.right = [] ∨ a < p ∧ q < b)
    (hP : G.IsRow p es) (hQ : G.IsRow q es)
    (hc : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q)
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc p q → (deriv (E.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (hord : es.Pairwise fun i j => (G.branch i).LeftOn (Icc p q) (G.branch j))
    {u : List (V × Bool)} (hu : u = G.leftWord ++ (es.map G.letter ++ G.rightWord)) :
    HasPieceMorphism hθ E a b W L p q u u (𝟙 _) := fun X Y T h hann _ => by
  obtain ⟨G', hG⟩ := h.exists_stretchGerm hab hann G hp hpq hq hmeet hspec
  refine hasSlabMorphism_still (hG.isRow h hab hp hq hP) (hG.isRow h hab hp hq hQ)
    (stretchLevel_strictMono hab hpq) (fun c x hx => h.plaque_notMem hab hc c hx)
    (hG.ends h hab hends) (hG.pairwise hab hord) ?_
  rw [hu, ← hG.left, ← hG.right, ← hG.map_letter]
  simp [Germ.rowList, Germ.leftWord, Germ.rightWord, Germ.letter, Function.comp_def]

/-- **A slab with a birth.** -/
theorem hasPieceMorphism_cup (hab : a < b) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < b ∧ a < (G.branch k).top)
    (hspec : G.left ++ G.right = [] ∨ a < p ∧ q < b)
    (hP : G.IsRow p (l ++ r)) (hQ : G.IsRow q (l ++ ([i, j] ++ r)))
    (hW : ∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q) {c : ℝ}
    (hJ : G.Joins p q i j c) (hturn : (deriv (E.strand (G.branch i).ribbon) c).2.2 = 0) {U : V}
    (hi : G.letter i = (U, true)) (hj : G.letter j = (U, false)) {Lc Rc : List (V × Bool)}
    (eL : G.leftWord ++ l.map G.letter = Lc) (eR : r.map G.letter ++ G.rightWord = Rc) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([] ++ Rc)) (Lc ++ ([(U, true), (U, false)] ++ Rc))
      (blockOp signedObj Lc (cupOp signedObj (t := (U, true)) (t' := (U, false))
        (η_ U (Uᘁ : V))) Rc) := fun X Y T h hann _ => by
  obtain ⟨G', hG⟩ := h.exists_stretchGerm hab hann G hp hpq hq hmeet hspec
  obtain ⟨c', hJ'⟩ := hG.joins h hab hann hp hq le_rfl le_rfl hJ hturn
  have hP' := hG.isRow h hab hp hq hP
  have hQ' := hG.isRow h hab hp hq hQ
  have key := Germ.hasSlabValue_cup (hθ := hθ)
    (W := W.image fun w => (stretchLevel a b w.1, stretchLevel a b w.2))
    (L := stretchLevel a b '' L) hP' hQ' (stretchLevel_strictMono hab hpq)
    (stretch_window_notMem hab hW) (fun c x hx => h.plaque_notMem hab hc c hx) hJ'
    ((hG.letter i).trans hi) ((hG.letter j).trans hj)
  rw [← hG.left, ← hG.map_letter] at eL
  rw [← hG.right, ← hG.map_letter] at eR
  subst eL eR
  refine ⟨_, _, rfl, rfl, hP'.word_split (es := []) rfl,
    (hQ'.word_split (w := [(U, true), (U, false)]) (by simp [hG.letter, hi, hj])).symm, ?_⟩
  rw [cupSlab_eq_blockOp] at key
  exact key

/-- **A slab with a death.** -/
theorem hasPieceMorphism_cap (hab : a < b) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < b ∧ a < (G.branch k).top)
    (hspec : G.left ++ G.right = [] ∨ a < p ∧ q < b)
    (hP : G.IsRow p (l ++ ([i, j] ++ r))) (hQ : G.IsRow q (l ++ r))
    (hW : ∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q) {c : ℝ}
    (hJ : G.Joins p q i j c) (hturn : (deriv (E.strand (G.branch i).ribbon) c).2.2 = 0) {U : V}
    (hi : G.letter i = (U, true)) (hj : G.letter j = (U, false)) {Lc Rc : List (V × Bool)}
    (eL : G.leftWord ++ l.map G.letter = Lc) (eR : r.map G.letter ++ G.rightWord = Rc) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([(U, true), (U, false)] ++ Rc)) (Lc ++ ([] ++ Rc))
      (blockOp signedObj Lc (capOp signedObj (t := (U, true)) (t' := (U, false))
        (DefectTQFT.evaluationTwisted θ U)) Rc) := fun X Y T h hann _ => by
  obtain ⟨G', hG⟩ := h.exists_stretchGerm hab hann G hp hpq hq hmeet hspec
  obtain ⟨c', hJ'⟩ := hG.joins h hab hann hp hq le_rfl le_rfl hJ hturn
  have hP' := hG.isRow h hab hp hq hP
  have hQ' := hG.isRow h hab hp hq hQ
  have key := Germ.hasSlabValue_cap (hθ := hθ)
    (W := W.image fun w => (stretchLevel a b w.1, stretchLevel a b w.2))
    (L := stretchLevel a b '' L) hP' hQ' (stretchLevel_strictMono hab hpq)
    (stretch_window_notMem hab hW) (fun c x hx => h.plaque_notMem hab hc c hx) hJ' (d := false)
    ((hG.letter i).trans hi) ((hG.letter j).trans hj)
  rw [← hG.left, ← hG.map_letter] at eL
  rw [← hG.right, ← hG.map_letter] at eR
  subst eL eR
  refine ⟨_, _, rfl, rfl,
    hP'.word_split (w := [(U, true), (U, false)]) (by simp [hG.letter, hi, hj]),
    (hQ'.word_split (es := []) rfl).symm, ?_⟩
  rw [capSlab_eq_blockOp] at key
  exact key

/-- **A slab with one crossing.** -/
theorem hasPieceMorphism_crossing (hab : a < b) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < b ∧ a < (G.branch k).top)
    (hspec : G.left ++ G.right = [] ∨ a < p ∧ q < b)
    (hP : G.IsRow p (l ++ ([i, j] ++ r))) (hQ : G.IsRow q (l ++ ([j, i] ++ r))) {f : Bool}
    (hX : G.CrossOnce p q l i j r f) {y t : V × Bool}
    (hi : G.letter i = y) (hj : G.letter j = t) {Lc Rc : List (V × Bool)}
    (eL : G.leftWord ++ l.map G.letter = Lc) (eR : r.map G.letter ++ G.rightWord = Rc) :
    HasPieceMorphism hθ E a b W L p q (Lc ++ ([y, t] ++ Rc)) (Lc ++ ([t, y] ++ Rc))
      (blockOp signedObj Lc (pairOp signedObj (crossMap f (signedObj y) (signedObj t))) Rc) :=
    fun X Y T h hann _ => by
  obtain ⟨G', hG⟩ := h.exists_stretchGerm hab hann G hp hpq hq hmeet hspec
  have hP' := hG.isRow h hab hp hq hP
  have hQ' := hG.isRow h hab hp hq hQ
  have hX' := hG.crossOnce h hab hX
  have key := Germ.hasSlabValue_crossing (hθ := hθ)
    (W := W.image fun w => (stretchLevel a b w.1, stretchLevel a b w.2))
    (L := stretchLevel a b '' L) hP' hQ' (stretchLevel_strictMono hab hpq) hX'.plaques hX'.ends
    hX'.ordered_left hX'.ordered_right f hX'.front
  rw [← hG.left, ← hG.map_letter] at eL
  rw [← hG.right, ← hG.map_letter] at eR
  rw [← hG.letter] at hi hj
  subst eL eR hi hj
  refine ⟨_, _, rfl, rfl, hP'.word_split rfl, (hQ'.word_split rfl).symm, ?_⟩
  rw [← crossSlab_eq_blockOp]
  exact key

end FieldTheoryResults.Orbifold

end
