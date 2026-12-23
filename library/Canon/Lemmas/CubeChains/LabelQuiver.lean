/-
The swap quiver of labellings of circles over a cube of resolutions.
-/
import Canon.Lemmas.CubeChains.LabelCube
import Canon.Lemmas.CubeChains.Cube
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The swap quiver of labellings over a cube of resolutions

A cube of resolutions is given abstractly, as in `Canon/Lemmas/Khovanov/CubeCommutes.lean`, by
the circle `circleOf s x` of every smoothing `s : Fin n → Bool` through every point `x` of a
set `X`, and by two points `pt c`, `qt c` on the two strands at every crossing `c`.  The
labellings of the circles of the smoothings by `1` (`false`) and `x` (`true`) are the objects of
a quiver: there is an arrow from a labelling of `s` with `s c = 1` to a labelling of the
smoothing with `c` changed to `0` when the first occurs in the image of the second under the
edge map (`CubeChains.Edge`).  The matching of paths around the faces (`CubeChains.SwapRel`)
makes it a swap quiver, and the hexagon relation of `Canon/Lemmas/CubeChains/LabelCube.lean`
makes it coherent (`CubeChains.labelQuiver_isCoherent`).

The hypotheses are collected in `CubeChains.IsLadybugCube`.
-/

namespace CubeChains

open KhovanovB.CubeCommutes Function

section Transfer

variable {X A B A' B' A00 A10 A01 A11 B00 B10 B01 B11 : Type*}

/-- Composing the circle maps with injective maps does not change the edge relation. -/
theorem edge_comp_iff {f : X → A} {g : X → B} {i : A → A'} {j : B → B'} (hi : Injective i)
    (hj : Injective j) {p q : X} {L L' : X → Bool} :
    Edge (i ∘ f) (j ∘ g) p q L L' ↔ Edge f g p q L L' := by
  simp only [Edge, Resp, comp_apply, hi.eq_iff, hj.eq_iff, hi.ne_iff]

/-- Composing the circle maps with injective maps does not change merges and splits. -/
theorem mergeOrSplit_comp_iff {f : X → A} {g : X → B} {i : A → A'} {j : B → B'}
    (hi : Injective i) (hj : Injective j) {p q : X} :
    MergeOrSplit (i ∘ f) (j ∘ g) p q ↔ MergeOrSplit f g p q := by
  simp only [MergeOrSplit, Refines, comp_apply, hi.eq_iff, hj.eq_iff, hi.ne_iff, hj.ne_iff]

/-- Composing the circle maps with injective maps does not change ladybug configurations. -/
theorem ladybug_comp_iff {f : X → A} {g : X → B} {i : A → A'} {j : B → B'} (hi : Injective i)
    (hj : Injective j) {p q : X} : Ladybug (i ∘ f) (j ∘ g) p q ↔ Ladybug f g p q := by
  simp only [Ladybug, comp_apply, hi.eq_iff, hj.ne_iff]

/-- Composing the circle maps with injective maps does not change the matching of paths. -/
theorem swapRel_comp_iff {f00 : X → A00} {f10 : X → A10} {f01 : X → A01} {f11 : X → A11}
    {i00 : A00 → B00} {i10 : A10 → B10} {i01 : A01 → B01} {i11 : A11 → B11}
    (h00 : Injective i00) (h10 : Injective i10) (h01 : Injective i01) (h11 : Injective i11)
    {p1 q1 p2 q2 : X} {L₀ M M' L₂ : X → Bool} :
    SwapRel (i00 ∘ f00) (i10 ∘ f10) (i01 ∘ f01) (i11 ∘ f11) p1 q1 p2 q2 L₀ M M' L₂ ↔
      SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂ := by
  unfold SwapRel
  rw [edge_comp_iff h00 h10, edge_comp_iff h10 h11, edge_comp_iff h00 h01,
    edge_comp_iff h01 h11, ladybug_comp_iff h00 h01, ladybug_comp_iff h00 h10]

/-- Composing the circle maps with injective maps does not change the totality of the matching
of paths. -/
theorem faceTotal_comp_iff {f00 : X → A00} {f10 : X → A10} {f01 : X → A01} {f11 : X → A11}
    {i00 : A00 → B00} {i10 : A10 → B10} {i01 : A01 → B01} {i11 : A11 → B11}
    (h00 : Injective i00) (h10 : Injective i10) (h01 : Injective i01) (h11 : Injective i11)
    {p1 q1 p2 q2 : X} :
    FaceTotal (i00 ∘ f00) (i10 ∘ f10) (i01 ∘ f01) (i11 ∘ f11) p1 q1 p2 q2 ↔
      FaceTotal f00 f10 f01 f11 p1 q1 p2 q2 := by
  unfold FaceTotal
  simp only [edge_comp_iff h00 h10, edge_comp_iff h10 h11, swapRel_comp_iff h00 h10 h01 h11]

end Transfer

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type}

/-- The circle of a smoothing through a point, remembered together with the smoothing, so
that the circles of all smoothings lie in one type. -/
def cmap (circleOf : ∀ s, X → Circ s) (s : Fin n → Bool) (x : X) : (s : Fin n → Bool) × Circ s :=
  ⟨s, circleOf s x⟩

/-- The hypotheses on an abstract cube of resolutions under which the labellings of its
circles form a coherent swap quiver: every circle has a point, every edge merges two circles
or cuts one in two, the matching of paths is defined around every face, and the crossings can
be coloured by two colours so that the two crossings of a ladybug face get different
colours. -/
structure IsLadybugCube (circleOf : ∀ s, X → Circ s) (pt qt : Fin n → X) : Prop where
  /-- Every circle has a point. -/
  surj : ∀ s, Surjective (circleOf s)
  /-- Every edge merges two circles or cuts one in two. -/
  ms : ∀ s c, s c = false →
    MergeOrSplit (cmap circleOf s) (cmap circleOf (update s c true)) (pt c) (qt c)
  /-- The matching of paths is defined around every face. -/
  total : ∀ s a b, a ≠ b → s a = false → s b = false →
    FaceTotal (cmap circleOf s) (cmap circleOf (update s a true))
      (cmap circleOf (update s b true)) (cmap circleOf (update (update s a true) b true))
      (pt a) (qt a) (pt b) (qt b)
  /-- The two crossings of a ladybug face can be told apart by a colouring. -/
  colour : ∃ W : Fin n → Bool, ∀ s a b, a ≠ b → s a = false → s b = false →
    Ladybug (cmap circleOf s) (cmap circleOf (update s b true)) (pt a) (qt a) → W a ≠ W b

section Cube

/-- Change a coordinate of a vertex to `1` or leave the vertex as it is. -/
def up (b : Bool) (c : Fin n) (v : Fin n → Bool) : Fin n → Bool :=
  bif b then update v c true else v

/-- Raising one coordinate does not change the others. -/
theorem up_apply_of_ne {b : Bool} {c c' : Fin n} {v : Fin n → Bool} (h : c' ≠ c) :
    up b c v c' = v c' := by
  cases b
  · rfl
  · exact update_of_ne h _ _

/-- Raising one coordinate commutes with setting another one to `1`. -/
theorem up_update_comm {b : Bool} {c c' : Fin n} (h : c ≠ c') (v : Fin n → Bool) :
    update (up b c v) c' true = up b c (update v c' true) := by
  cases b
  · rfl
  · exact update_comm h true true v

variable (circleOf : ∀ s, X → Circ s) (pt qt : Fin n → X)

/-- The three-dimensional cube of resolutions above a vertex `v` in the directions of three
crossings. -/
def cube3 (v : Fin n → Bool) (d₁ d₂ d₃ : Fin n) : Cube3.{_, 0} X where
  A _ _ _ := (s : Fin n → Bool) × Circ s
  f i j k := cmap circleOf (up k d₃ (up j d₂ (up i d₁ v)))
  p₁ := pt d₁
  q₁ := qt d₁
  p₂ := pt d₂
  q₂ := qt d₂
  p₃ := pt d₃
  q₃ := qt d₃

variable {circleOf pt qt}

/-- In the cube above a vertex every edge merges or splits. -/
theorem cube3_isMS (h : IsLadybugCube circleOf pt qt) {v : Fin n → Bool} {d₁ d₂ d₃ : Fin n}
    (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (v₁ : v d₁ = false) (v₂ : v d₂ = false)
    (v₃ : v d₃ = false) : (cube3 circleOf pt qt v d₁ d₂ d₃).IsMS := by
  refine ⟨fun j k => ?_, fun i k => ?_, fun i j => ?_⟩
  · have key := h.ms (up k d₃ (up j d₂ v)) d₁
      (by rw [up_apply_of_ne h₁₃, up_apply_of_ne h₁₂]; exact v₁)
    rw [up_update_comm h₁₃.symm, up_update_comm h₁₂.symm] at key
    exact key
  · have key := h.ms (up k d₃ (up i d₁ v)) d₂
      (by rw [up_apply_of_ne h₂₃, up_apply_of_ne h₁₂.symm]; exact v₂)
    rw [up_update_comm h₂₃.symm] at key
    exact key
  · exact h.ms (up j d₂ (up i d₁ v)) d₃
      (by rw [up_apply_of_ne h₂₃.symm, up_apply_of_ne h₁₃.symm]; exact v₃)

/-- In the cube above a vertex the matching of paths is defined around every face. -/
theorem cube3_isTotal (h : IsLadybugCube circleOf pt qt) {v : Fin n → Bool} {d₁ d₂ d₃ : Fin n}
    (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (v₁ : v d₁ = false) (v₂ : v d₂ = false)
    (v₃ : v d₃ = false) : (cube3 circleOf pt qt v d₁ d₂ d₃).IsTotal := by
  have b₁ : ∀ k, up k d₃ v d₁ = false := fun k => by rw [up_apply_of_ne h₁₃]; exact v₁
  have b₂ : ∀ k, up k d₃ v d₂ = false := fun k => by rw [up_apply_of_ne h₂₃]; exact v₂
  have c₁ : ∀ j, up j d₂ v d₁ = false := fun j => by rw [up_apply_of_ne h₁₂]; exact v₁
  have c₃ : ∀ j, up j d₂ v d₃ = false := fun j => by rw [up_apply_of_ne h₂₃.symm]; exact v₃
  have a₂ : ∀ i, up i d₁ v d₂ = false := fun i => by rw [up_apply_of_ne h₁₂.symm]; exact v₂
  have a₃ : ∀ i, up i d₁ v d₃ = false := fun i => by rw [up_apply_of_ne h₁₃.symm]; exact v₃
  refine ⟨fun k => ?_, fun k => ?_, fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · have key := h.total (up k d₃ v) d₁ d₂ h₁₂ (b₁ k) (b₂ k)
    simp only [up_update_comm h₁₃.symm, up_update_comm h₂₃.symm] at key
    exact key
  · have key := h.total (up k d₃ v) d₂ d₁ h₁₂.symm (b₂ k) (b₁ k)
    rw [update_comm h₁₂.symm true true (up k d₃ v)] at key
    simp only [up_update_comm h₁₃.symm, up_update_comm h₂₃.symm] at key
    exact key
  · have key := h.total (up j d₂ v) d₁ d₃ h₁₃ (c₁ j) (c₃ j)
    simp only [up_update_comm h₁₂.symm] at key
    exact key
  · have key := h.total (up j d₂ v) d₃ d₁ h₁₃.symm (c₃ j) (c₁ j)
    rw [update_comm h₁₃.symm true true (up j d₂ v)] at key
    simp only [up_update_comm h₁₂.symm] at key
    exact key
  · exact h.total (up i d₁ v) d₂ d₃ h₂₃ (a₂ i) (a₃ i)
  · have key := h.total (up i d₁ v) d₃ d₂ h₂₃.symm (a₃ i) (a₂ i)
    rw [update_comm h₂₃.symm true true (up i d₁ v)] at key
    exact key

/-- In the cube above a vertex the three pairs of crossings do not all span ladybug faces. -/
theorem cube3_noTriple (h : IsLadybugCube circleOf pt qt) {v : Fin n → Bool} {d₁ d₂ d₃ : Fin n}
    (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (v₁ : v d₁ = false) (v₂ : v d₂ = false)
    (v₃ : v d₃ = false) :
    ¬ ((∃ k, (cube3 circleOf pt qt v d₁ d₂ d₃).LB12 k) ∧
      (∃ j, (cube3 circleOf pt qt v d₁ d₂ d₃).LB13 j) ∧
      ∃ i, (cube3 circleOf pt qt v d₁ d₂ d₃).LB23 i) := by
  obtain ⟨W, hW⟩ := h.colour
  rintro ⟨⟨k, hk⟩, ⟨j, hj⟩, ⟨i, hi⟩⟩
  have e₁ : W d₂ ≠ W d₁ := by
    apply hW (up k d₃ v) d₂ d₁ h₁₂.symm (by rw [up_apply_of_ne h₂₃]; exact v₂)
      (by rw [up_apply_of_ne h₁₃]; exact v₁)
    rw [up_update_comm h₁₃.symm]
    exact hk
  have e₂ : W d₃ ≠ W d₁ := by
    apply hW (up j d₂ v) d₃ d₁ h₁₃.symm (by rw [up_apply_of_ne h₂₃.symm]; exact v₃)
      (by rw [up_apply_of_ne h₁₂]; exact v₁)
    rw [up_update_comm h₁₂.symm]
    exact hj
  have e₃ : W d₃ ≠ W d₂ :=
    hW (up i d₁ v) d₃ d₂ h₂₃.symm (by rw [up_apply_of_ne h₁₃.symm]; exact v₃)
      (by rw [up_apply_of_ne h₁₂.symm]; exact v₂) hi
  revert e₁ e₂ e₃
  cases W d₁ <;> cases W d₂ <;> cases W d₃ <;> simp

/-- The hexagon relation in the cube above a vertex. -/
theorem cube3_hex (h : IsLadybugCube circleOf pt qt) {v : Fin n → Bool} {d₁ d₂ d₃ : Fin n}
    (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (v₁ : v d₁ = false) (v₂ : v d₂ = false)
    (v₃ : v d₃ = false) : (cube3 circleOf pt qt v d₁ d₂ d₃).Hex :=
  Cube3.hex (cube3_isMS h h₁₂ h₁₃ h₂₃ v₁ v₂ v₃) (cube3_isTotal h h₁₂ h₁₃ h₂₃ v₁ v₂ v₃)
    (cube3_noTriple h h₁₂ h₁₃ h₂₃ v₁ v₂ v₃)

end Cube

section Quiver

variable (circleOf : ∀ s, X → Circ s) (pt qt : Fin n → X) (P : ∀ s, (Circ s → Bool) → Prop)

/-- The labellings of the circles of the smoothings that satisfy a given condition, as pairs
of a smoothing and a labelling. -/
abbrev LabelOb (P : ∀ s, (Circ s → Bool) → Prop) : Type :=
  CubeOb fun s => {l : Circ s → Bool // P s l}

variable {P}

/-- The labelling of the points induced by a labelling of the circles. -/
def lab (o : LabelOb P) : X → Bool :=
  fun x => o.2.1 (circleOf o.1 x)

variable {circleOf}

/-- A labelling of the circles of a smoothing is determined by the induced labelling of the
points. -/
theorem ob_ext (hsurj : ∀ s, Surjective (circleOf s)) {o o' : LabelOb P} (hv : o.1 = o'.1)
    (hl : lab circleOf o = lab circleOf o') : o = o' := by
  obtain ⟨v, l, hl₁⟩ := o
  obtain ⟨v', l', hl₂⟩ := o'
  have hv' : v = v' := hv
  subst hv'
  have e : l = l' := by
    funext z
    obtain ⟨x, rfl⟩ := hsurj v z
    exact congrFun hl x
  subst e
  rfl

/-- A labelling of the points that is constant on the circles of a smoothing comes from a
labelling of the circles. -/
theorem exists_label (hsurj : ∀ s, Surjective (circleOf s)) (s : Fin n → Bool) (M : X → Bool)
    (hM : Resp (cmap circleOf s) M) : ∃ l : Circ s → Bool, (fun x => l (circleOf s x)) = M := by
  refine ⟨fun z => M (Classical.choose (hsurj s z)), ?_⟩
  funext x
  apply hM
  show (⟨s, circleOf s _⟩ : (s : Fin n → Bool) × Circ s) = ⟨s, circleOf s x⟩
  rw [Classical.choose_spec (hsurj s (circleOf s x))]

variable (circleOf P)

/-- The labelling `o` of a smoothing occurs in the image of the labelling `o'` of the
smoothing with the crossing `c` changed from `1` to `0` under the edge map. -/
def Arrow (c : Fin n) (o o' : LabelOb P) : Prop :=
  o'.1 c = false ∧ o.1 = update o'.1 c true ∧
    Edge (cmap circleOf o'.1) (cmap circleOf o.1) (pt c) (qt c) (lab circleOf o')
      (lab circleOf o)

variable {circleOf pt qt P}

/-- The edge under an arrow merges or splits. -/
theorem Arrow.ms (h : IsLadybugCube circleOf pt qt) {c : Fin n} {o o' : LabelOb P}
    (a : Arrow circleOf pt qt P c o o') :
    MergeOrSplit (cmap circleOf o'.1) (cmap circleOf o.1) (pt c) (qt c) := by
  have key := h.ms o'.1 c a.1
  rw [← a.2.1] at key
  exact key

/-- Two composable arrows change different crossings. -/
theorem Arrow.ne {ca cb : Fin n} {p q r : LabelOb P} (a : Arrow circleOf pt qt P ca p q)
    (b : Arrow circleOf pt qt P cb q r) : ca ≠ cb := by
  rintro rfl
  have h1 := a.1
  rw [b.2.1, update_self] at h1
  exact Bool.noConfusion h1

/-- The crossing of the first of two composable arrows is still unchanged at the end. -/
theorem Arrow.base {ca cb : Fin n} {p q r : LabelOb P} (a : Arrow circleOf pt qt P ca p q)
    (b : Arrow circleOf pt qt P cb q r) : r.1 ca = false := by
  have h1 := a.1
  rw [b.2.1, update_of_ne (a.ne b)] at h1
  exact h1

/-- The condition on labellings is inherited along the edges of the cube. -/
def Closed (circleOf : ∀ s, X → Circ s) (pt qt : Fin n → X)
    (P : ∀ s, (Circ s → Bool) → Prop) : Prop :=
  ∀ (s : Fin n → Bool) (c : Fin n) (l : Circ s → Bool) (l' : Circ (update s c true) → Bool),
    s c = false → P s l →
    Edge (circleOf s) (circleOf (update s c true)) (pt c) (qt c)
      (fun x => l (circleOf s x)) (fun x => l' (circleOf (update s c true) x)) →
    P (update s c true) l'

/-- Two composable arrows can be swapped: there is a labelling of the other middle vertex of
the face that is matched with the given one. -/
theorem exists_swapOb (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {ca cb : Fin n} {p q r : LabelOb P} (a : Arrow circleOf pt qt P ca p q)
    (b : Arrow circleOf pt qt P cb q r) :
    ∃ o : LabelOb P, o.1 = update r.1 ca true ∧
      SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf o.1) (cmap circleOf p.1)
        (pt cb) (qt cb) (pt ca) (qt ca) (lab circleOf r) (lab circleOf q) (lab circleOf o)
        (lab circleOf p) := by
  have T := h.total r.1 cb ca (a.ne b).symm b.1 (a.base b)
  rw [← b.2.1, ← a.2.1] at T
  obtain ⟨M', hM'⟩ := T (lab circleOf r) (lab circleOf q) (lab circleOf p) b.2.2 a.2.2
  obtain ⟨l', hl'⟩ := exists_label h.surj (update r.1 ca true) M' hM'.2.2.1.resp_right
  have hPl' : P (update r.1 ca true) l' := by
    refine hP r.1 ca r.2.1 l' (a.base b) r.2.2 ?_
    rw [hl']
    exact (edge_comp_iff sigma_mk_injective sigma_mk_injective).1 hM'.2.2.1
  refine ⟨⟨update r.1 ca true, l', hPl'⟩, rfl, ?_⟩
  have e : lab circleOf (⟨update r.1 ca true, l', hPl'⟩ : LabelOb P) = M' := hl'
  rw [e]
  exact hM'

/-- The first arrow of a swapped pair. -/
theorem swap_arrow_fst {ca cb : Fin n} {p q r o : LabelOb P}
    (a : Arrow circleOf pt qt P ca p q) (b : Arrow circleOf pt qt P cb q r)
    (ho : o.1 = update r.1 ca true)
    (hs : SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf o.1)
      (cmap circleOf p.1) (pt cb) (qt cb) (pt ca) (qt ca) (lab circleOf r) (lab circleOf q)
      (lab circleOf o) (lab circleOf p)) : Arrow circleOf pt qt P cb p o := by
  refine ⟨?_, ?_, hs.2.2.2.1⟩
  · rw [ho, update_of_ne (a.ne b).symm]
    exact b.1
  · rw [ho, a.2.1, b.2.1]
    exact update_comm (a.ne b).symm true true r.1

/-- The second arrow of a swapped pair. -/
theorem swap_arrow_snd {ca cb : Fin n} {p q r o : LabelOb P}
    (a : Arrow circleOf pt qt P ca p q) (b : Arrow circleOf pt qt P cb q r)
    (ho : o.1 = update r.1 ca true)
    (hs : SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf o.1)
      (cmap circleOf p.1) (pt cb) (qt cb) (pt ca) (qt ca) (lab circleOf r) (lab circleOf q)
      (lab circleOf o) (lab circleOf p)) : Arrow circleOf pt qt P ca o r :=
  ⟨a.base b, ho, hs.2.2.1⟩

/-- The labelling matched with the middle one of two composable arrows is unique. -/
theorem swapOb_unique (h : IsLadybugCube circleOf pt qt) {ca cb : Fin n}
    {p q r o o' : LabelOb P} (a : Arrow circleOf pt qt P ca p q)
    (b : Arrow circleOf pt qt P cb q r) (ho : o.1 = update r.1 ca true)
    (hs : SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf o.1)
      (cmap circleOf p.1) (pt cb) (qt cb) (pt ca) (qt ca) (lab circleOf r) (lab circleOf q)
      (lab circleOf o) (lab circleOf p))
    (ho' : o'.1 = update r.1 ca true)
    (hs' : SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf o'.1)
      (cmap circleOf p.1) (pt cb) (qt cb) (pt ca) (qt ca) (lab circleOf r) (lab circleOf q)
      (lab circleOf o') (lab circleOf p)) : o = o' := by
  refine ob_ext h.surj (ho.trans ho'.symm) ?_
  have m1 := (swap_arrow_snd a b ho hs).ms h
  have m2 := (swap_arrow_fst a b ho hs).ms h
  have m3 := a.ms h
  rw [ho] at hs m1 m2
  rw [ho'] at hs'
  exact SwapRel.unique m1 m2 m3 hs hs'

variable (circleOf pt qt P)

/-- The swap quiver of labellings over a cube of resolutions: an arrow changes one crossing
from `1` to `0` along an edge of the cube whose edge map relates the two labellings, and the
swap of two composable arrows is the matching of paths around a face. -/
noncomputable def labelQuiver (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P) :
    SwapQuiver.{0, 0, 0} (LabelOb P) (Fin n) where
  Hom o o' := {c : Fin n // Arrow circleOf pt qt P c o o'}
  letter a := a.1
  supp o := vsupp o.1
  swap a b :=
    ⟨Classical.choose (exists_swapOb h hP a.2 b.2),
      ⟨b.1, swap_arrow_fst a.2 b.2 (Classical.choose_spec (exists_swapOb h hP a.2 b.2)).1
        (Classical.choose_spec (exists_swapOb h hP a.2 b.2)).2⟩,
      ⟨a.1, swap_arrow_snd a.2 b.2 (Classical.choose_spec (exists_swapOb h hP a.2 b.2)).1
        (Classical.choose_spec (exists_swapOb h hP a.2 b.2)).2⟩⟩

variable {circleOf pt qt P}

/-- The middle labelling of a swapped pair of arrows lies over the other middle vertex of the
face and is matched with the original middle labelling. -/
theorem labelQuiver_swap_spec (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {p q r : LabelOb P} (a : (labelQuiver circleOf pt qt P h hP).Hom p q)
    (b : (labelQuiver circleOf pt qt P h hP).Hom q r) :
    ((labelQuiver circleOf pt qt P h hP).swap a b).1.1 = update r.1 a.1 true ∧
      SwapRel (cmap circleOf r.1) (cmap circleOf q.1)
        (cmap circleOf ((labelQuiver circleOf pt qt P h hP).swap a b).1.1) (cmap circleOf p.1)
        (pt b.1) (qt b.1) (pt a.1) (qt a.1) (lab circleOf r) (lab circleOf q)
        (lab circleOf ((labelQuiver circleOf pt qt P h hP).swap a b).1) (lab circleOf p) :=
  Classical.choose_spec (exists_swapOb h hP a.2 b.2)

/-- Between two labellings there is at most one arrow. -/
theorem labelQuiver_hom_subsingleton (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) (o o' : LabelOb P) :
    Subsingleton ((labelQuiver circleOf pt qt P h hP).Hom o o') := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  by_contra hne
  have h1 : o.1 a.1 = true := by rw [a.2.2.1, update_self]
  rw [b.2.2.1, update_of_ne hne, a.2.1] at h1
  exact Bool.noConfusion h1

/-- The hexagon relation for labellings of circles: the two ways of moving a decoration of a
path through three crossings to the path through the same crossings in the opposite order end
in the same labellings. -/
theorem hex_ob (h : IsLadybugCube circleOf pt qt) {c₁ c₂ c₃ : Fin n}
    {p q r s q₁ r₂ q₃ r₁' q₂' r₃' : LabelOb P}
    (a : Arrow circleOf pt qt P c₁ p q) (b : Arrow circleOf pt qt P c₂ q r)
    (c : Arrow circleOf pt qt P c₃ r s)
    (e₁ : q₁.1 = update r.1 c₁ true)
    (S₁ : SwapRel (cmap circleOf r.1) (cmap circleOf q.1) (cmap circleOf q₁.1)
      (cmap circleOf p.1) (pt c₂) (qt c₂) (pt c₁) (qt c₁) (lab circleOf r) (lab circleOf q)
      (lab circleOf q₁) (lab circleOf p))
    (e₂ : r₂.1 = update s.1 c₁ true)
    (S₂ : SwapRel (cmap circleOf s.1) (cmap circleOf r.1) (cmap circleOf r₂.1)
      (cmap circleOf q₁.1) (pt c₃) (qt c₃) (pt c₁) (qt c₁) (lab circleOf s) (lab circleOf r)
      (lab circleOf r₂) (lab circleOf q₁))
    (e₃ : q₃.1 = update r₂.1 c₂ true)
    (S₃ : SwapRel (cmap circleOf r₂.1) (cmap circleOf q₁.1) (cmap circleOf q₃.1)
      (cmap circleOf p.1) (pt c₃) (qt c₃) (pt c₂) (qt c₂) (lab circleOf r₂) (lab circleOf q₁)
      (lab circleOf q₃) (lab circleOf p))
    (e₁' : r₁'.1 = update s.1 c₂ true)
    (S₁' : SwapRel (cmap circleOf s.1) (cmap circleOf r.1) (cmap circleOf r₁'.1)
      (cmap circleOf q.1) (pt c₃) (qt c₃) (pt c₂) (qt c₂) (lab circleOf s) (lab circleOf r)
      (lab circleOf r₁') (lab circleOf q))
    (e₂' : q₂'.1 = update r₁'.1 c₁ true)
    (S₂' : SwapRel (cmap circleOf r₁'.1) (cmap circleOf q.1) (cmap circleOf q₂'.1)
      (cmap circleOf p.1) (pt c₃) (qt c₃) (pt c₁) (qt c₁) (lab circleOf r₁') (lab circleOf q)
      (lab circleOf q₂') (lab circleOf p))
    (e₃' : r₃'.1 = update s.1 c₁ true)
    (S₃' : SwapRel (cmap circleOf s.1) (cmap circleOf r₁'.1) (cmap circleOf r₃'.1)
      (cmap circleOf q₂'.1) (pt c₂) (qt c₂) (pt c₁) (qt c₁) (lab circleOf s)
      (lab circleOf r₁') (lab circleOf r₃') (lab circleOf q₂')) :
    q₃ = q₂' ∧ r₂ = r₃' := by
  have h₁₂ : c₁ ≠ c₂ := a.ne b
  have h₂₃ : c₂ ≠ c₃ := b.ne c
  have v₃ : s.1 c₃ = false := c.1
  have v₂ : s.1 c₂ = false := b.base c
  have hr := c.2.1
  have hq := b.2.1
  have hp := a.2.1
  have h₁₃ : c₁ ≠ c₃ := by
    rintro rfl
    have h1 := a.1
    rw [hq, update_of_ne h₁₂, hr, update_self] at h1
    exact Bool.noConfusion h1
  have v₁ : s.1 c₁ = false := by
    have h1 := a.1
    rw [hq, update_of_ne h₁₂, hr, update_of_ne h₁₃] at h1
    exact h1
  have hex := cube3_hex h h₂₃.symm h₁₃.symm h₁₂.symm v₃ v₂ v₁
  rw [e₁, hp, hq, hr] at S₁
  rw [e₂, e₁, hr] at S₂
  rw [e₃, e₂, e₁, hp, hq, hr, update_comm h₁₂ true true s.1] at S₃
  rw [e₁', hq, hr] at S₁'
  rw [e₂', e₁', hp, hq, hr] at S₂'
  rw [e₃', e₂', e₁'] at S₃'
  obtain ⟨hx, hy⟩ := hex (lab circleOf s) (lab circleOf p) (lab circleOf r) (lab circleOf r₁')
    (lab circleOf r₃') (lab circleOf r₂) (lab circleOf q) (lab circleOf q₂') (lab circleOf q₁)
    (lab circleOf q₃) S₁' S₂' S₃' S₁ S₂ S₃
  refine ⟨ob_ext h.surj ?_ hy.symm, ob_ext h.surj (e₂.trans e₃'.symm) hx.symm⟩
  rw [e₃, e₂, e₂', e₁']
  exact update_comm h₁₂ true true s.1

/-- Two composable pairs of arrows with the same ends and the same middle labelling are
equal. -/
theorem labelQuiver_pair_ext (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {p r : LabelOb P}
    (x y : (o : LabelOb P) × (labelQuiver circleOf pt qt P h hP).Hom p o ×
      (labelQuiver circleOf pt qt P h hP).Hom o r) (e : x.1 = y.1) : x = y := by
  obtain ⟨o₁, a₁, b₁⟩ := x
  obtain ⟨o₂, a₂, b₂⟩ := y
  have e' : o₁ = o₂ := e
  subst e'
  have := labelQuiver_hom_subsingleton h hP p o₁
  have := labelQuiver_hom_subsingleton h hP o₁ r
  rw [Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]

/-- Two composable triples of arrows with the same ends and the same middle labellings are
equal. -/
theorem labelQuiver_triple_ext (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {p s : LabelOb P} (t t' : (labelQuiver circleOf pt qt P h hP).Triple p s)
    (e₁ : t.1 = t'.1) (e₂ : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨q, r, a, b, c⟩ := t
  obtain ⟨q', r', a', b', c'⟩ := t'
  have e₁' : q = q' := e₁
  have e₂' : r = r' := e₂
  subst e₁' e₂'
  have := labelQuiver_hom_subsingleton h hP p q
  have := labelQuiver_hom_subsingleton h hP q r
  have := labelQuiver_hom_subsingleton h hP r s
  rw [Subsingleton.elim a a', Subsingleton.elim b b', Subsingleton.elim c c']

/-- **The quiver of labellings is coherent**: the swap is an involution and satisfies the
hexagon relation. -/
theorem labelQuiver_isCoherent (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) : (labelQuiver circleOf pt qt P h hP).IsCoherent where
  letter_mem {p q} a := by
    show a.1 ∈ vsupp p.1
    rw [mem_vsupp, a.2.2.1, update_self]
  supp_tgt {p q} a := by
    show vsupp q.1 = (vsupp p.1).erase a.1
    ext i
    rw [Finset.mem_erase, mem_vsupp, mem_vsupp, a.2.2.1]
    by_cases hi : i = a.1
    · subst hi
      simp [a.2.1]
    · simp [hi]
  letter_swap_fst _ _ := rfl
  letter_swap_snd _ _ := rfl
  swap_swap {p q r} a b := by
    apply labelQuiver_pair_ext h hP
    have S := labelQuiver_swap_spec h hP a b
    have S' := labelQuiver_swap_spec h hP ((labelQuiver circleOf pt qt P h hP).swap a b).2.1
      ((labelQuiver circleOf pt qt P h hP).swap a b).2.2
    exact swapOb_unique h ((labelQuiver circleOf pt qt P h hP).swap a b).2.1.2
      ((labelQuiver circleOf pt qt P h hP).swap a b).2.2.2 S'.1 S'.2 b.2.2.1 S.2.symm
  hexagon {p s} t := by
    obtain ⟨q, r, a, b, c⟩ := t
    have S₁ := labelQuiver_swap_spec h hP a b
    have S₂ := labelQuiver_swap_spec h hP ((labelQuiver circleOf pt qt P h hP).swap a b).2.2 c
    have S₃ := labelQuiver_swap_spec h hP ((labelQuiver circleOf pt qt P h hP).swap a b).2.1
      ((labelQuiver circleOf pt qt P h hP).swap
        ((labelQuiver circleOf pt qt P h hP).swap a b).2.2 c).2.1
    have S₁' := labelQuiver_swap_spec h hP b c
    have S₂' := labelQuiver_swap_spec h hP a ((labelQuiver circleOf pt qt P h hP).swap b c).2.1
    have S₃' := labelQuiver_swap_spec h hP
      ((labelQuiver circleOf pt qt P h hP).swap a
        ((labelQuiver circleOf pt qt P h hP).swap b c).2.1).2.2
      ((labelQuiver circleOf pt qt P h hP).swap b c).2.2
    obtain ⟨e1, e2⟩ := hex_ob h a.2 b.2 c.2 S₁.1 S₁.2 S₂.1 S₂.2 S₃.1 S₃.2 S₁'.1 S₁'.2 S₂'.1
      S₂'.2 S₃'.1 S₃'.2
    exact labelQuiver_triple_ext h hP _ _ e1 e2

/-- The support of a labelling in the quiver of labellings is the set of crossings of its
smoothing in the state `1`. -/
theorem labelQuiver_supp (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    (o : LabelOb P) : (labelQuiver circleOf pt qt P h hP).supp o = vsupp o.1 :=
  rfl

/-- The arrows between two labellings are finitely many. -/
instance labelQuiver_hom_finite (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) (o o' : LabelOb P) :
    Finite ((labelQuiver circleOf pt qt P h hP).Hom o o') :=
  inferInstanceAs (Finite {c : Fin n // Arrow circleOf pt qt P c o o'})

/-- An arrow across the edge that changes the crossing `c` carries the letter `c`. -/
theorem labelQuiver_letter_eq (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {s : Fin n → Bool} {c : Fin n} (hc : s c = false) {x : {l // P (update s c true) l}}
    {y : {l // P s l}}
    (a : (labelQuiver circleOf pt qt P h hP).Hom ⟨update s c true, x⟩ ⟨s, y⟩) : a.1 = c := by
  by_contra hne
  have h1 : update s c true c = update s a.1 true c := congrFun a.2.2.1 c
  rw [update_self, update_of_ne (Ne.symm hne), hc] at h1
  exact Bool.noConfusion h1

/-- There is an arrow across an edge of the cube exactly when the edge map relates the two
labellings. -/
theorem labelQuiver_nonempty_hom_iff (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) {s : Fin n → Bool} {c : Fin n} (hc : s c = false)
    (x : {l // P (update s c true) l}) (y : {l // P s l}) :
    Nonempty ((labelQuiver circleOf pt qt P h hP).Hom ⟨update s c true, x⟩ ⟨s, y⟩) ↔
      Edge (circleOf s) (circleOf (update s c true)) (pt c) (qt c)
        (fun z => y.1 (circleOf s z)) (fun z => x.1 (circleOf (update s c true) z)) := by
  constructor
  · rintro ⟨a⟩
    have ha := a.2.2.2
    rw [labelQuiver_letter_eq h hP hc a] at ha
    exact (edge_comp_iff sigma_mk_injective sigma_mk_injective).1 ha
  · intro he
    exact ⟨⟨c, hc, rfl, (edge_comp_iff sigma_mk_injective sigma_mk_injective).2 he⟩⟩

/-- Across an edge of the cube whose edge map relates two labellings there is exactly one
arrow. -/
theorem labelQuiver_card_hom_of_edge (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) {s : Fin n → Bool} {c : Fin n} (hc : s c = false)
    (x : {l // P (update s c true) l}) (y : {l // P s l})
    (he : Edge (circleOf s) (circleOf (update s c true)) (pt c) (qt c)
      (fun z => y.1 (circleOf s z)) (fun z => x.1 (circleOf (update s c true) z))) :
    Nat.card ((labelQuiver circleOf pt qt P h hP).Hom ⟨update s c true, x⟩ ⟨s, y⟩) = 1 := by
  have := labelQuiver_hom_subsingleton h hP ⟨update s c true, x⟩ ⟨s, y⟩
  have := (labelQuiver_nonempty_hom_iff h hP hc x y).2 he
  exact Nat.card_unique

/-- Across an edge of the cube whose edge map does not relate two labellings there is no
arrow. -/
theorem labelQuiver_card_hom_of_not_edge (h : IsLadybugCube circleOf pt qt)
    (hP : Closed circleOf pt qt P) {s : Fin n → Bool} {c : Fin n} (hc : s c = false)
    (x : {l // P (update s c true) l}) (y : {l // P s l})
    (he : ¬ Edge (circleOf s) (circleOf (update s c true)) (pt c) (qt c)
      (fun z => y.1 (circleOf s z)) (fun z => x.1 (circleOf (update s c true) z))) :
    Nat.card ((labelQuiver circleOf pt qt P h hP).Hom ⟨update s c true, x⟩ ⟨s, y⟩) = 0 := by
  have : IsEmpty ((labelQuiver circleOf pt qt P h hP).Hom ⟨update s c true, x⟩ ⟨s, y⟩) :=
    ⟨fun a => he ((labelQuiver_nonempty_hom_iff h hP hc x y).1 ⟨a⟩)⟩
  exact Nat.card_of_isEmpty

/-- **The swap is the matching of paths.**  For composable arrows `a` from `p` to `q` and `b`
from `q` to `r`, the middle labelling of the swapped pair lies over the vertex of `r` with the
crossing of `a` changed, and it is matched with `q` around the face above `r`. -/
theorem labelQuiver_swapRel (h : IsLadybugCube circleOf pt qt) (hP : Closed circleOf pt qt P)
    {p q r : LabelOb P} (a : (labelQuiver circleOf pt qt P h hP).Hom p q)
    (b : (labelQuiver circleOf pt qt P h hP).Hom q r) :
    ((labelQuiver circleOf pt qt P h hP).swap a b).1.1 = update r.1 a.1 true ∧
      SwapRel (circleOf r.1) (circleOf q.1)
        (circleOf ((labelQuiver circleOf pt qt P h hP).swap a b).1.1) (circleOf p.1)
        (pt b.1) (qt b.1) (pt a.1) (qt a.1) (fun z => r.2.1 (circleOf r.1 z))
        (fun z => q.2.1 (circleOf q.1 z))
        (fun z => ((labelQuiver circleOf pt qt P h hP).swap a b).1.2.1
          (circleOf ((labelQuiver circleOf pt qt P h hP).swap a b).1.1 z))
        (fun z => p.2.1 (circleOf p.1 z)) := by
  have S := labelQuiver_swap_spec h hP a b
  exact ⟨S.1, (swapRel_comp_iff sigma_mk_injective sigma_mk_injective sigma_mk_injective
    sigma_mk_injective).1 S.2⟩

end Quiver

end CubeChains
