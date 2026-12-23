/-
The skeleta on the discs dual to a triangulation, removed one after the other.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Absorb
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Moving
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Removal
import Canon.Lemmas.Links3.FiniteGauge.SimplexEdge

/-!
# Removing the skeleta of all discs

In a Reshetikhin–Turaev theory the ribbonisation of the foam dual to a triangulation by skeleta of
its discs has the map of the foam without skeleta, where the point of every disc acts on one line
around the disc.  The discs lose their skeleta one after the other.  In every tetrahedron the discs
dual to its edges follow in the order `01`, `12`, `02`, `23`, `13`, `03`, in which their strands lie
ever further from the point dual to the tetrahedron.

## Main definitions

* `DefectTQFT.edgeKey`: the order of the edges of a triangulation.
* `DefectTQFT.skeletonMaps`: the coupons at the tetrahedra with the skeleta of the discs.
* `DefectTQFT.pointsIn`: the points of some discs act on chosen lines around them.

## Main results

* `DefectTQFT.isGraphMap_skeletonMaps_datum_iff`: a ribbonisation by skeleta has the map of a graph
  without them.
-/

open CategoryTheory MonoidalCategory DGGPR FieldTheoryResults.Orbifold FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Order

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ} (s : T.Simplex d)
  {i j i' j' : Fin (d + 1)}

/-- The edges of a triangulation are ordered by their greatest vertex, and those with one greatest
vertex by their smallest vertex downwards. -/
def edgeKey (e : T.Simplex 1) : Fin T.numVertices ×ₗ (Fin T.numVertices)ᵒᵈ :=
  toLex (e.vertex 1, OrderDual.toDual (e.vertex 0))

/-- The place of an edge of a simplex. -/
theorem edgeKey_edge (h : i < j) :
    edgeKey (s.edge i j h) = toLex (s.vertex j, OrderDual.toDual (s.vertex i)) := by
  rw [edgeKey, Published3.SimplexEdge.vertex_zero rfl (s.vertex.strictMono h),
    Published3.SimplexEdge.vertex_one rfl (s.vertex.strictMono h)]

/-- The order of the edges of a simplex. -/
theorem edgeKey_edge_lt_iff (h : i < j) (h' : i' < j') :
    edgeKey (s.edge i j h) < edgeKey (s.edge i' j' h') ↔ j < j' ∨ j = j' ∧ i' < i := by
  simp [edgeKey_edge, Prod.Lex.toLex_lt_toLex]

/-- An edge of a simplex determines its vertices. -/
theorem eq_of_edge_eq {h : i < j} {h' : i' < j'} (he : s.edge i j h = s.edge i' j' h') :
    i = i' ∧ j = j' := by
  simpa [edgeKey_edge, and_comm] using congrArg edgeKey he

/-- The edges of a simplex lie in it. -/
theorem edge_subset (h : i < j) : (s.edge i j h).1 ⊆ s.1 :=
  Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
    (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))

/-- The order of the edges of a triangle. -/
theorem edgeKey_face_lt (F : T.Simplex 2) {k l : Fin 3}
    (h : l = 2 ∧ k ≠ 2 ∨ l = 0 ∧ k = 1) : edgeKey (F.face l) < edgeKey (F.face k) := by
  have key : ∀ k l : Fin 3, (l = 2 ∧ k ≠ 2 ∨ l = 0 ∧ k = 1) →
      l.succAbove 1 < k.succAbove 1 ∨
        l.succAbove 1 = k.succAbove 1 ∧ k.succAbove 0 < l.succAbove 0 := by
    decide
  simp only [edgeKey, TriangulationB.Simplex.vertex_face, Prod.Lex.toLex_lt_toLex,
    OrderDual.toDual_lt_toDual, OrderEmbedding.lt_iff_lt, EmbeddingLike.apply_eq_iff_eq]
  exact key k l h

end Order

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- The identity of a line is linear. -/
theorem ActedLine.isLinear_id (L : ActedLine A) : L.IsLinear L (𝟙 _) := ⟨by simp, by simp⟩

variable {L L' L'' : ActedLine A} {φ : L.X ⟶ L'.X} {ψ : L'.X ⟶ L''.X}

/-- Linear maps of lines compose. -/
theorem ActedLine.IsLinear.comp (h : L.IsLinear L' φ) (h' : L'.IsLinear L'' ψ) :
    L.IsLinear L'' (φ ≫ ψ) where
  left := by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h'.left, reassoc_of% h.left]
  right b := by rw [comp_whiskerRight, Category.assoc, h'.right, reassoc_of% h.right]

/-- Points act naturally in linear maps. -/
theorem ActedLine.IsLinear.comp_act [MonObj A] (h : L.IsLinear L' φ) (i : Fin 3) (γ : A ⟶ A) :
    φ ≫ L'.act i γ = L.act i γ ≫ φ := by
  fin_cases i
  exacts [(actRightBy_naturality (h.right true) γ).symm, (actLeftBy_naturality h.left γ).symm,
    (actRightBy_naturality (h.right false) γ).symm]

/-- Some points of the three discs at a line act by a linear map. -/
theorem ActedLine.IsMultimodule.isLinear_points [BraidedCategory C] [MonObj A]
    (hL : L.IsMultimodule) {γ : Fin 3 → (A ⟶ A)} (hγ : ∀ i, IsCentralEnd (γ i)) (p : Fin 3 → Prop)
    [∀ i, Decidable (p i)] : let φ i := if p i then L.act i (γ i) else 𝟙 _
    L.IsLinear L (φ 0 ≫ φ 1 ≫ φ 2) := by
  have h (i : Fin 3) : L.IsLinear L (if p i then L.act i (γ i) else 𝟙 _) := by
    split_ifs
    exacts [hL.isLinear_act (hγ _) i, L.isLinear_id]
  exact (h 0).comp ((h 1).comp (h 2))

omit [MonoidalCategory C] in
/-- A composition of three commuting endomorphisms one of which is added. -/
theorem comp_eq_comp_of_ne {X : C} {φ φ' : Fin 3 → (X ⟶ X)} {k : Fin 3} {ψ : X ⟶ X}
    (hk : φ k = 𝟙 X) (hk' : φ' k = ψ) (hφ' : ∀ i, i ≠ k → φ' i = φ i)
    (h : ∀ i, φ i ≫ ψ = ψ ≫ φ i) : φ' 0 ≫ φ' 1 ≫ φ' 2 = ψ ≫ φ 0 ≫ φ 1 ≫ φ 2 := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [hk', hφ' 1 (by decide), hφ' 2 (by decide), hk, Category.id_comp]
  · rw [hk', hφ' 0 (by decide), hφ' 2 (by decide), hk, Category.id_comp, reassoc_of% h 0]
  · rw [hk', hφ' 0 (by decide), hφ' 1 (by decide), hk, Category.comp_id, h, reassoc_of% h 0]

end Linear

section Maps

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The edges of the faces of a tetrahedron. -/
theorem faceEdge_eq (s : t.toTriangulation.Simplex 3) (i : Fin 4) (j : Fin 3) :
    faceEdge s i j = (s.face i).face j := by
  have key (p q : Fin 4) (h : p < q) (hp : i.succAbove (j.succAbove 0) = p ∧
      i.succAbove (j.succAbove 1) = q) : s.edge p q h = (s.face i).face j :=
    ((face_face_eq_iff h i j).2 hp).symm
  fin_cases i <;> fin_cases j
  exacts [key 2 3 (by decide) (by decide), key 1 3 (by decide) (by decide),
    key 1 2 (by decide) (by decide), key 2 3 (by decide) (by decide),
    key 0 3 (by decide) (by decide), key 0 2 (by decide) (by decide),
    key 1 3 (by decide) (by decide), key 0 3 (by decide) (by decide),
    key 0 1 (by decide) (by decide), key 1 2 (by decide) (by decide),
    key 0 2 (by decide) (by decide), key 0 1 (by decide) (by decide)]

/-- No skeleton near a corner. -/
def SkeletonCorner.none : ∀ positive, SkeletonCorner.Between positive 0 0
  | true => .empty
  | false => .empty

/-- There is no skeleton, whatever the sign of the tetrahedron. -/
theorem SkeletonCorner.none_eq (positive : Bool) :
    (⟨_, _, SkeletonCorner.none positive⟩ : Σ m n, SkeletonCorner m n) = ⟨0, 0, .empty⟩ := by
  cases positive <;> rfl

/-- No skeleton on a disc. -/
def DiscSkeleton.none (e : t.toTriangulation.Simplex 1) : DiscSkeleton t e where
  strands _ := 0
  corner _ _ _ _ _ := SkeletonCorner.none _

/-- The skeleta near a point are determined by those of the six discs. -/
theorem SkeletonCorners.ext_corner {positive : Bool} {x : Fin 4 → Fin 3 → ℕ}
    {c c' : SkeletonCorners positive x} (h : ∀ i j, i < j → c.corner i j = c'.corner i j) :
    c = c' := by
  have key {m n : ℕ} {K K' : SkeletonCorner m n}
      (h : (⟨m, n, K⟩ : Σ m n, SkeletonCorner m n) = ⟨m, n, K'⟩) : K = K' := by
    simpa using h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c'
  obtain rfl := key (h 0 1 (by decide))
  obtain rfl := key (h 0 2 (by decide))
  obtain rfl := key (h 0 3 (by decide))
  obtain rfl := key (h 1 2 (by decide))
  obtain rfl := key (h 1 3 (by decide))
  obtain rfl := key (h 2 3 (by decide))
  rfl

/-- The skeleta near a point with other names of the numbers of strands. -/
def SkeletonCorners.cast {positive : Bool} {x y : Fin 4 → Fin 3 → ℕ}
    (c : SkeletonCorners positive x) (h : x = y) : SkeletonCorners positive y :=
  h ▸ c

/-- The skeleta of the six discs have no part in this. -/
theorem SkeletonCorners.corner_cast {positive : Bool} {x y : Fin 4 → Fin 3 → ℕ}
    (c : SkeletonCorners positive x) (h : x = y) : (c.cast h).corner = c.corner := by
  subst h
  rfl

/-- The skeleta of the discs near the point dual to a tetrahedron. -/
def cornersAt (S : ∀ e, DiscSkeleton t e) (s : t.toTriangulation.Simplex 3) :
    SkeletonCorners (decide (t.sign s = 1)) fun i j => (S ((s.face i).face j)).strands (s.face i) :=
  (skeletonCorners S s).cast
    (funext₂ fun i j => congrArg (fun e => (S e).strands (s.face i)) (faceEdge_eq s i j))

/-- The skeleton of one disc near the point dual to a tetrahedron. -/
theorem corner_cornersAt (S : ∀ e, DiscSkeleton t e) (s : t.toTriangulation.Simplex 3) {i j : Fin 4}
    (h : i < j) : (cornersAt S s).corner i j = ⟨_, _, (S (s.edge i j h)).corner s i j h rfl⟩ := by
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  rw [cornersAt, SkeletonCorners.corner_cast]
  rcases key i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Act

variable {M : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M)
  {φ ψ : t.toTriangulation.Simplex 3 → ∀ F, M F ⟶ M F}

/-- Endomorphisms of the lines at the tetrahedra, one after the other. -/
theorem PointMaps.act_act (h : ∀ s F, φ s F ≫ ψ s F = ψ s F ≫ φ s F) :
    (f.act φ).act ψ = f.act fun s F => φ s F ≫ ψ s F := by
  have hl (s : t.toTriangulation.Simplex 3) (side) : lineMap (fun i => φ s (s.face i)) side ≫
      lineMap (fun i => ψ s (s.face i)) side =
        lineMap (fun i => φ s (s.face i) ≫ ψ s (s.face i)) side := by
    cases side <;> exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  have hl' (s : t.toTriangulation.Simplex 3) (side) : lineMap (fun i => ψ s (s.face i)) side ≫
      lineMap (fun i => φ s (s.face i)) side =
        lineMap (fun i => φ s (s.face i) ≫ ψ s (s.face i)) side := by
    simp only [h]
    cases side <;> exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  funext s
  simp only [PointMaps.act, Category.assoc, ← hl']
  rw [hl, hl']

/-- Endomorphisms of the lines at the tetrahedra commute. -/
theorem PointMaps.act_act_comm (h : ∀ s F, φ s F ≫ ψ s F = ψ s F ≫ φ s F) :
    (f.act φ).act ψ = (f.act ψ).act φ := by
  rw [PointMaps.act_act _ h, PointMaps.act_act _ fun s F => (h s F).symm]
  simp only [h]

open Classical in
/-- The endomorphisms `φ F` of the lines at their tetrahedra `a F`. -/
def atTets (a : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3) (φ : ∀ F, M F ⟶ M F)
    (s : t.toTriangulation.Simplex 3) (F : t.toTriangulation.Simplex 2) : M F ⟶ M F :=
  if a F = s then φ F else 𝟙 _

end Act

section Points

variable {A : C} [MonObj A] {L : t.toTriangulation.Simplex 2 → ActedLine A}
  {γ : t.toTriangulation.Simplex 1 → (A ⟶ A)}
  {p : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2}
  {Q : Finset (t.toTriangulation.Simplex 1)} {e : t.toTriangulation.Simplex 1}
  {F : t.toTriangulation.Simplex 2}

open Classical in
variable (L γ p Q F) in
/-- The points of the discs in `Q` act on the lines `p e`: their action on the line `F`. -/
def pointsIn : (L F).X ⟶ (L F).X :=
  let φ i := if p (F.face i) = F ∧ F.face i ∈ Q then (L F).act i (γ (F.face i)) else 𝟙 _
  φ 0 ≫ φ 1 ≫ φ 2

/-- The point of a disc acts naturally in linear maps. -/
theorem discAct_comp {φ : (L F).X ⟶ (L F).X} (h : (L F).IsLinear (L F) φ) (γ : A ⟶ A) :
    discAct L e γ F ≫ φ = φ ≫ discAct L e γ F := by
  have key (i : Fin 3) : (if F.face i = e then (L F).act i γ else 𝟙 _) ≫ φ =
      φ ≫ if F.face i = e then (L F).act i γ else 𝟙 _ := by
    split_ifs
    exacts [(h.comp_act i γ).symm, (Category.id_comp _).trans (Category.comp_id _).symm]
  simp only [discAct, Category.assoc]
  rw [key, reassoc_of% key 1, reassoc_of% key 0]

open Classical in
/-- A point on another line. -/
theorem pointsIn_insert_of_ne (h : p e ≠ F) :
    pointsIn L γ p (insert e Q) F = pointsIn L γ p Q F := by
  have key (i : Fin 3) : (p (F.face i) = F ∧ F.face i ∈ insert e Q) ↔
      (p (F.face i) = F ∧ F.face i ∈ Q) := by
    refine and_congr_right fun hi => ?_
    rw [Finset.mem_insert, or_iff_right]
    rintro rfl
    exact h hi
  simp only [pointsIn, key]

variable [BraidedCategory C] (hL : ∀ F, (L F).IsMultimodule) (hγ : ∀ e, IsCentralEnd (γ e))
include hL hγ

/-- The points of the discs act by linear maps. -/
theorem isLinear_pointsIn : (L F).IsLinear (L F) (pointsIn L γ p Q F) :=
  (hL F).isLinear_points (fun i => hγ (F.face i)) fun i => p (F.face i) = F ∧ F.face i ∈ Q

/-- The point of a disc acts by a linear map. -/
theorem isLinear_discAct : (L F).IsLinear (L F) (discAct L e (γ e) F) :=
  (hL F).isLinear_points (fun _ => hγ e) fun i => F.face i = e

open Classical in
/-- A further point on a line. -/
theorem pointsIn_insert (he : e ∉ Q) (h : p e = F) (heF : e.1 ⊆ F.1) :
    pointsIn L γ p (insert e Q) F = discAct L e (γ e) F ≫ pointsIn L γ p Q F := by
  obtain ⟨k, rfl⟩ := TriangulationB.Simplex.exists_face_eq heF
  have hk (i : Fin 3) : F.face i = F.face k ↔ i = k := F.face_injective.eq_iff
  have hd : discAct L (F.face k) (γ (F.face k)) F = (L F).act k (γ (F.face k)) :=
    (comp_eq_comp_of_ne (φ := fun _ => 𝟙 _) (φ' := fun i => if F.face i = F.face k then
      (L F).act i (γ (F.face k)) else 𝟙 _) (ψ := (L F).act k (γ (F.face k))) rfl (if_pos rfl)
      (fun i hi => if_neg fun h' => hi ((hk i).1 h'))
      (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (by rw [Category.id_comp, Category.id_comp, Category.comp_id])
  rw [hd]
  refine comp_eq_comp_of_ne (k := k) (φ := fun i => if p (F.face i) = F ∧ F.face i ∈ Q then
      (L F).act i (γ (F.face i)) else 𝟙 _) (φ' := fun i => if p (F.face i) = F ∧
      F.face i ∈ insert (F.face k) Q then (L F).act i (γ (F.face i)) else 𝟙 _)
      (if_neg fun h' => he h'.2) (if_pos ⟨h, Finset.mem_insert_self _ _⟩)
    (fun i hi => if_congr (and_congr_right fun _ => ?_) rfl rfl) fun i => ?_
  · rw [Finset.mem_insert, hk, or_iff_right hi]
  · split_ifs
    · exact (hL F).act_comm (hγ _) _ _
    · rw [Category.id_comp, Category.comp_id]

end Points

variable [BraidedCategory C] {A : C} [FrobeniusObj A]

/-- Linear maps of the lines keep the labels of all points. -/
theorem isPointLabel_act {L : t.toTriangulation.Simplex 2 → ActedLine A}
    {g : PointMaps t fun F => (L F).X} (hg : ∀ s, IsPointLabel (fun i => L (s.face i)) (g s))
    {φ : t.toTriangulation.Simplex 3 → ∀ F, (L F).X ⟶ (L F).X}
    (hφ : ∀ s F, (L F).IsLinear (L F) (φ s F)) (s : t.toTriangulation.Simplex 3) :
    IsPointLabel (fun i => L (s.face i)) (g.act φ s) :=
  (hg s).comp (fun _ => hφ s _) fun _ => hφ s _

variable [RightRigidCategory C]

/-- The coupons at the tetrahedra, with the labels `f` and the skeleta `S` of the discs. -/
def skeletonMaps (θ : 𝟭 C ≅ 𝟭 C) (S : ∀ e, DiscSkeleton t e)
    (L : t.toTriangulation.Simplex 2 → ActedLine A) (γ : t.toTriangulation.Simplex 1 → (A ⟶ A))
    (f : PointMaps t fun F => (L F).X) :
    PointMaps t fun F => (L F).colour fun j => (S (F.face j)).strands F := fun s =>
  (cornersAt S s).draw θ (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _)
    (fun i => L (s.face i)) (f s)

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- The coupon at a tetrahedron with the skeleta there. -/
theorem arrow_skeletonMaps (S : ∀ e, DiscSkeleton t e)
    (L : t.toTriangulation.Simplex 2 → ActedLine A) (γ : t.toTriangulation.Simplex 1 → (A ⟶ A))
    (f : PointMaps t fun F => (L F).X) (s : t.toTriangulation.Simplex 3) :
    Arrow.mk (skeletonMaps θ S L γ f s) = Arrow.mk ((skeletonCorners S s).draw θ
      (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _) (fun i => L (s.face i)) (f s)) := by
  have key {x y : Fin 4 → Fin 3 → ℕ} {positive : Bool} (c : SkeletonCorners positive x) (h : x = y)
      (β : Fin 4 → Fin 4 → (A ⟶ A)) (L : Fin 4 → ActedLine A) f :
      Arrow.mk ((c.cast h).draw θ β L f) = Arrow.mk (c.draw θ β L f) := by
    subst h
    rfl
  exact key _ _ _ _ _

/-- A retraction that changes nothing. -/
theorem retractPair_eq_const {L : ActedLine A} {x x' : Fin 3 → ℕ} (h : x' = x)
    {R : Retract (L.colour x') (L.colour x)} (hi : R.i = L.change θ x' x)
    (hr : R.r = L.change θ x x') :
    (⟨_, _, R⟩ : RetractPair C) = RetractPair.const.obj (L.colour x') ∧ R.r ≫ R.i = 𝟙 _ := by
  subst h
  rw [L.change_self] at hi hr
  obtain rfl := retract_eq_refl hi hr
  exact ⟨rfl, Category.comp_id _⟩

/-- The coupon at a point with other names of the numbers of strands. -/
theorem SkeletonCorners.draw_congr {positive : Bool} {x x' : Fin 4 → Fin 3 → ℕ}
    (c : SkeletonCorners positive x) (c' : SkeletonCorners positive x') (h : x' = x)
    (hc : ∀ i j, i < j → c'.corner i j = c.corner i j) (β : Fin 4 → Fin 4 → (A ⟶ A))
    (L : Fin 4 → ActedLine A) (f : lineProduct (fun i => (L i).X) (!positive) ⟶
      lineProduct (fun i => (L i).X) positive) :
    c.draw θ β L f = lineMap (fun i => (L i).change θ (x i) (x' i)) (!positive) ≫
      c'.draw θ β L f ≫ lineMap (fun i => (L i).change θ (x' i) (x i)) positive := by
  subst h
  obtain rfl := SkeletonCorners.ext_corner hc
  simp only [ActedLine.change_self, lineMap_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Maps

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'}

section Lines

variable {A : C} [FrobeniusObj A] {L : t.toTriangulation.Simplex 2 → ActedLine A}
  {γ : t.toTriangulation.Simplex 1 → (A ⟶ A)} (hL : ∀ F, (L F).IsMultimodule)
include hL

variable (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r) (hs : TensorCat.IsSymmetricAlgebra A θ ComonObj.counit)
  (hA : ComonObj.comul (X := A) ≫ MonObj.mul = 𝟙 A) (hγ : ∀ e, IsCentralEnd (γ e))
  {S : ∀ e, DiscSkeleton t e} {g : PointMaps t fun F => (L F).X}
  (hg : ∀ s, IsPointLabel (fun i => L (s.face i)) (g s)) {n : ℤ} {m : Z.obj R ⟶ Z.obj R'}
include hθ hs hA hγ hg

omit [IsAlgClosed k] in
/-- Without skeleta the coupons are the labels of the points. -/
theorem skeletonMaps_none : skeletonMaps θ DiscSkeleton.none L γ g = g := by
  funext s
  refine SkeletonCorners.draw_empty (fun i => hL (s.face i)) hA hθ.1.2 hs (fun i j => ?_) _
    (fun i j h => ?_) (hg s)
  · split_ifs
    exacts [hγ _, ⟨by simp, by simp⟩]
  · exact (corner_cornersAt DiscSkeleton.none s h).trans (SkeletonCorner.none_eq _)

include hr

open Classical in
/-- **The skeleton of one disc**, if those before it are removed: its point remains. -/
theorem isGraphMap_skeletonMaps_update_iff {e : t.toTriangulation.Simplex 1}
    (hS : (S e).IsAdmissible) (hS' : ∀ e', edgeKey e' < edgeKey e → S e' = .none e') :
    ∃ (s : t.toTriangulation.Simplex 3) (F : t.toTriangulation.Simplex 2), e.1 ⊆ F.1 ∧ F.1 ⊆ s.1 ∧
      ((facesData t _ (skeletonMaps θ S L γ g).coupons).IsGraphMap Z.map n m ↔
        (facesData t _ (skeletonMaps θ (Function.update S e (.none e)) L γ
          (g.act (pointAt L e (γ e) s F))).coupons).IsGraphMap Z.map n m) := by
  have hrib := hθ.1.2
  set S' := Function.update S e (.none e) with hS'def
  have hne (e') (h : e' ≠ e) : S' e' = S e' := Function.update_of_ne h _ _
  have hself : S' e = .none e := Function.update_self _ _ _
  have hF (F : t.toTriangulation.Simplex 2) (h : e.1 ⊆ F.1 → (S e).strands F = 0) :
      (fun j => (S' (F.face j)).strands F) = fun j => (S (F.face j)).strands F := by
    funext j
    by_cases hj : F.face j = e
    · subst hj
      rw [hself, h (Finset.erase_subset _ _)]
      rfl
    · rw [hne _ hj]
  let T (F : t.toTriangulation.Simplex 2) :
      Retract ((L F).colour fun j => (S' (F.face j)).strands F)
        ((L F).colour fun j => (S (F.face j)).strands F) :=
    { i := (L F).change θ _ _
      r := (L F).change θ _ _
      retract := by
        by_cases h : e.1 ⊆ F.1
        · obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_face_eq h
          refine (hL F).change_comp_change hrib hA j ?_ (fun i hi => ?_) (fun h => ?_) fun h => ?_
          · rw [hself]
            rfl
          · rw [hne _ fun h => hi (F.face_injective h)]
          · rw [hS' _ (edgeKey_face_lt F (Or.inl ⟨rfl, h⟩))]
            rfl
          · rw [hS' _ (edgeKey_face_lt F (Or.inr ⟨rfl, h⟩))]
            rfl
        · rw [hF F fun h' => absurd h' h, (L F).change_self, Category.comp_id] }
  have hcorner (s) {i j : Fin 4} (h : i < j) (h' : s.edge i j h ≠ e) :
      (cornersAt S' s).corner i j = (cornersAt S s).corner i j := by
    rw [corner_cornersAt S' s h, corner_cornersAt S s h, hne _ h']
  obtain ⟨s₀, hs₀, hpoints⟩ := hS.exists_points_eq_one
  obtain ⟨i₀, j₀, h₀, he₀⟩ := exists_edge_eq hs₀
  have hentry : ∀ (b : Bool) (i j : Fin 4), i < j → entry b i j ≠ i ∧ entry b i j ≠ j := by decide
  refine ⟨s₀, s₀.face (entry (decide (t.sign s₀ = 1)) i₀ j₀),
    he₀ ▸ (edge_subset_face_iff h₀ _).2 (hentry _ _ _ h₀), Finset.erase_subset _ _,
    (isGraphMap_points_iff hθ hr Z e T (fun F hF' => ?_) ?_ (fun s hs => ?_)
    fun s i j h he => ?_).symm⟩
  · exact (retractPair_eq_const (hF F fun _ => hS.strands_eq_zero F hF') rfl rfl).1
  · obtain ⟨F, he, h0⟩ := hS.exists_strands_eq_zero
    exact ⟨F, he, (retractPair_eq_const (hF F fun _ => h0) rfl rfl).2⟩
  · have hact : g.act (pointAt L e (γ e) s₀ (s₀.face (entry (decide (t.sign s₀ = 1)) i₀ j₀))) s =
        g s := by
      have hne : s ≠ s₀ := fun h => hs (h ▸ hs₀)
      simp only [PointMaps.act, pointAt, hne, false_and, if_false, lineMap_id]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [skeletonMaps, skeletonMaps, hact]
    exact (cornersAt S s).draw_congr (cornersAt S' s) (funext fun i => hF (s.face i) fun h =>
      absurd (h.trans (Finset.erase_subset _ _)) hs) (fun i j h => hcorner s h fun he => hs
        (he ▸ edge_subset s h)) _ _ _
  · have hnone (S : ∀ e, DiscSkeleton t e) {i j : Fin 4} (h : i < j)
        (h' : S (s.edge i j h) = .none _) : (cornersAt S s).corner i j = ⟨0, 0, .empty⟩ := by
      rw [corner_cornersAt S s h, h']
      exact SkeletonCorner.none_eq _
    have := SkeletonCorners.draw_erase (fun i => hL (s.face i)) hrib hs hA
      (β := fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _) (fun i j => by
        split_ifs
        exacts [hγ _, ⟨by simp, by simp⟩])
      (cornersAt S s) (cornersAt S' s) h (hnone S' h (by subst he; exact hself))
      (fun i' j' h' hne' => hcorner s h' fun he' => hne'
        (Prod.ext_iff.2 (eq_of_edge_eq s (he'.trans he.symm))))
      (fun i' j' h' hlt => hnone S h' (hS' _ (he ▸ (edgeKey_edge_lt_iff s h' h).2 hlt))) (hg s)
    have hp : ((cornersAt S s).corner i j).2.2.points = ((S e).corner s i j h he).points := by
      subst he
      rw [corner_cornersAt S s h]
    refine this.trans (whisker_eq _ (eq_whisker (congrArg ((cornersAt S' s).draw θ _ _) ?_) _))
    have hone {φ : ∀ l, (L (s.face l)).X ⟶ (L (s.face l)).X} (hφ : φ = fun _ => 𝟙 _) :
        lineMap φ (!decide (t.sign s = 1)) ≫ g s ≫ lineMap φ (decide (t.sign s = 1)) = g s := by
      subst hφ
      rw [lineMap_id, lineMap_id]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [hp]
    by_cases hs : s = s₀
    · subst hs
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq s (he.trans he₀.symm)
      subst he
      rw [(hpoints s i j h rfl).1 rfl, PointMaps.act, pointAt_face h]
      simp only [h, dite_true, pow_one]
      rfl
    · rw [(hpoints s i j h he).2 hs]
      refine (hone ?_).trans (hone ?_).symm
      · funext l
        rw [faceAct]
        split_ifs
        exacts [(hL _).act_id _, rfl]
      · funext l
        simp only [pointAt, hs, false_and, if_false]

variable {p : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2} (hp : ∀ e, e.1 ⊆ (p e).1)
  {a : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3} (ha : ∀ F, F.1 ⊆ (a F).1)
include hp ha

/-- **The skeleta of the discs in `Q`**, if the others are removed: their points remain. -/
theorem isGraphMap_skeletonMaps_iff (Q : Finset (t.toTriangulation.Simplex 1))
    (hS : ∀ e ∈ Q, (S e).IsAdmissible) (hS' : ∀ e ∉ Q, S e = .none e) :
    (facesData t _ (skeletonMaps θ S L γ g).coupons).IsGraphMap Z.map n m ↔
      (facesData t _ (g.act (atTets a (pointsIn L γ p Q))).coupons).IsGraphMap Z.map n m := by
  classical
  induction Q using Finset.induction_on_min_value edgeKey generalizing S g with
  | empty =>
    obtain rfl : S = .none := funext fun e => hS' e (Finset.notMem_empty e)
    have h : g.act (atTets a (pointsIn L γ p ∅)) = g := by
      have h (s) : (fun i => atTets a (pointsIn L γ p ∅) s (s.face i)) = fun i => 𝟙 _ := by
        funext i
        simp [atTets, pointsIn]
      funext s
      rw [PointMaps.act, h, lineMap_id, lineMap_id]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [skeletonMaps_none hL hθ hs hA hγ hg, h]
    rfl
  | insert e Q he hmin ih =>
    have hlt (e') (h : edgeKey e' < edgeKey e) : e' ∉ insert e Q := fun h' => by
      obtain rfl | h' := Finset.mem_insert.1 h'
      · exact h.false
      · exact (h.trans_le (hmin e' h')).false
    obtain ⟨s, F, heF, hF, h⟩ := isGraphMap_skeletonMaps_update_iff hL hθ hr Z hs hA hγ hg
      (n := n) (m := m) (hS e (Finset.mem_insert_self _ _)) fun e' h => hS' e' (hlt e' h)
    have hlin (s' F') : (L F').IsLinear (L F') (pointAt L e (γ e) s F s' F') := by
      unfold pointAt
      split_ifs
      exacts [isLinear_discAct hL hγ, (L F').isLinear_id]
    have hlin' (s' F') : (L F').IsLinear (L F') (atTets a (pointsIn L γ p Q) s' F') := by
      unfold atTets
      split_ifs
      exacts [isLinear_pointsIn hL hγ, (L F').isLinear_id]
    have hcomm (s₁ F₁ s₂) (G : t.toTriangulation.Simplex 2) :
        pointAt L e (γ e) s₁ F₁ s₂ G ≫ atTets a (pointsIn L γ p Q) s₂ G =
          atTets a (pointsIn L γ p Q) s₂ G ≫ pointAt L e (γ e) s₁ F₁ s₂ G := by
      rw [pointAt]
      split_ifs
      exacts [discAct_comp (hlin' s₂ G) (γ e), (Category.id_comp _).trans (Category.comp_id _).symm]
    rw [h, ih (isPointLabel_act hg hlin) (fun e' h' => ?_) fun e' h' => ?_,
      PointMaps.act_act_comm g (φ := pointAt L e (γ e) s F) (hcomm s F),
      isGraphMap_pointAt_iff hθ hr Z (hγ e) (isPointLabel_act hg hlin') heF hF (hp e) (ha _),
      PointMaps.act_act g fun s' F' => (hcomm (a (p e)) (p e) s' F').symm]
    · refine iff_of_eq (congrArg (fun φ => (facesData t _ (g.act φ).coupons).IsGraphMap Z.map n m)
        (funext₂ fun s' F' => ?_))
      rw [← hcomm, pointAt, atTets, atTets]
      by_cases h₁ : p e = F'
      · subst h₁
        rw [pointsIn_insert hL hγ he rfl (hp e)]
        by_cases h₂ : a (p e) = s'
        · rw [if_pos ⟨h₂.symm, rfl⟩, if_pos h₂, if_pos h₂]
        · rw [if_neg fun h => h₂ h.1.symm, if_neg h₂, if_neg h₂, Category.comp_id]
      · rw [pointsIn_insert_of_ne h₁, if_neg fun h => h₁ h.2.symm, Category.id_comp]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem h' he)]
      exact hS e' (Finset.mem_insert_of_mem h')
    · obtain rfl | h := eq_or_ne e' e
      · rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hS' e' fun h'' => (Finset.mem_insert.1 h'').elim h h'

end Lines

open Skeleton

variable {D : SpecialOrbifoldDatum k θ}

/-- **A ribbonisation by skeleta** of the foam dual to a triangulation has the map of the foam
without skeleta, where the point of every disc acts on the line `f e` at its tetrahedron
`A (f e)`. -/
theorem isGraphMap_skeletonMaps_datum_iff (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {S : ∀ e, DiscSkeleton t e}
    (hS : ∀ e, (S e).IsAdmissible) {m : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} (hγ : ∀ e, IsCentralEnd (γ e))
    {a : PointMaps t fun F => (m F).1} (ha : ∀ s : t.toTriangulation.Simplex 3,
      IsPointLabel (positive := decide (t.sign s = 1)) (fun i => D.actedLine (m (s.face i))) (a s))
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2} (hf : ∀ e, e.1 ⊆ (f e).1)
    {A : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3} (hA : ∀ F, F.1 ⊆ (A F).1)
    {n : ℤ} {g : Z.obj R ⟶ Z.obj R'} :
    (facesData t _ (skeletonMaps θ S (fun F => D.actedLine (m F)) γ a).coupons).IsGraphMap Z.map n
        g ↔ (facesData t _ (absorb a.coupons A (pointsOnLine m γ f))).IsGraphMap Z.map n g := by
  classical
  have hpoints (F) : pointsOnLine m γ f F =
      pointsIn (fun F => D.actedLine (m F)) γ f Finset.univ F := by
    have hact (i : Fin 3) (γ : D.A ⟶ D.A) :
        D.actOnLine (m F) i γ = (D.actedLine (m F)).act i γ := by
      fin_cases i <;> rfl
    simp only [pointsOnLine, pointsIn, Finset.mem_univ, and_true, hact]
    rfl
  have habsorb : absorb a.coupons A (pointsOnLine m γ f) =
      (a.act (atTets A (pointsOnLine m γ f))).coupons := by
    funext s
    have h := a.tensorHom_coupons (M' := fun F => (m F).1) s
      (fun i => atTets A (pointsOnLine m γ f) (orbifoldTet t s) ((orbifoldTet t s).face i))
      fun i => atTets A (pointsOnLine m γ f) (orbifoldTet t s) ((orbifoldTet t s).face i)
    exact h
  rw [habsorb, funext hpoints]
  exact isGraphMap_skeletonMaps_iff (L := fun F => D.actedLine (m F))
    (fun F => D.isMultimodule_actedLine (m F)) hθ hr Z D.symmetric D.comul_mul hγ ha hf hA
    Finset.univ (fun e _ => hS e) fun e he => absurd (Finset.mem_univ e) he

end Map

end DefectTQFT

end
