/-
Planar drawings of networks of a Frobenius object in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Colouring
import Canon.Lemmas.DefectTQFT.FRS.Slicing.SignedRow
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle

/-!
# Planar networks in the cube

A planar network of a Frobenius object `A` is a ribbon diagram in the plane of the centres, framed
towards the viewer, coloured by `A`, whose coupons are upright rectangles: vertices with one or more
legs on top and edges with two legs at the bottom.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.fan`: the vertex with any number of outgoing legs.
* `DefectTQFT.FrobeniusNetwork.IsPlanarNetwork`: such a diagram.
* `DefectTQFT.FrobeniusNetwork.IsUprightDiagram`: a diagram that lies in the plane in this way,
  whatever its colours.
* `DefectTQFT.FrobeniusNetwork.planarTrace`: the set of its points in the plane.
* `DefectTQFT.FrobeniusNetwork.planarValue`: its value between the words of colours.
* `DefectTQFT.FrobeniusNetwork.ofCol`, `DefectTQFT.FrobeniusNetwork.toCol`: colourings of a row.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- A colouring of a row as a function. -/
def ofCol : ∀ {n : ℕ}, Col n → Fin n → Bool
  | 0, _, i => i.elim0
  | _ + 1, c, i => Fin.cases c.1 (ofCol c.2) i

/-- A function as a colouring of a row. -/
def toCol : ∀ {n : ℕ}, (Fin n → Bool) → Col n
  | 0, _ => ()
  | _ + 1, g => (g 0, toCol fun i => g i.succ)

theorem ofCol_toCol : ∀ {n : ℕ} (g : Fin n → Bool), ofCol (toCol g) = g
  | 0, g => funext fun i => i.elim0
  | n + 1, g => funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ofCol_toCol fun i => g i.succ) i

theorem toCol_ofCol : ∀ {n : ℕ} (c : Col n), toCol (ofCol c) = c
  | 0, () => rfl
  | _ + 1, (_, t) => Prod.ext rfl (toCol_ofCol t)

/-- Colourings of a row and functions are one. -/
def colEquiv (n : ℕ) : Col n ≃ (Fin n → Bool) where
  toFun := ofCol
  invFun := toCol
  left_inv := toCol_ofCol
  right_inv := ofCol_toCol

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {X Y : Boundary C}

/-- The repeated comultiplication of `A` into `n + 1` legs, bracketed to the right. -/
def branch : ∀ n : ℕ, A ⟶ tensorList (List.replicate (n + 1) A)
  | 0 => 𝟙 A
  | n + 1 => ComonObj.comul ≫ A ◁ branch n

/-- The vertex with `n + 1` outgoing legs, bracketed to the right: the unit, branched. -/
def fan (n : ℕ) : 𝟙_ C ⟶ tensorList (List.replicate (n + 1) A) :=
  MonObj.one ≫ branch A n

omit [RightRigidCategory C] in
theorem fan_one : fan A 1 = copairing A := by
  show MonObj.one ≫ ComonObj.comul ≫ A ◁ 𝟙 A = _
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

omit [RightRigidCategory C] in
theorem fan_two : fan A 2 = tripod A := by
  show MonObj.one ≫ ComonObj.comul ≫ A ◁ (ComonObj.comul ≫ A ◁ 𝟙 A) = _
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, tripod, copairing, Category.assoc]

/-- The legs and the colour of a coupon of a planar network: a vertex or an edge. -/
def IsNetworkCoupon (D : Diagram X Y) (c : Fin D.graph.coupons) : Prop :=
  (∃ (n : ℕ) (rs : List (Fin D.graph.ribbons)), rs.length = n + 1 ∧ D.graph.legs c false = [] ∧
    D.graph.legs c true = rs.map (fun r => (r, false)) ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk (fan A n)) ∨
  ∃ a b, D.graph.legs c false = [(a, true), (b, true)] ∧ D.graph.legs c true = [] ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk (pairing A)

/-- A diagram is a planar network of `A`. -/
structure IsPlanarNetwork (D : Diagram X Y) : Prop where
  /-- There is no closed ribbon. -/
  annular : ∀ r, D.graph.annular r = false
  /-- All ribbons carry `A`. -/
  colour : ∀ r, D.colouring.ribbon r = A
  /-- Ribbons at coupons are directed from bottom base to top base. -/
  dir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true
  /-- The ribbons lie in the plane of the centres, framed towards the viewer. -/
  inPlane : D.InCentrePlane
  /-- The coupons are upright rectangles in that plane. -/
  upright : ∀ c, ∃ l r b t : ℝ, l < r ∧ b < t ∧
    ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2)
  /-- The coupons are vertices and edges. -/
  coupon : ∀ c, IsNetworkCoupon A D c

/-- A diagram in the plane of the centres whose coupons are upright rectangles with legs that
leave each base from its own side, whatever their colours and directions. -/
structure IsUprightDiagram (D : Diagram X Y) : Prop where
  /-- There is no closed ribbon. -/
  annular : ∀ r, D.graph.annular r = false
  /-- A leg at a base ends there from its own side. -/
  ends : ∀ r e c top, (r, e) ∈ D.graph.legs c top → e = !top
  /-- The ribbons lie in the plane of the centres, framed towards the viewer. -/
  inPlane : D.InCentrePlane
  /-- The coupons are upright rectangles in that plane. -/
  upright : ∀ c, ∃ l r b t : ℝ, l < r ∧ b < t ∧
    ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2)
  /-- Every coupon has a leg. -/
  legs_ne : ∀ c, ∃ top, D.graph.legs c top ≠ []

variable {A} in
/-- A planar network is upright. -/
theorem IsPlanarNetwork.isUpright {D : Diagram X Y} (h : IsPlanarNetwork A D) :
    IsUprightDiagram D := by
  refine ⟨h.annular, fun r e c top hm => ?_, h.inPlane, h.upright, fun c => ?_⟩
  · rcases h.coupon c with ⟨n, rs, -, e₀, e₁, -⟩ | ⟨a, b, e₀, e₁, -⟩ <;> cases top <;>
      simp [e₀, e₁] at hm ⊢ <;>
      first | exact hm.2 | exact hm.2.symm | (rcases hm with h' | h' <;> exact h'.2)
  · rcases h.coupon c with ⟨n, rs, hn, -, e₁, -⟩ | ⟨a, b, e₀, -, -⟩
    · exact ⟨true, fun h0 => by simpa [e₁, hn] using congrArg List.length h0⟩
    · exact ⟨false, by simp [e₀]⟩

omit [FrobeniusObj A] in
/-- The points of a diagram in the plane `(y, t)`. -/
def planarTrace (D : Diagram X Y) : Set (ℝ × ℝ) :=
  (⋃ r, (fun s => (D.strand r s).2) '' Icc 0 1) ∪ ⋃ c, (fun q => (D.plaque c q).2) '' unitSquare

omit [FrobeniusObj A] in
/-- The points of a boundary on the bottom or top edge of the plane, in their order. -/
def edgePoints (B : Boundary C) (top : Bool) (i : Fin B.colWord.length) : ℝ × ℝ :=
  ((B.pointList.get (i.cast (by rw [Boundary.colWord, List.length_map]))).1.2, level top)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [FrobeniusObj A] in
/-- The value of a diagram between centred boundaries, between the objects of their words. -/
def planarValue (hθ : TensorCat.IsRibbon θ) (D : Diagram X Y) (hX : X.IsCentred)
    (hY : Y.IsCentred) :
    Autonomous.listObj TangleB.RibbonCat.signedObj X.colWord ⟶
      Autonomous.listObj TangleB.RibbonCat.signedObj Y.colWord :=
  X.evalObjIso.inv ≫ D.presentedVal hθ hX hY ≫ Y.evalObjIso.hom

end DefectTQFT.FrobeniusNetwork

end
