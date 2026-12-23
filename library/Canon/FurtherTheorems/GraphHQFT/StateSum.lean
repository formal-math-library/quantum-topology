/-
State sums of coloured G-graphs.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.FaceLabels
import Canon.FurtherTheorems.GraphHQFT.EnhancedBraiding
import Canon.FurtherTheorems.GraphHQFT.NeutralDimension
import Canon.StateSum.Spherical

/-!
# State sums of coloured `G`-graphs

The faces of a plexus are coloured by simple objects of a graded category. A coloured `G`-graph over
the centre of this category gives colours to the strands and coupons of the plexus, and the sum over
all colourings of the faces is an invariant of the coloured graph.

## Main definitions

* `FurtherTheory.GraphHQFT.sixJ`: the `6j`-symbols.
* `FurtherTheory.GraphHQFT.couponWeight`: the weight of a coupon.
* `FurtherTheory.GraphHQFT.PlexusPresentation.label`: the labels of the faces of a plexus.
* `FurtherTheory.GraphHQFT.PlexusPresentation.FaceColouring`: colourings of the faces.
* `FurtherTheory.GraphHQFT.PlexusPresentation.scalar`: the scalar of a colouring of the faces.
* `FurtherTheory.GraphHQFT.ColouredXGraph.IsStateSum`: the state sum of a coloured `G`-graph.

For presentations in a normal form, in which each half of an arc crosses two edges of the skeleton,
the state sum is also given by a shorter formula:

* `FurtherTheory.GraphHQFT.StateSumPresentation.FaceColouring`
* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum`
* `FurtherTheory.GraphHQFT.ColouredXGraph.stateSum`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Hom

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The `n`-th vector of a basis of the morphisms from `X` to `Y`, zero if there is none. -/
def vec (X Y : C) (n : ℕ) : X ⟶ Y :=
  haveI := IsAdditiveSpherical.finite_hom (k := k) X Y
  if h : n < Module.finrank k (X ⟶ Y) then Module.finBasis k (X ⟶ Y) ⟨n, h⟩ else 0

/-- The `n`-th vector of the basis of the morphisms from `Y` to `X` that is dual to it under the
trace of the composites. -/
def covec (X Y : C) (n : ℕ) : Y ⟶ X :=
  haveI := IsAdditiveSpherical.finite_hom (k := k) X Y
  if h : n < Module.finrank k (X ⟶ Y) then
    StateSum.inverseOrZero (StateSum.tracePairing (StateSum.sphericalTrace k) X Y).flip
      ((Module.finBasis k (X ⟶ Y)).coord ⟨n, h⟩)
  else 0

/-- The **`6j`-symbol** of a tetrahedron `0123`, positive or negative, with the objects `a`, `b`,
`c`, `d`, `e`, `f` on the edges `01`, `02`, `12`, `23`, `13`, `03`: the trace of the composite of
four basis vectors, among which the one on the face opposite to `i` has the number `s i`.

See more: barrett-westbury-pl-invariants p.9
See more: turaev-virelizier-3-dimensional-homotopy p.34
Convention: the values of the source's linear forms at vectors of bases and of their dual bases under the trace pairing; by default zero for numbers beyond the dimension or if this pairing is degenerate. -/
def sixJ (pos : Prop) [Decidable pos] (a b c d e f : C) (s : Fin 4 → ℕ) : k :=
  StateSum.sphericalTrace k f <|
    if pos then vec k f (d ⊗ b) (s 1) ≫ d ◁ vec k b (c ⊗ a) (s 3) ≫ (α_ d c a).inv ≫
      covec k e (d ⊗ c) (s 0) ▷ a ≫ covec k f (e ⊗ a) (s 2)
    else vec k f (e ⊗ a) (s 2) ≫ vec k e (d ⊗ c) (s 0) ▷ a ≫ (α_ d c a).hom ≫
      d ◁ covec k b (c ⊗ a) (s 3) ≫ covec k f (d ⊗ b) (s 1)

variable {A V V' L R : C} (y : L ⟶ V ⊗ R) (L' R' : C) (s : Bool → ℕ)

/-- A strand of colour `V` between faces coloured `L` and `R` passes a switch where the third face,
coloured `A`, is in front of it. The strand goes behind this face by `κ`, and `s true` and `s false`
are the states at the switch to the left and to the right of the strand. -/
def passFront (κ : A ⊗ V ⟶ V' ⊗ A) : L' ⟶ V' ⊗ R' :=
  vec k L' (A ⊗ L) (s true) ≫ A ◁ y ≫ (α_ A V R).inv ≫ κ ▷ R ≫ (α_ V' A R).hom ≫
    V' ◁ covec k R' (A ⊗ R) (s false)

variable (A) in
/-- The strand passes a switch where the third face, coloured `A`, is behind it. -/
def passBack : L' ⟶ V ⊗ R' :=
  vec k L' (L ⊗ A) (s true) ≫ y ▷ A ≫ (α_ V R A).hom ≫ V ◁ covec k R' (R ⊗ A) (s false)

end Hom

section Strand

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- The composite of morphisms `i₀ ⟶ F A₁ ⊗ i₁`, `i₁ ⟶ F A₂ ⊗ i₂`, …. -/
def row {m : ℕ} : ∀ (A : Fin m → D) (i : Fin (m + 1) → C),
    (∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ) → (i 0 ⟶ F.obj (tensorObj A) ⊗ i (Fin.last m)) :=
  m.rec (fun _ i _ => (λ_ (i 0)).inv ≫ ε F ▷ i 0) fun _ f A i x =>
    x 0 ≫ F.obj (A 0) ◁ f (fun l => A l.succ) (fun l => i l.succ) (fun l => x l.succ) ≫
      (α_ _ _ _).inv ≫ μ F _ _ ▷ _

/-- The composite of morphisms …, `F A₂ ⊗ i₂ ⟶ i₁`, `F A₁ ⊗ i₁ ⟶ i₀`. -/
def corow {m : ℕ} : ∀ (A : Fin m → D) (i : Fin (m + 1) → C),
    (∀ l, F.obj (A l) ⊗ i l.succ ⟶ i l.castSucc) → (F.obj (tensorObj A) ⊗ i (Fin.last m) ⟶ i 0) :=
  m.rec (fun _ i _ => η F ▷ i 0 ≫ (λ_ (i 0)).hom) fun _ f A i x =>
    δ F _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
      F.obj (A 0) ◁ f (fun l => A l.succ) (fun l => i l.succ) (fun l => x l.succ) ≫ x 0

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

open scoped Classical in
/-- The **weight of a coupon** with the morphism `f`, where the faces along its bottom and top bases
have the colours `i` and `j`, from left to right, for vectors `x` at its inputs and `y` at its
outputs. It is the trace of their composite, and zero unless `i` and `j` agree to the left and to
the right of the coupon.

See more: turaev-virelizier-3-dimensional-homotopy p.39
See more: turaev-virelizier-3-dimensional-homotopy p.40
Convention: the value of the source's net at the vectors `x` and `y`, by default zero if the outer faces of the two rows differ; the colours of the arcs are objects of a monoidal category `D` over `C`, as the centre is. -/
def couponWeight {m n : ℕ} {A : Fin m → D} {B : Fin n → D} (f : tensorObj A ⟶ tensorObj B)
    (i : Fin (m + 1) → C) (j : Fin (n + 1) → C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) : k :=
  if h : j 0 = i 0 ∧ i (Fin.last m) = j (Fin.last n) then
    StateSum.sphericalTrace k (i 0) <| row F A i x ≫ F.map f ▷ _ ≫ _ ◁ eqToHom h.2 ≫
      corow F B j y ≫ eqToHom h.1
  else 0

variable [RightRigidCategory D] [PivotalCategoryB D]

/-- The strand that starts in the middle of an arc of colour `V` and goes to its end `e`, between
faces coloured `i` and `j`. In the `n`-th state it is a vector of the basis for the end `true`, and
the dual vector, turned, for the other end. -/
def fromMiddle (V : D) (n : ℕ) (i j : C) : ∀ e : Bool, i ⟶ F.obj (signed (e != false) V) ⊗ j
  | true => vec k i (F.obj V ⊗ j) n
  | false => (λ_ i).inv ≫ (ε F ≫ F.map (η_ (Vᘁ : D) ((Vᘁ : D)ᘁ : D) ≫
      (Vᘁ : D) ◁ (PivotalCategoryB.pivotalIso V).inv) ≫ δ F _ _) ▷ i ≫ (α_ _ _ _).hom ≫
        F.obj (Vᘁ : D) ◁ covec k j (F.obj V ⊗ i) n

/-- The evaluation of the colour `U` of an arc whose end `e` is on the top base of a coupon: first
with the sign that it has as an output, then with the opposite sign. -/
def cap (U : D) : ∀ e : Bool, signed (e != true) U ⊗ signed (e != false) U ⟶ 𝟙_ D
  | true => ε_ U (Uᘁ : D)
  | false => (PivotalCategoryB.pivotalIso U).hom ▷ (Uᘁ : D) ≫ ε_ (Uᘁ : D) ((Uᘁ : D)ᘁ : D)

/-- A strand that comes to the top base of a coupon is turned to an output. -/
def asOutput (U : D) (e : Bool) {i j : C} (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) :
    F.obj (signed (e != true) U) ⊗ i ⟶ j :=
  _ ◁ x ≫ (α_ _ _ _).inv ≫ (μ F _ _ ≫ F.map (cap U e) ≫ η F) ▷ j ≫ (λ_ j).hom

end Strand

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace StateSumPresentation

variable {P : GGraph X x} (Q : StateSumPresentation P) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- A **`G`-colouring** of the faces of a plexus.  A face with the label `a` gets one of the `n a`
representatives of the simple objects of degree `a`, given by its number.

See more: turaev-virelizier-3-dimensional-homotopy p.37
Convention: a path from the upper to the lower vertex of an edge crosses the faces in the dual region positively. -/
structure FaceColouring (n : G → ℕ) where
  /-- The simple object on a face. -/
  colour : Q.Face → Σ a, Fin (n a)
  isLabel : ∀ r, Q.IsLabel φ r (colour r).1

variable {Q φ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {n : G → ℕ} (R : ∀ a, Fin (n a) → C)
  (z : Q.FaceColouring φ n)

/-- The object on the edge opposite to the vertex `i` of a triangle seen from one side. -/
def FaceColouring.obj (a : Q.Side) (i : Fin 3) : C :=
  R _ (z.colour (Quot.mk _ (a, i))).2

/-- The objects on the faces to the left and to the right of an arc where it comes to a coupon. -/
def FaceColouring.beside (l : P.graph.Leg) (o : Bool) : C :=
  z.obj R (Q.near l, o) 1

/-- The objects on the faces at a base of a coupon, from left to right. The first one is on the face
to the left of the coupon, or the unit object if the coupon has no arcs. -/
def FaceColouring.around (c : Fin P.graph.coupons) (top : Bool) :
    Fin ((P.graph.legs c top).length + 1) → C :=
  Fin.cons (if h : 0 < (P.graph.legs c false).length then z.beside R ⟨c, false, ⟨0, h⟩⟩ true
    else if h : 0 < (P.graph.legs c true).length then z.beside R ⟨c, true, ⟨0, h⟩⟩ false
    else 𝟙_ C) fun i => z.beside R ⟨c, top, i⟩ top

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] (U : P.graph.Leg → D) (V : Fin P.graph.arcs → D)
  (κ : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)

/-- The weight of the two switches in a strip, for the states `s` of the triangles, `m` of the arcs
in their middles and `o` of the arcs at the coupons. -/
def strip (s : Q.Side → ℕ) (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ) (l : P.graph.Leg) : k :=
  let near o i := z.obj R (Q.near l, o) i
  let far o i := z.obj R (Q.far l, o) i
  let y i : far true i ⟶ _ ⊗ far false i := fromMiddle k F (V l.tip.1) (m l.tip.1) _ _ l.tip.2
  StateSum.sphericalTrace k (z.beside R l true) <| (if Q.rises l then
    passFront k (passBack k (far true 2) (y 0) (far true 1) (far false 1) fun o => s (Q.far l, o))
      (near true 1) (near false 1) (fun o => s (Q.near l, o)) (κ l (near true 0))
    else passBack k (near true 2) (passFront k (y 2) (far true 1) (far false 1)
      (fun o => s (Q.far l, o)) (κ l (far true 0))) (near true 1) (near false 1)
        fun o => s (Q.near l, o)) ≫ covec k _ _ (o l)

variable (Q φ) in
/-- The **state sum** of the plexus `Q` with coloured strands and coupons. The colours are objects
and morphisms of a pivotal category `D` with a functor `F` to `C`: a strand has the colour `U l` at
the coupon and `V r` in the middle of the arc `r`, it goes behind a face coloured `A` by `κ l A`,
and the coupon `c` has the colour `f c`.

It is the sum over the colourings of the faces by representatives `R` of the simple objects.  The
dimensions of their colours are multiplied with the contraction, along all rims, of

* the `6j`-symbols of the tetrahedra, which are dual to the vertices of the skeleton,
* the weights of the switches and of the coupons,

and the sum is divided by `dim C₁` for every ball of the complement of the skeleton.

See more: turaev-virelizier-3-dimensional-homotopy p.38
See more: turaev-virelizier-3-dimensional-homotopy p.39
See more: turaev-virelizier-3-dimensional-homotopy p.40
Convention: colours in any pivotal category `D` over `C` with given `κ`, in the source the centre and its enhanced braiding; the plexuses have no crossings; contractions are sums over dual bases, whose vectors are zero if the trace is degenerate; `0⁻¹ = 0` if `dim C₁ = 0`; a face counts with Euler characteristic one, and a coupon without arcs with its scalar. -/
def stateSum (f : ∀ c : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs c true).get i).2 != true) (U ⟨c, true, i⟩)) : k :=
  (PivotalCategoryB.categoryDim k (R 1))⁻¹ ^ Q.T.numVertices *
    ∑ᶠ z : Q.FaceColouring φ n, (∏ᶠ r, StateSum.sphericalTrace k (R _ (z.colour r).2) (𝟙 _)) *
      ∑ᶠ (s : {s : Q.Side → ℕ // ∀ t ∉ range Q.near ∪ range Q.far, s (t, false) = s (t, true)})
        (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ),
        (∏ t : Q.T.Simplex 3, sixJ k (Q.sign t = -1) (z.obj R (Q.side t 3) 2)
          (z.obj R (Q.side t 3) 1) (z.obj R (Q.side t 3) 0) (z.obj R (Q.side t 0) 0)
          (z.obj R (Q.side t 0) 1) (z.obj R (Q.side t 1) 1) fun i => s.1 (Q.side t i)) *
        (∏ l, strip R z F U V κ s.1 m o l) * ∏ c,
          couponWeight k F (f c) (z.around R c false) (z.around R c true)
            (fun i => vec k _ _ (o ⟨c, false, i⟩))
            fun i => asOutput F _ _ (vec k _ _ (o ⟨c, true, i⟩))

end StateSumPresentation

namespace ColouredXGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredXGraph S φ)
  (Q : StateSumPresentation P.toXGraph) (hS : IsGCentreConstruction γ S)

/-- The colour of an arc along the track of a coupon. -/
def legColour (l : P.graph.Leg) : γ.GCentre :=
  P.colouring.colour (GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2)

variable {P Q} in
open scoped Classical in
/-- The crossing of an arc with a face in front of it, by the isomorphism between its colours along
two tracks and the enhanced braiding. Seen from the middle of the arc, a strand has the colour of
the arc towards the end `true` and the dual colour towards the other end. The face has the degree of
the loop between the tracks, and for other objects `A` the value is zero. -/
def crossing (l : P.graph.Leg) (A : C) :
    A ⊗ (signed (l.tip.2 != false) (P.colouring.colour (Q.track (.inl l.tip.1)))).1 ⟶
      (signed (l.tip.2 != false) (P.legColour Q l)).1 ⊗ A :=
  let γ' := GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2
  let β : P.Detour _ _ := (Q.track (.inl l.tip.1)).trans γ'.symm
  let g := (GGraph.elem φ β)⁻¹
  if h : γ.component g A then
    A ◁ (signedIso (S.action.F g⁻¹) (P.colouring.iso β γ' _ (by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]) _ (inv_inv _).symm) rfl).hom.f ≫
      (hS.enhancedBraiding h _).inv
  else 0

/-- The **state sum** `|M, Ω|` of the coloured `G`-graph `P` over the `G`-centre of a graded
category `C`, with the constructed structure `S`, computed with the plexus `Q` and representatives
`R a` of the simple objects of each degree `a`. At a coupon, it and its arcs have the colours along
the track of the coupon, and in its middle an arc has the colour along its own track. An arc goes
behind a face by the enhanced braiding, which changes its colour to that along the next track.

See more: turaev-virelizier-3-dimensional-homotopy p.36
See more: turaev-virelizier-3-dimensional-homotopy p.37
See more: turaev-virelizier-3-dimensional-homotopy p.40
Convention: the colours of rims are those along tracks, to which the source's images under the action of `G` are isomorphic; by default a crossing with an object of another degree is zero, and the formula is the same for other `R`. -/
def stateSum {n : G → ℕ} (R : ∀ a, Fin (n a) → C) : k :=
  Q.stateSum φ R (Grading.GCentre.forget γ) (P.legColour Q)
    (fun r => P.colouring.colour (Q.track (.inl r))) (crossing hS)
    fun c => P.colouring.hom (Q.track (.inr c))

end ColouredXGraph

variable {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C]

namespace PlexusPresentation

variable {P : GGraph X x} (Q : PlexusPresentation P)

variable (φ) in
/-- The **label** of a face of the plexus: the map sends every path that crosses the face
positively, from one ball to the other, to a loop with this class.

See more: turaev-virelizier-3-dimensional-homotopy p.35
Convention: the face is oriented such that a path from the upper to the lower vertex of the dual edge crosses it positively. -/
def label (r : Q.Face) : G :=
  (existsUnique_isLabel φ r).choose

variable (φ) in
/-- A **`G`-colouring** of the faces of the plexus by simple objects `I`: a face with the label `a`
gets one of the objects `I a`.

See more: turaev-virelizier-3-dimensional-homotopy p.37 -/
def FaceColouring {n : G → ℕ} (I : ∀ a, Fin (n a) → C) : Type _ :=
  {c : Q.Face → C // ∀ r, c r ∈ range (I (Q.label φ r))}

/-- The face on a side of an arc where it comes to a coupon. -/
def beside (l : P.graph.Leg) (o : Bool) : Q.Face :=
  Quot.mk _ (((Q.strip l ⟨0, Q.number_pos l⟩).1, o), 1)

variable {Q} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] (c : Q.Face → C)

/-- The objects on the faces at a base of a coupon, from left to right. The first one is on the face
to the left of the coupon, or the unit object if the coupon has no arcs. -/
def around (d : Fin P.graph.coupons) (top : Bool) :
    Fin ((P.graph.legs d top).length + 1) → C :=
  Fin.cons (if h : 0 < (P.graph.legs d false).length then c (Q.beside ⟨d, false, ⟨0, h⟩⟩ true)
    else if h : 0 < (P.graph.legs d true).length then c (Q.beside ⟨d, true, ⟨0, h⟩⟩ false)
    else 𝟙_ C) fun i => c (Q.beside ⟨d, top, i⟩ top)

variable (k) in
/-- A strand of colour `V` is given between any two faces by `y`, and goes behind a face coloured
`A` by `κ A`, where its colour changes to `U`.  It passes the switches `ts`, behind all faces in
front of it at once.  Further faces coloured `A` are in front of it and `B` behind it. -/
def strand (s : Q.Side → ℕ) {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
    (ts : List (Q.T.Simplex 2 × Bool)) : ∀ A L R B : C, A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B :=
  ts.foldr (fun t f A L R B =>
    let l i := c (Quot.mk _ ((t.1, true), i))
    let r i := c (Quot.mk _ ((t.1, false), i))
    let p := A ◁ vec k L (l 0 ⊗ l 2) (s (t.1, true)) ▷ B
    let q X Y := U ◁ A ◁ covec k R (X ⊗ Y) (s (t.1, false)) ▷ B
    if t.2 then p ⊗≫ f (A ⊗ l 0) (l 2) (r 2) B ⊗≫ q (l 0) (r 2)
    else p ⊗≫ f A (l 0) (r 0) (l 2 ⊗ B) ⊗≫ q (r 0) (l 2))
    fun A L R B => A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 _

variable {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {U : P.graph.Leg → γ.GCentre} {V : Fin P.graph.arcs → γ.GCentre} (g : P.graph.Leg → G)
  (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
    (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))

open scoped Classical in
/-- The **scalar** `|c|` of a colouring `c` of the faces of a plexus whose arcs and coupons are
coloured by the `G`-centre: the contraction, along all rims, of

* the `6j`-symbols of the tetrahedra, which are dual to the vertices of the skeleton, with the
  opposite orientation,
* the weights of the switches: for each half of an arc, the trace of the composite of the vectors at
  its switches,
* the weights of the coupons.

The arcs have the colours `U` at the coupons and `V` in their middles, and the coupons have the
colours `f`.  An arc goes behind the faces in front of it by the enhanced braiding, and `ψ` is the
colour of this crossing, for faces of the degree `g`.

See more: turaev-virelizier-3-dimensional-homotopy p.38
See more: turaev-virelizier-3-dimensional-homotopy p.39
See more: turaev-virelizier-3-dimensional-homotopy p.40
See more: turaev-virelizier-3-dimensional-homotopy p.37
Convention: the colours of rims, crossings and coupons are arguments, for which `IsStateSum` takes those of the graph; contractions are sums over dual bases; a coupon without arcs counts with its scalar, and its face without a hole; by default zero if the trace is degenerate or crossed faces have another degree than `g`. -/
def scalar (f : ∀ d : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩))
    {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (c : Q.FaceColouring φ I) : k :=
  ∑ᶠ (s : {s : Q.Side → ℕ // ∀ t ∉ Q.switches, s (t, false) = s (t, true)})
    (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ),
    (∏ t : Q.T.Simplex 3,
      let ob i j := c.1 (Quot.mk _ (Q.side t i, j))
      sixJ k (Q.sign t = -1) (ob 3 2) (ob 3 1) (ob 3 0) (ob 0 0) (ob 0 1) (ob 1 1)
        fun i => s.1 (Q.side t i)) *
    (∏ l : P.graph.Leg,
      let y L R := fromMiddle k (Grading.GCentre.forget γ) (V l.tip.1) (m l.tip.1) L R l.tip.2
      let κ A := if h : γ.component (g l) A then A ◁ (ψ l).f ≫ (hS.enhancedBraiding h _).inv else 0
      let L := c.1 (Q.beside l true)
      let R := c.1 (Q.beside l false)
      StateSum.sphericalTrace k L <|
        𝟙 L ⊗≫ strand k c.1 s.1 y κ (List.ofFn (Q.strip l)) (𝟙_ C) L R (𝟙_ C) ⊗≫
          covec k L ((signed (l.tip.2 != false) (U l)).1 ⊗ R) (o l)) *
    ∏ d, couponWeight k (Grading.GCentre.forget γ) (f d) (around c.1 d false) (around c.1 d true)
      (fun i => vec k _ _ (o ⟨d, false, i⟩)) fun i => asOutput _ _ _ (vec k _ _ (o ⟨d, true, i⟩))

end PlexusPresentation

namespace ColouredXGraph

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre} (P : ColouredXGraph S φ)
  (Q : PlexusPresentation P.toXGraph) (hS : IsGCentreConstruction γ S)

/-- The colour of an arc along the track of a coupon. -/
def rimColour (l : P.graph.Leg) : γ.GCentre :=
  P.colouring.colour (GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2)

/-- The loop between the tracks of an arc and of a coupon. -/
def between (l : P.graph.Leg) : P.Detour (Q.point (.inl l.tip.1)) (Q.point (.inr l.1)) :=
  (Q.track (.inl l.tip.1)).trans (GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2).symm

/-- The scalar `z` is the **state sum** `|M, Ω|` of the coloured `G`-graph `P` over the `G`-centre
of the spherical `G`-fusion category `C`, computed with the presentation `Q` and representatives
`I a` of the simple objects of each degree `a`: the sum, over the `G`-colourings `c` of the faces,
of the scalars `|c|` times the dimensions of the colours, divided by `dim C₁` for every ball of the
complement of the skeleton.

At a coupon, it and its arcs have the colours along the track of the coupon, and in its middle an
arc has the colour along its own track. An arc goes behind a face by the enhanced braiding, which
changes its colour to that along the next track.

See more: turaev-virelizier-3-dimensional-homotopy p.40
See more: turaev-virelizier-3-dimensional-homotopy p.37
See more: turaev-virelizier-3-dimensional-homotopy p.36
Convention: the colours of rims are those along tracks, to which the source's images under the action of `G` are isomorphic; every face counts with Euler characteristic one. -/
structure IsStateSum {n : G → ℕ} (I : ∀ a, Fin (n a) → C) (z : k) : Prop where
  isGFusion : γ.IsGFusion k
  isPivotalFunctor : IsPivotalFunctor (Grading.GCentre.forget γ)
  isRepresentativeSimples : ∀ a, γ.IsRepresentativeSimples k a (I a)
  neutralDim_ne_zero : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0
  eq_sum : z = (FurtherTheorems.GraphHQFT.neutralDim k γ)⁻¹ ^ Q.T.numVertices *
    ∑ᶠ c : Q.FaceColouring φ I, (∏ᶠ r, StateSum.sphericalTrace k (c.1 r) (𝟙 _)) *
      PlexusPresentation.scalar hS (U := P.rimColour Q)
        (V := fun r => P.colouring.colour (Q.track (.inl r)))
        (fun l => (GGraph.elem φ (P.between Q l))⁻¹)
        (fun l => (signedIso (S.action.F _) (P.colouring.iso (P.between Q l) _ _ (by
          rw [between, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]) _ (inv_inv _).symm) rfl).hom)
        (fun d => P.colouring.hom (Q.track (.inr d))) c

end ColouredXGraph

end FurtherTheory.GraphHQFT
