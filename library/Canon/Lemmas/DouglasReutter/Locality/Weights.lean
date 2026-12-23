/-
The local weights of the state sum of Douglas and Reutter.
-/
import Canon.DouglasReutter.Invariant

/-!
# The local weights of the state sum

The summand of the state sum is a product of one number for every simplex, formed from labels on
that simplex and its faces.  With one finite type of labels for all dimensions the sum runs over
plain functions on the simplices: a labelling contributes only if the labels of every simplex
fit those of its faces.  The labels come from a finite palette of simple objects and simple
1-morphisms, and a choice says which of them an edge or a triangle may carry: the representatives
may then differ from simplex to simplex, as a change of the order of the vertices needs.

* `DouglasReutter.Locality.Palette`, `DouglasReutter.Locality.Choice`: the representatives.
* `DouglasReutter.Locality.TetLabel`, `DouglasReutter.Locality.PentLabel`: the objects and
  1-morphisms of a state on one tetrahedron and on one 4-simplex.
* `DouglasReutter.Locality.Label`: the labels.
* `DouglasReutter.Locality.weight`: the number of a simplex.
* `DouglasReutter.Locality.sumOver`, `DouglasReutter.Locality.complexSum`: the sum over the
  labellings of a finite set of simplices, and of a complex.
* `DouglasReutter.Locality.IsLocalIdentity`: what a bistellar move needs.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}

/-- A finite supply of simple objects and of simple 1-morphisms between products of two of them
and one of them. -/
structure Palette (M : SemistrictMonoidal B) where
  /-- The objects. -/
  obj : Set B
  /-- The 1-morphisms from `A □ X` to `Y`. -/
  hom (A X Y : B) : Set (M.tensorObj A X ⟶ Y)
  finite_obj : obj.Finite
  finite_hom (A X Y : B) : (hom A X Y).Finite
  isSimple_of_mem {A : B} : A ∈ obj → IsSimple A
  simple_of_mem {A X Y : B} {f : M.tensorObj A X ⟶ Y} : f ∈ hom A X Y → Simple f
  mem_obj_of_mem_hom {A X Y : B} {f : M.tensorObj A X ⟶ Y} :
    f ∈ hom A X Y → A ∈ obj ∧ X ∈ obj ∧ Y ∈ obj

/-- A choice from a palette, for every edge of the objects and for every triangle of the
1-morphisms that it may carry. -/
structure Choice (ω : Palette M) (V : Type*) where
  /-- The objects of an edge. -/
  obj : Finset V → Set B
  /-- The 1-morphisms of a triangle. -/
  hom : Finset V → ∀ A X Y : B, Set (M.tensorObj A X ⟶ Y)
  obj_subset : ∀ e, obj e ⊆ ω.obj
  hom_subset : ∀ t A X Y, hom t A X Y ⊆ ω.hom A X Y

/-- The choice made on the renamed simplices. -/
def Choice.comap {ω : Palette M} {V W : Type*} [DecidableEq W] (R : Choice ω W) (g : V → W) :
    Choice ω V :=
  ⟨fun e => R.obj (e.image g), fun t => R.hom (t.image g), fun _ => R.obj_subset _,
    fun _ => R.hom_subset _⟩

/-- The choice of complete representatives: every simple object is equivalent to exactly one
object of each edge, and for objects of the edges of a triangle `x < y < z` every simple
1-morphism from the product of those of `xy` and `yz` to that of `xz` is isomorphic to exactly
one of the triangle. -/
def Choice.IsComplete {ω : Palette M} {V : Type*} [LinearOrder V] (R : Choice ω V) : Prop :=
  (∀ e : Finset V, e.card = 2 → ∀ A : B, IsSimple A →
      ∃! X : B, X ∈ R.obj e ∧ Nonempty (Bicategory.Equivalence A X)) ∧
    ∀ (x y z : V), x < y → y < z → ∀ A ∈ R.obj {x, y}, ∀ X ∈ R.obj {y, z}, ∀ Y ∈ R.obj {x, z},
      ∀ f : M.tensorObj A X ⟶ Y, Simple f →
        ∃! g : M.tensorObj A X ⟶ Y, g ∈ R.hom {x, y, z} A X Y ∧ Nonempty (f ≅ g)

/-- The simple 1-morphisms of a palette with their objects: the labels of the triangles. -/
abbrev TriLabel (ω : Palette M) : Type _ :=
  Σ A X Y : B, ω.hom A X Y

/-- The objects and the 1-morphisms of a state on a tetrahedron with vertices `0`, …, `3`. -/
structure TetLabel (ω : Palette M) where
  /-- The object on the edge `01`. -/
  o₀₁ : B
  /-- The object on the edge `12`. -/
  o₁₂ : B
  /-- The object on the edge `23`. -/
  o₂₃ : B
  /-- The object on the edge `02`. -/
  o₀₂ : B
  /-- The object on the edge `13`. -/
  o₁₃ : B
  /-- The object on the edge `03`. -/
  o₀₃ : B
  /-- The 1-morphism on the triangle `012`. -/
  t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂
  /-- The 1-morphism on the triangle `023`. -/
  t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃
  /-- The 1-morphism on the triangle `123`. -/
  t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃
  /-- The 1-morphism on the triangle `013`. -/
  t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃

/-- The objects and the 1-morphisms of a state on a 4-simplex with vertices `0`, …, `4`. -/
structure PentLabel (ω : Palette M) where
  /-- The object on the edge `01`. -/
  o₀₁ : B
  /-- The object on the edge `02`. -/
  o₀₂ : B
  /-- The object on the edge `03`. -/
  o₀₃ : B
  /-- The object on the edge `04`. -/
  o₀₄ : B
  /-- The object on the edge `12`. -/
  o₁₂ : B
  /-- The object on the edge `13`. -/
  o₁₃ : B
  /-- The object on the edge `14`. -/
  o₁₄ : B
  /-- The object on the edge `23`. -/
  o₂₃ : B
  /-- The object on the edge `24`. -/
  o₂₄ : B
  /-- The object on the edge `34`. -/
  o₃₄ : B
  /-- The 1-morphism on the triangle `012`. -/
  t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂
  /-- The 1-morphism on the triangle `013`. -/
  t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃
  /-- The 1-morphism on the triangle `014`. -/
  t₀₁₄ : ω.hom o₀₁ o₁₄ o₀₄
  /-- The 1-morphism on the triangle `023`. -/
  t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃
  /-- The 1-morphism on the triangle `024`. -/
  t₀₂₄ : ω.hom o₀₂ o₂₄ o₀₄
  /-- The 1-morphism on the triangle `034`. -/
  t₀₃₄ : ω.hom o₀₃ o₃₄ o₀₄
  /-- The 1-morphism on the triangle `123`. -/
  t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃
  /-- The 1-morphism on the triangle `124`. -/
  t₁₂₄ : ω.hom o₁₂ o₂₄ o₁₄
  /-- The 1-morphism on the triangle `134`. -/
  t₁₃₄ : ω.hom o₁₃ o₃₄ o₁₄
  /-- The 1-morphism on the triangle `234`. -/
  t₂₃₄ : ω.hom o₂₃ o₃₄ o₂₄

variable {ω : Palette M}

/-- The face that omits the vertex `0`. -/
def PentLabel.face₀ (P : PentLabel ω) : TetLabel ω :=
  ⟨P.o₁₂, P.o₂₃, P.o₃₄, P.o₁₃, P.o₂₄, P.o₁₄, P.t₁₂₃, P.t₁₃₄, P.t₂₃₄, P.t₁₂₄⟩

/-- The face that omits the vertex `1`. -/
def PentLabel.face₁ (P : PentLabel ω) : TetLabel ω :=
  ⟨P.o₀₂, P.o₂₃, P.o₃₄, P.o₀₃, P.o₂₄, P.o₀₄, P.t₀₂₃, P.t₀₃₄, P.t₂₃₄, P.t₀₂₄⟩

/-- The face that omits the vertex `2`. -/
def PentLabel.face₂ (P : PentLabel ω) : TetLabel ω :=
  ⟨P.o₀₁, P.o₁₃, P.o₃₄, P.o₀₃, P.o₁₄, P.o₀₄, P.t₀₁₃, P.t₀₃₄, P.t₁₃₄, P.t₀₁₄⟩

/-- The face that omits the vertex `3`. -/
def PentLabel.face₃ (P : PentLabel ω) : TetLabel ω :=
  ⟨P.o₀₁, P.o₁₂, P.o₂₄, P.o₀₂, P.o₁₄, P.o₀₄, P.t₀₁₂, P.t₀₂₄, P.t₁₂₄, P.t₀₁₄⟩

/-- The face that omits the vertex `4`. -/
def PentLabel.face₄ (P : PentLabel ω) : TetLabel ω :=
  ⟨P.o₀₁, P.o₁₂, P.o₂₃, P.o₀₂, P.o₁₃, P.o₀₃, P.t₀₁₂, P.t₀₂₃, P.t₁₂₃, P.t₀₁₃⟩

namespace TetLabel

variable (τ : TetLabel ω)

/-- The 1-morphism `[(012)3]`. -/
abbrev left : M.tensorObj τ.o₀₁ (M.tensorObj τ.o₁₂ τ.o₂₃) ⟶ τ.o₀₃ :=
  assocLeft M τ.t₀₁₂.1 τ.t₀₂₃.1

/-- The 1-morphism `[0(123)]`. -/
abbrev right : M.tensorObj τ.o₀₁ (M.tensorObj τ.o₁₂ τ.o₂₃) ⟶ τ.o₀₃ :=
  assocRight M τ.t₁₂₃.1 τ.t₀₁₃.1

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

include h in
/-- A basis of the positive associator space of the tetrahedron. -/
noncomputable def posBasis :
    Module.Basis (Fin (Module.finrank k (τ.left ⟶ τ.right))) k (τ.left ⟶ τ.right) :=
  have : FiniteDimensional k (τ.left ⟶ τ.right) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  Module.finBasis k _

/-- The family in the negative associator space that is dual to the basis under the trace
pairing. -/
noncomputable def dualFamily (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) :
    τ.right ⟶ τ.left :=
  have := h.isPerfPair_tracePairing S τ.right τ.left
  (h.tracePairing S τ.right τ.left).toPerfPair.symm ((τ.posBasis h).coord i)

end TetLabel

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

variable (ω k) in
/-- The labels of all simplices: a simple object of the palette, a 1-morphism of it, or the
state on a tetrahedron with a basis vector of its positive associator space. -/
abbrev Label : Type _ :=
  ω.obj ⊕ TriLabel ω ⊕ Σ τ : TetLabel ω, Fin (Module.finrank k (τ.left ⟶ τ.right))

/-- The label of a tetrahedron by a state on it and an index. -/
abbrev Label.ofTet (τ : TetLabel ω) (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) : Label ω k :=
  .inr (.inr ⟨τ, i⟩)

/-- The label of a triangle by a 1-morphism of the palette. -/
abbrev Label.ofTri {A X Y : B} (f : ω.hom A X Y) : Label ω k :=
  .inr (.inl ⟨A, X, Y, f⟩)

/-- The label of an edge by an object of the palette is `A`. -/
def IsObj : Label ω k → B → Prop
  | .inl a, A => a.1 = A
  | _, _ => False

/-- The 10j symbol of a state on a 4-simplex on basis and dual vectors of its five faces. -/
noncomputable def pentValue (ε : Bool) (Q : PentLabel ω)
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))) : k :=
  match ε with
  | true => h.endUnitEquiv (S.backTrace (pentagonPos M Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₁₃.1
      Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1 Q.t₀₁₄.1 Q.t₀₂₄.1 Q.t₀₃₄.1
      (M.interchange Q.t₀₁₂.1 Q.t₂₃₄.1).hom
      (Q.face₄.posBasis h c₄) (Q.face₂.posBasis h c₂) (Q.face₀.posBasis h c₀)
      (Q.face₃.dualFamily h S c₃) (Q.face₁.dualFamily h S c₁)))
  | false => h.endUnitEquiv (S.backTrace (pentagonNeg M Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₁₃.1
      Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1 Q.t₀₁₄.1 Q.t₀₂₄.1 Q.t₀₃₄.1
      (M.interchange Q.t₀₁₂.1 Q.t₂₃₄.1).inv
      (Q.face₁.posBasis h c₁) (Q.face₃.posBasis h c₃) (Q.face₀.dualFamily h S c₀)
      (Q.face₂.dualFamily h S c₂) (Q.face₄.dualFamily h S c₄)))

/-- The weight of a vertex. -/
noncomputable def vertexWeight : k :=
  (Bicategory.dim B k)⁻¹

open scoped Classical in
/-- The weight of an edge that may carry the objects in `E`, with the label `l`. -/
noncomputable def edgeWeight (E : Set B) : Label ω k → k
  | .inl a => if a.1 ∈ E then (h.simpleDim S ⟨a.1, ω.isSimple_of_mem a.2⟩)⁻¹ else 0
  | _ => 0

open scoped Classical in
/-- The weight of a triangle `xyz` that may carry the 1-morphisms in `T`, with the label `l`, its
edges `xy`, `yz`, `xz` having the labels `a`, `b`, `c`. -/
noncomputable def triWeight (T : ∀ A X Y : B, Set (M.tensorObj A X ⟶ Y)) (a b c : Label ω k) :
    Label ω k → k
  | .inr (.inl ⟨A, X, Y, f⟩) =>
    if IsObj a A ∧ IsObj b X ∧ IsObj c Y ∧ f.1 ∈ T A X Y then h.dim S f.1 else 0
  | _ => 0

open scoped Classical in
/-- The weight of a tetrahedron with the label `l`: one when the labels `a`, `b`, `c`, `d` of its
triangles `123`, `023`, `013`, `012` are those of the state in `l`, zero otherwise. -/
noncomputable def tetWeight (a b c d : Label ω k) : Label ω k → k
  | .inr (.inr ⟨τ, _⟩) =>
    if a = .ofTri τ.t₁₂₃ ∧ b = .ofTri τ.t₀₂₃ ∧ c = .ofTri τ.t₀₁₃ ∧ d = .ofTri τ.t₀₁₂ then 1 else 0
  | _ => 0

open scoped Classical in
/-- The weight of a 4-simplex with the sign `ε`, the label `f i` being that of the face that
omits its `i`-th vertex. -/
noncomputable def pentWeight (ε : Bool) (f : Fin 5 → Label ω k) : k :=
  if hf : ∃ (Q : PentLabel ω) (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
      (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
      (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
      (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
      (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))),
      f = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃,
        .ofTet Q.face₄ c₄] then
    pentValue h S ε hf.choose hf.choose_spec.choose hf.choose_spec.choose_spec.choose
      hf.choose_spec.choose_spec.choose_spec.choose
      hf.choose_spec.choose_spec.choose_spec.choose_spec.choose
      hf.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  else 0

variable {V : Type*} [LinearOrder V] (R : Choice ω V)

/-- **The weight of a simplex** `s` under the labelling `f`, a 4-simplex having the sign `σ s`
relative to the order of its vertices. -/
noncomputable def weight (σ : Finset V → ℤˣ) (f : Finset V → Label ω k) (s : Finset V) : k :=
  if s.card = 1 then vertexWeight (B := B) (k := k)
  else if s.card = 2 then edgeWeight h S (R.obj s) (f s)
  else if h3 : s.card = 3 then
    let v := s.orderEmbOfFin h3
    triWeight h S (R.hom s) (f {v 0, v 1}) (f {v 1, v 2}) (f {v 0, v 2}) (f s)
  else if h4 : s.card = 4 then
    let v := s.orderEmbOfFin h4
    tetWeight (f (s.erase (v 0))) (f (s.erase (v 1))) (f (s.erase (v 2))) (f (s.erase (v 3))) (f s)
  else if h5 : s.card = 5 then
    pentWeight h S (decide (σ s = 1)) fun i => f (s.erase (s.orderEmbOfFin h5 i))
  else 1

/-- The sum of `F` over the labellings of the simplices in `D`, the others keeping the labels
`f₀`. -/
noncomputable def sumOver {α L R : Type*} [AddCommMonoid R] [DecidableEq α] (D : Finset α)
    (F : (α → L) → R) (f₀ : α → L) : R :=
  ∑ᶠ g : D → L, F fun a => if ha : a ∈ D then g ⟨a, ha⟩ else f₀ a

/-- The simplices that carry labels. -/
def labelled (D : Finset (Finset V)) : Finset (Finset V) :=
  D.filter fun s => 2 ≤ s.card ∧ s.card ≤ 4

/-- **The state sum over a set of simplices** with signs, the labels outside being `f₀`. -/
noncomputable def complexSum (σ : Finset V → ℤˣ) (D : Finset (Finset V))
    (f₀ : Finset V → Label ω k) : k :=
  sumOver (labelled D) (fun f => ∏ s ∈ D, weight h S R σ f s) f₀

/-- The faces at `A` of the complex of the 4-simplices omitting a member of `Q` in the boundary
of the 5-simplex on `A ∪ Q`. -/
def interiorFaces (A Q : Finset V) : Finset (Finset V) :=
  (A ∪ Q).powerset.filter fun s => A ⊆ s ∧ ¬Q ⊆ s

/-- The faces that both halves of the boundary of the 5-simplex on `A ∪ Q` share. -/
def boundaryFaces (A Q : Finset V) : Finset (Finset V) :=
  (A ∪ Q).powerset.filter fun s => ¬A ⊆ s ∧ ¬Q ⊆ s

/-- **The local identity of the move at `A`**, for every complete choice of representatives: for
every labelling that fits on the common boundary, the sums over the two halves of the boundary of
the standard 5-simplex agree, the half at `A` with the signs of that boundary and the other one
with the opposite signs. -/
def IsLocalIdentity (A : Finset (Fin 6)) : Prop :=
  ∀ (ρ : Palette M) (R' : Choice ρ (Fin 6)), R'.IsComplete →
    ∀ f : Finset (Fin 6) → Label ρ k,
    (∀ s ∈ boundaryFaces A Aᶜ, s.card ≤ 4 → weight h S R' 1 f s ≠ 0) →
      complexSum h S R' (fun s : Finset (Fin 6) => ∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ))
          (interiorFaces A Aᶜ) f =
        complexSum h S R' (fun s : Finset (Fin 6) => -∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ))
          (interiorFaces Aᶜ A) f

end DouglasReutter.Locality
