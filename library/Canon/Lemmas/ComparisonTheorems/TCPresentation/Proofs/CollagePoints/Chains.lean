/-
The points of a collage over the chains of its indices.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Basic

/-!
# Points of a collage over chains

The objects of the simplex category over `[N]` are the chains of elements of `[N]`.  The points of a
collage on `[N]` over a chain are restricted along the maps of chains, which gives a diagram of
categories on the nerve of the opposite of the category of chains.

## Main definitions

* `ComparisonTheorems.TCPresentation.chain`, `chainMap`: the chains and their maps that the vertices and
  edges of the nerve are.
* `ComparisonTheorems.TCPresentation.chainVertex`, `chainEdge`, `chainTriangle`: the vertices, edges and
  triangles of the nerve that chains, their restrictions and the composites of these are.
* `ComparisonTheorems.TCPresentation.restrictTo`: the restriction of points from a family of indices to
  another one.
* `ComparisonTheorems.TCPresentation.pointDiagram B`: the diagram of the categories of points.
-/

universe u w

open CategoryTheory Simplicial SSet Opposite Canon InfinityCat

namespace ComparisonTheorems.TCPresentation

section

variable {k : Type w} [Field k] {P Q R S : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder S] (B : Collage k P)

/-- The restriction of the points of a collage over a family `x` of indices along a monotone map
`t`, to the points over the family `x ∘ t`. -/
def restrictTo {x : Q →o P} {y : R →o P} (t : R →o Q) (h : x.comp t = y) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B.restrict y) :=
  h ▸ restrictPoints (B.restrict x) t

/-- The restriction along a composite is the composite of the restrictions. -/
theorem restrictTo_comp {x : Q →o P} {y : R →o P} {z : S →o P} {t : R →o Q} (h : x.comp t = y)
    {v : S →o R} (h' : y.comp v = z) {u : S →o Q} (e : t.comp v = u) (h'' : x.comp u = z) :
    restrictTo B t h ⋙ restrictTo B v h' = restrictTo B u h'' := by
  subst h h' e
  rfl

end

section Chains

variable {N : ℕ}

/-- The nerve of the opposite of the category of chains of elements of `[N]`. -/
abbrev chainShape (N : ℕ) : SSet.{u} :=
  NDelta.over.{u} fun _ : Fin 1 => ⦋N⦌

/-- The number of steps of a chain. -/
def chainLength (s : (chainShape.{u} N) _⦋0⦌) : ℕ :=
  ((nerveEquiv s).unop.left.shape 0).len

/-- The chain of elements of `[N]` that a vertex of the nerve is. -/
def chain (s : (chainShape.{u} N) _⦋0⦌) : Fin (chainLength s + 1) →o Fin (N + 1) :=
  ((nerveEquiv s).unop.hom 0).toOrderHom

section

variable {s s' s'' : (chainShape.{u} N) _⦋0⦌}

/-- The monotone map, from the positions in the second chain to those in the first one, that an edge
of the nerve is. -/
def chainMap (e : Edge s s') : Fin (chainLength s' + 1) →o Fin (chainLength s + 1) :=
  ((nerve.homEquiv e).unop.left 0).toOrderHom

/-- An edge of the nerve restricts the first chain to the second one. -/
theorem chain_comp (e : Edge s s') : (chain s).comp (chainMap e) = chain s' :=
  congrArg (fun f : (nerveEquiv s').unop.left ⟶ DeltaN.of (fun _ => ⦋N⦌) => (f 0).toOrderHom)
    (Over.w (nerve.homEquiv e).unop)

/-- A triangle of the nerve is a composite of maps of chains. -/
theorem chainMap_comp {e : Edge s s'} {f : Edge s' s''} {g : Edge s s''}
    (t : Edge.CompStruct e f g) : (chainMap e).comp (chainMap f) = chainMap g :=
  congrArg (fun f : nerveEquiv s ⟶ nerveEquiv s'' => (f.unop.left 0).toOrderHom)
    (nerve.homEquiv_comp t)

end

section

variable {r q s : ℕ}

/-- A chain as an object over `[N]`. -/
abbrev chainOver (x : Fin (r + 1) →o Fin (N + 1)) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋N⦌) :=
  Over.mk (Y := DeltaN.of fun _ => ⦋r⦌) fun _ => SimplexCategory.Hom.mk x

/-- The map to a chain from its restriction along a monotone map. -/
abbrev chainOverMap (x : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1)) :
    chainOver.{u} (x.comp t) ⟶ chainOver x :=
  Over.homMk (fun _ => SimplexCategory.Hom.mk t) rfl

/-- The vertex of the nerve that a chain is. -/
def chainVertex (x : Fin (r + 1) →o Fin (N + 1)) : (chainShape.{u} N) _⦋0⦌ :=
  nerveEquiv.symm (op (chainOver x))

/-- The edge of the nerve from a chain to its restriction along a monotone map. -/
def chainEdge (x : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1)) :
    Edge (chainVertex.{u} x) (chainVertex (x.comp t)) :=
  nerve.edgeMk (chainOverMap x t).op

/-- The triangle of the nerve that two successive restrictions of a chain are. -/
noncomputable def chainTriangle (x : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1))
    (v : Fin (s + 1) →o Fin (q + 1)) :
    Edge.CompStruct (chainEdge.{u} x t) (chainEdge (x.comp t) v) (chainEdge x (t.comp v)) :=
  ((nerve.nonempty_compStruct_iff (chainOverMap x t).op (chainOverMap (x.comp t) v).op
    (chainOverMap x (t.comp v)).op).2 rfl).some

/-- Every vertex of the nerve is a chain. -/
theorem exists_chainVertex_eq (s : (chainShape.{u} N) _⦋0⦌) :
    ∃ (r : ℕ) (x : Fin (r + 1) →o Fin (N + 1)), chainVertex x = s := by
  obtain ⟨⟨⟨⟨a⟩, b, f⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = fun _ => ⦋n⦌ := ⟨(a 0).len, funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl⟩
  refine ⟨n, (f 0).toOrderHom, congrArg (fun g => nerveEquiv.symm (op (Over.mk
    (Y := DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌) g))) (funext fun i => ?_)⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Every edge of the nerve is a restriction of a chain. -/
theorem exists_chainEdge_eq {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    (e : Edge (chainVertex.{u} x) (chainVertex y)) :
    ∃ (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y), e = h ▸ chainEdge x t := by
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨t, ht, rfl⟩ : ∃ (t : DeltaN.of.{u} (fun _ : Fin 1 => ⦋q⦌) ⟶ DeltaN.of fun _ => ⦋r⦌)
      (ht : t ≫ (chainOver x).hom = (chainOver y).hom), f = Quiver.Hom.op (Over.homMk t ht) :=
    ⟨f.unop.left, Over.w f.unop, rfl⟩
  obtain rfl : x.comp (t 0).toOrderHom = y := congrArg
    (fun g : DeltaN.of.{u} (fun _ : Fin 1 => ⦋q⦌) ⟶ DeltaN.of (fun _ => ⦋N⦌) =>
      (g 0).toOrderHom) ht
  refine ⟨(t 0).toOrderHom, rfl, congrArg (fun g => nerve.edgeMk (Quiver.Hom.op g))
    (Over.OverMorphism.ext (funext fun i => ?_))⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

end

end Chains

/-- The diagram of the categories of points of a collage on `[N]` over the chains of elements of
`[N]`, with the restrictions along maps of chains. -/
def pointDiagram {k : Type w} [Field k] {N : ℕ} (B : Collage k (Fin (N + 1))) :
    CatDiagram.{u, w, w} (chainShape N) where
  obj s := CollagePoint (B.restrict (chain s))
  map e := restrictTo B (chainMap e) (chain_comp e)
  comp {_ _ _ e f g} t :=
    eqToIso (restrictTo_comp B (chain_comp e) (chain_comp f) (chainMap_comp t) (chain_comp g))

end ComparisonTheorems.TCPresentation
