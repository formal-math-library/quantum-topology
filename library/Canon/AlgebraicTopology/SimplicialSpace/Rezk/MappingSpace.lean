import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.Subcomplex

/-- The union of the path components of a space `K` lying in a set `S` of components: the simplices
all of whose vertices lie in a component in `S`. For `S = {c}` this is the component `c` itself.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11, unnumbered (after
Corollary 11.5).
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
def ofComponents {K : SSet.{u}} (S : Set (π₀ K)) : K.Subcomplex where
  obj m := {σ | ∀ j : Fin (m.unop.len + 1),
    π₀.mk (K.map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) ∈ S}
  map g σ hσ := by
    intro j
    have h := hσ (g.unop.toOrderHom j)
    rw [← Functor.map_comp_apply]
    exact h

end SSet.Subcomplex

namespace CategoryTheory

namespace SimplicialObject

variable (W : SimplicialObject SSet.{u})

/-- The set `ob W` of objects of `W`: the points (`0`-simplices) of the space `W₀`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.1, unnumbered.
Catalogue: ht-def-objects-of-a-segal-space. -/
def Objects : Type u := (W _⦋0⦌) _⦋0⦌

/-- The mapping space `map_W(x, y) ⊆ W₁`: the fibre of `(d₁, d₀) : W₁ ⟶ W₀ × W₀` over `(x, y)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.1, unnumbered.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.3.1, unnumbered.
Catalogue: ht-def-mapping-space-of-a-segal-space. -/
def mappingSpace (x y : (W _⦋0⦌) _⦋0⦌) : (W _⦋1⦌).Subcomplex :=
  (SSet.Subcomplex.ofSimplex x).preimage (W.δ 1) ⊓ (SSet.Subcomplex.ofSimplex y).preimage (W.δ 0)

/-- The mapping space `map_W(x₀, …, xₙ) ⊆ Wₙ`: the fibre of `(α₀, …, αₙ) : Wₙ ⟶ W₀ⁿ⁺¹` over
`(x₀, …, xₙ)`, where `αᵢ : [0] ⟶ [n]` is the vertex `i`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.1, unnumbered.
Catalogue: ht-def-iterated-mapping-space-of-a-segal-space. -/
def iteratedMappingSpace {n : ℕ} (x : Fin (n + 1) → (W _⦋0⦌) _⦋0⦌) : (W _⦋n⦌).Subcomplex :=
  ⨅ i, (SSet.Subcomplex.ofSimplex (x i)).preimage (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)

/-- The identity `id_x ∈ map_W(x, x)`: the degenerate `1`-simplex `s₀ x` (`d₀ s₀ x = d₁ s₀ x = x`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.1, unnumbered.
Catalogue: ht-def-identity-map-in-a-segal-space. -/
def idPoint (x : (W _⦋0⦌) _⦋0⦌) : (W.mappingSpace x x : SSet.{u}) _⦋0⦌ :=
  ⟨(W.σ 0).app _ x, by
    have h₁ : (W.δ 1).app _ ((W.σ 0).app _ x) = x := (row0.obj W).δ_comp_σ_succ_apply 0 x
    have h₀ : (W.δ 0).app _ ((W.σ 0).app _ x) = x := (row0.obj W).δ_comp_σ_self_apply 0 x
    simp only [mappingSpace, Subfunctor.min_obj, Set.mem_inter_iff, SSet.Subcomplex.preimage_obj,
      Set.mem_preimage, h₁, h₀]
    exact ⟨SSet.Subcomplex.mem_ofSimplex_obj x, SSet.Subcomplex.mem_ofSimplex_obj x⟩⟩

/-- The compositions of `f ∈ map(x, y)` and `g ∈ map(y, z)` with result `h ∈ map(x, z)`: the lifts
`k ∈ map(x, y, z)` of `(g, f)` along `ϕ₂` with `d₁ k = h`, i.e. points `k` of `W₂` with
`d₂ k = f`, `d₀ k = g`, `d₁ k = h`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.3, unnumbered.
Catalogue: ht-def-composition-in-a-segal-space. -/
def Composition {x y z : (W _⦋0⦌) _⦋0⦌} (f : (W.mappingSpace x y : SSet.{u}) _⦋0⦌)
    (g : (W.mappingSpace y z : SSet.{u}) _⦋0⦌) (h : (W.mappingSpace x z : SSet.{u}) _⦋0⦌) :
    Type u :=
  {k : (W _⦋2⦌) _⦋0⦌ // (W.δ 2).app _ k = f.1 ∧ (W.δ 0).app _ k = g.1 ∧ (W.δ 1).app _ k = h.1}

/-- `f ∼ g`: the points `f, g` of `map_W(x, y)` lie in the same path component of
`map_W(x, y)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.3, unnumbered.
Catalogue: ht-def-homotopic-1-morphisms-in-a-segal-space. -/
def MapHomotopic {x y : (W _⦋0⦌) _⦋0⦌} (f g : (W.mappingSpace x y : SSet.{u}) _⦋0⦌) : Prop :=
  SSet.π₀.mk f = SSet.π₀.mk g

/-- `map(x, y)_f`: the path component of `map_W(x, y)` containing `f`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11, unnumbered (after
Corollary 11.5).
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
def mappingSpaceComponent {x y : (W _⦋0⦌) _⦋0⦌} (f : (W.mappingSpace x y : SSet.{u}) _⦋0⦌) :
    (W.mappingSpace x y : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.ofComponents {SSet.π₀.mk f}

/-- `map(x₀, …, xₙ)_{f₁, …, fₙ}`: the components of `map_W(x₀, …, xₙ)` whose points have `i`-th
edge `(i, i + 1)` in the component of `fᵢ₊₁` in `map_W(xᵢ, xᵢ₊₁)`, for every `i`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11, unnumbered (after
Corollary 11.5).
Catalogue: ht-not-component-notation-map-x-y-f-and-map-x0-xk-f1-fk. -/
def iteratedMappingSpaceComponent {n : ℕ} (x : Fin (n + 1) → (W _⦋0⦌) _⦋0⦌)
    (f : ∀ i : Fin n, (W.mappingSpace (x i.castSucc) (x i.succ) : SSet.{u}) _⦋0⦌) :
    (W.iteratedMappingSpace x : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.ofComponents {c | ∃ p, SSet.π₀.mk p = c ∧ ∀ i : Fin n,
    ∃ h : (W.map (SimplexCategory.mkOfSucc i).op).app _ p.1 ∈
      (W.mappingSpace (x i.castSucc) (x i.succ)).obj (op ⦋0⦌), W.MapHomotopic ⟨_, h⟩ (f i)}

/-- `g ∈ map_W(x, y)` is a homotopy equivalence: some composition of some `f ∈ map_W(y, x)` and
`g` is homotopic to `id_y`, and some composition of `g` and some `h ∈ map_W(y, x)` is homotopic
to `id_x` (`[g]` has an inverse on each side in `Ho W`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.5, unnumbered.
Catalogue: ht-def-homotopy-equivalence-in-a-segal-space. -/
def IsHomotopyEquivalence {x y : (W _⦋0⦌) _⦋0⦌} (g : (W.mappingSpace x y : SSet.{u}) _⦋0⦌) :
    Prop :=
  (∃ (f : (W.mappingSpace y x : SSet.{u}) _⦋0⦌) (c : (W.mappingSpace y y : SSet.{u}) _⦋0⦌),
    Nonempty (W.Composition f g c) ∧ W.MapHomotopic c (W.idPoint y)) ∧
  ∃ (h : (W.mappingSpace y x : SSet.{u}) _⦋0⦌) (c : (W.mappingSpace x x : SSet.{u}) _⦋0⦌),
    Nonempty (W.Composition g h c) ∧ W.MapHomotopic c (W.idPoint x)

/-- `W_hoequiv ⊆ W₁`: the union of the path components of `W₁` all of whose points `p` are
homotopy equivalences in `map_W(d₁ p, d₀ p)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.7, unnumbered.
Catalogue: ht-def-space-of-homotopy-equivalences. -/
def hoEquivSpace : (W _⦋1⦌).Subcomplex :=
  SSet.Subcomplex.ofComponents {c | ∀ p : (W _⦋1⦌) _⦋0⦌, SSet.π₀.mk p = c →
    ∃ h : p ∈ (W.mappingSpace ((W.δ 1).app _ p) ((W.δ 0).app _ p)).obj (op ⦋0⦌),
      W.IsHomotopyEquivalence ⟨p, h⟩}

/-- `hoequiv(x, y) ⊆ map_W(x, y)`: the union of the components containing a homotopy equivalence.
See more: Rezk, A model for the homotopy theory of homotopy theory, §6, unnumbered (diagram (6.3)).
Catalogue: ht-def-subspace-of-homotopy-equivalences-between-two-fixed-objects. -/
def hoEquivMappingSpace (x y : (W _⦋0⦌) _⦋0⦌) : (W.mappingSpace x y : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.ofComponents {c | ∃ g, SSet.π₀.mk g = c ∧ W.IsHomotopyEquivalence g}

/-- `ob W/∼`: the objects of `W` modulo the equivalence relation generated by `x ∼ y` when some
`g ∈ map_W(x, y)` is a homotopy equivalence (the isomorphism classes of `Ho W`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §6, unnumbered (preceding
Corollary 6.5).
Catalogue: ht-def-set-of-isomorphism-classes-of-objects. -/
def IsoClasses : Type u :=
  Quot fun x y : (W _⦋0⦌) _⦋0⦌ => ∃ g : (W.mappingSpace x y : SSet.{u}) _⦋0⦌,
    W.IsHomotopyEquivalence g

end SimplicialObject

/-- The discrete nerve `discnerve C = N(C, C₀)`: its space in degree `n` is the discrete space
on the set `(nerve C)ₙ` of strings of `n` composable arrows of `C`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.4, unnumbered.
Catalogue: ht-con-discrete-nerve. -/
def discreteNerve : Cat.{u, u} ⥤ SimplicialObject SSet.{u} :=
  nerveFunctor ⋙ SSet.discreteSpace

end CategoryTheory
