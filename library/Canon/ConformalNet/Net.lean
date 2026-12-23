/-
Nets of von Neumann algebras on intervals.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.ConformalNet.Interval

/-!
# Nets of von Neumann algebras on intervals

An isotonic net assigns a von Neumann algebra to every interval and an injective normal map to
every embedding, a homomorphism when the embedding preserves the orientation and an
antihomomorphism when it reverses it.

## Main definitions

* `ConformalNet.Net`: isotonic nets.
* `ConformalNet.Net.reverse`: the opposite net.
* `ConformalNet.Net.IsIrreducible`: all algebras are factors.
* `ConformalNet.Net.IsDirectSum`: finite direct sums of nets.
-/

open VonNeumannAlgebra

noncomputable section

namespace VonNeumannAlgCat

/-- The elements of a von Neumann algebra. -/
abbrev Elements (M : VonNeumannAlgCat.{0}) : Type := ↥M.alg.toStarSubalgebra

end VonNeumannAlgCat

namespace ConformalNet

/-- The addition of the elements, found once. -/
local instance instElementsAddCommMonoid (M : VonNeumannAlgCat.{0}) :
    AddCommMonoid M.Elements := inferInstance

/-- The scalar multiplication of the elements, found once. -/
local instance instElementsModule (M : VonNeumannAlgCat.{0}) : Module ℂ M.Elements :=
  inferInstance

/-- The product of the elements, found once. -/
local instance instElementsMul (M : VonNeumannAlgCat.{0}) : Mul M.Elements := inferInstance

/-- The unit of the elements, found once. -/
local instance instElementsOne (M : VonNeumannAlgCat.{0}) : One M.Elements := inferInstance

/-- The adjoint of the elements, found once. -/
local instance instElementsStar (M : VonNeumannAlgCat.{0}) : Star M.Elements := inferInstance

/-- An isotonic net: a von Neumann algebra for each interval and, for each embedding, an injective
normal linear map of the algebras that preserves units and adjoints, multiplicative if the
embedding preserves the orientation and antimultiplicative if it reverses it, compatibly with
composition.

See more: bdh-conformal-nets-iv p.7
Convention: the source's isotonic nets (injective maps), all that conformal nets use; Hilbert spaces in universe 0; (anti)homomorphisms are normal, unital, commute with adjoint; antihomomorphisms are complex linear, their composites with the adjoint being the antilinear form sometimes stated. -/
structure Net where
  /-- The algebra of an interval. -/
  alg : Interval → VonNeumannAlgCat.{0}
  /-- The map of an embedding. -/
  map : ∀ {I J : Interval}, Interval.Emb I J → ((alg I).Elements →ₗ[ℂ] (alg J).Elements)
  /-- It preserves the unit. -/
  map_one : ∀ {I J : Interval} (f : Interval.Emb I J), map f 1 = 1
  /-- It commutes with the adjoint. -/
  map_star : ∀ {I J : Interval} (f : Interval.Emb I J) x, map f (star x) = star (map f x)
  /-- An orientation preserving embedding gives a homomorphism. -/
  map_mul : ∀ {I J : Interval} (f : Interval.Emb I J), f.IsPreserving →
    ∀ x y, map f (x * y) = map f x * map f y
  /-- An orientation reversing embedding gives an antihomomorphism. -/
  map_mul_rev : ∀ {I J : Interval} (f : Interval.Emb I J), ¬ f.IsPreserving →
    ∀ x y, map f (x * y) = map f y * map f x
  /-- The maps are normal. -/
  map_normal : ∀ {I J : Interval} (f : Interval.Emb I J),
    IsNormalMap fun x => ((map f x : (alg J).Elements) : (alg J).space →L[ℂ] (alg J).space)
  /-- Isotony: the maps are injective. -/
  map_injective : ∀ {I J : Interval} (f : Interval.Emb I J), Function.Injective (map f)
  /-- The identity embedding gives the identity. -/
  map_id : ∀ (I : Interval) x, map (Interval.Emb.id I) x = x
  /-- Composites go to composites. -/
  map_comp : ∀ {I J K : Interval} (g : Interval.Emb J K) (f : Interval.Emb I J) x,
    map (g.comp f) x = map g (map f x)

namespace Interval.Emb

variable {I J K : Interval}

theorem reverse_id : (Emb.id I).reverse = Emb.id I.reverse :=
  Emb.ext (funext fun x => Subtype.ext (neg_neg (x : ℝ)))

theorem reverse_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).reverse = g.reverse.comp f.reverse := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  simp [comp, reverse]

theorem isPreserving_reverse {f : Emb I J} : f.reverse.IsPreserving ↔ f.IsPreserving := by
  constructor
  · intro h a b hab
    have hab' : (⟨-(b : ℝ), neg_mem_reverse b.2⟩ : I.reverse.carrier) <
        ⟨-(a : ℝ), neg_mem_reverse a.2⟩ :=
      Subtype.mk_lt_mk.2 (neg_lt_neg (show (a : ℝ) < b from hab))
    have := h hab'
    simpa [reverse, ← Subtype.coe_lt_coe] using this
  · intro h a b hab
    have hab' : (⟨-(b : ℝ), neg_mem_of_reverse b.2⟩ : I.carrier) <
        ⟨-(a : ℝ), neg_mem_of_reverse a.2⟩ :=
      Subtype.mk_lt_mk.2 (neg_lt_neg (show (a : ℝ) < b from hab))
    exact Subtype.mk_lt_mk.2 (neg_lt_neg (show ((f _ : J.carrier) : ℝ) < f _ from h hab'))

end Interval.Emb

namespace Net

/-- The opposite net: the value of `A` on the interval with the opposite orientation. The
antiisomorphism of the flip identifies that value with the opposite algebra of `A(I)`.

See more: bdh-conformal-nets-v p.25
Convention: the algebra opposite to `A(I)` is realised as `A` of the reversed interval, so that every algebra is an algebra of operators with its own product. -/
def reverse (A : Net) : Net where
  alg I := A.alg I.reverse
  map f := A.map f.reverse
  map_one f := A.map_one _
  map_star f := A.map_star _
  map_mul f h := A.map_mul _ (Interval.Emb.isPreserving_reverse.2 h)
  map_mul_rev f h := A.map_mul_rev _ (mt Interval.Emb.isPreserving_reverse.1 h)
  map_normal f := A.map_normal _
  map_injective f := A.map_injective _
  map_id I x := by rw [Interval.Emb.reverse_id]; exact A.map_id _ x
  map_comp g f x := by rw [Interval.Emb.reverse_comp]; exact A.map_comp _ _ x

/-- A net is irreducible when every one of its algebras is a factor.

See more: bdh-conformal-nets-iv p.7 -/
def IsIrreducible (A : Net) : Prop := ∀ I, (A.alg I).alg.IsFactor

/-- The net `C` is the direct sum of the finite family `A`: there are projections
`C(I) → Aᵢ(I)` that commute with the maps of all embeddings and identify `C(I)` with the product
of the `Aᵢ(I)`. For a family of one member this says that the two nets are isomorphic.

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-v p.6 -/
def IsDirectSum (C : Net) {n : ℕ} (A : Fin n → Net) : Prop :=
  ∃ π : ∀ i I, (C.alg I).Elements →⋆ₐ[ℂ] ((A i).alg I).Elements,
    (∀ i {I J : Interval} (f : Interval.Emb I J) x, π i J (C.map f x) = (A i).map f (π i I x)) ∧
      ∀ I, Function.Bijective fun (x : (C.alg I).Elements) i => π i I x

end Net

end ConformalNet
