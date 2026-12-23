/-
A coherent family of collections of little boxes on the chain `0 < 1 < 2`, in every dimension.
-/
import Canon.Lemmas.Burnside.CoherentBoxes

/-!
# Little boxes on the chain `0 < 1 < 2`

Let `F` be a strictly unitary lax 2-functor from the chain `0 < 1 < 2` to the Burnside
category, and choose a collection of `k`-dimensional little boxes for every morphism of the
chain. Taking for `0 < 2` the composite of the collections of `0 < 1` and of `1 < 2`, labelled
through the structure 2-morphism of `F`, gives a coherent family on the sequences of
non-identity morphisms, constant in the parameters. No condition on `k` is needed: the path
from the composite to the collection of `0 < 2` is constant.

## Main definitions

* `Burnside.chainBoxes F e`: the collections of the morphisms, with the composite for `0 < 2`.
* `Burnside.chainFamily F e`: the family on the sequences of non-identity morphisms.

## Main results

* `Burnside.coherent_chainFamily`: the family is coherent.
-/

universe u

open CategoryTheory Bicategory BoxMap

namespace Burnside

variable (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 3)) FiniteSet.{u}) {k : ℕ}
  (e : ∀ ⦃x y : Fin 3⦄ (u : x ⟶ y), Config k (F.map u.toLoc).source)

/-- The collections of little boxes of the morphisms of the chain `0 < 1 < 2`, for a choice `e`
of collections: the chosen collection for every morphism but `0 < 2`, and for `0 < 2` the
composite of the collections of `0 < 1` and of `1 < 2`, labelled through the structure
2-morphism of `F`. -/
noncomputable def chainBoxes ⦃x y : Fin 3⦄ (u : x ⟶ y) : Config k (F.map u.toLoc).source :=
  if h : x.val + 2 = y.val then
    relabel
      (compHom F (homOfLE (Fin.le_def.2 (Nat.le_succ _)) : x ⟶ ⟨x.val + 1, by omega⟩)
        (homOfLE (Fin.le_def.2 (by change x.val + 1 ≤ y.val; omega)) :
          (⟨x.val + 1, by omega⟩ : Fin 3) ⟶ y) u (Subsingleton.elim _ _))
      (boxComp (e (homOfLE (Fin.le_def.2 (by change x.val + 1 ≤ y.val; omega)) :
          (⟨x.val + 1, by omega⟩ : Fin 3) ⟶ y))
        (e (homOfLE (Fin.le_def.2 (Nat.le_succ _)) : x ⟶ ⟨x.val + 1, by omega⟩)))
  else e u

variable {F e}

/-- The collection of a morphism other than `0 < 2` is the chosen one. -/
theorem chainBoxes_of_ne {x y : Fin 3} (u : x ⟶ y) (h : x.val + 2 ≠ y.val) :
    chainBoxes F e u = e u :=
  dif_neg h

/-- The collection of `0 < 2` is the composite of the chosen collections of the two morphisms
of any factorisation, labelled through the structure 2-morphism. -/
theorem chainBoxes_comp {x y z : Fin 3} (f : x ⟶ y) (g : y ⟶ z) (u : x ⟶ z)
    (hxy : x.val + 1 = y.val) (hyz : y.val + 1 = z.val) :
    chainBoxes F e u = relabel (compHom F f g u (Subsingleton.elim _ _))
      (boxComp (e g) (e f)) := by
  have h : x.val + 2 = z.val := by omega
  have key : ∀ (hx : x.val + 1 < 3) (y' : Fin 3) (_ : y' = ⟨x.val + 1, hx⟩) (f : x ⟶ y')
      (g : y' ⟶ z), chainBoxes F e u = relabel (compHom F f g u (Subsingleton.elim _ _))
        (boxComp (e g) (e f)) := by
    rintro hx y' rfl f g
    obtain rfl : f = homOfLE (Fin.le_def.2 (Nat.le_succ _)) := Subsingleton.elim _ _
    obtain rfl : g = homOfLE (Fin.le_def.2 (by change x.val + 1 ≤ z.val; omega)) :=
      Subsingleton.elim _ _
    exact dif_pos h
  exact key (by omega) y (Fin.ext hxy.symm) f g

/-- The collections at two equal morphisms agree, up to the relabelling along the equality. -/
theorem chainBoxes_congr {x y : Fin 3} {u u' : x ⟶ y} (h : u' = u) :
    chainBoxes F e u = relabel (castHom F h) (chainBoxes F e u') := by
  subst h
  rfl

/-- A choice of collections of little boxes for the morphisms does not change along an
equality of morphisms. -/
theorem relabel_castHom_apply {x y : Fin 3} {u u' : x ⟶ y} (h : u = u') :
    relabel (castHom F h) (e u) = e u' := by
  subst h
  rfl

/-- The collection of the sequence of one morphism `f` other than `0 < 2`, labelled by the
correspondence of `f`, is the chosen one. -/
theorem relabel_chainBoxes_toPath {x y : Fin 3} (f : x ⟶ y) (h : x.val + 2 ≠ y.val) :
    relabel (castHom F (composePath_toPath f)) (chainBoxes F e (composePath f.toPath)) = e f := by
  rw [chainBoxes_of_ne _ h]
  exact relabel_castHom_apply _

/-- The collection of the sequence of the one morphism `f ≫ g`, for `f` and `g` the two steps
of the chain, is the composite of the chosen collections of `f` and of `g`, labelled through
the structure 2-morphism. -/
theorem relabel_chainBoxes_toPath_comp {x y z : Fin 3} (f : x ⟶ y) (g : y ⟶ z)
    (hxy : x.val + 1 = y.val) (hyz : y.val + 1 = z.val) :
    relabel (castHom F (composePath_toPath (f ≫ g)))
        (chainBoxes F e (composePath (f ≫ g).toPath)) =
      relabel (F.mapComp f.toLoc g.toLoc) (boxComp (e g) (e f)) := by
  rw [chainBoxes_comp f g _ hxy hyz, relabel_castHom_compHom]
  rfl

variable (F e)

/-- The family of collections of little boxes on the sequences of non-identity morphisms of
the chain `0 < 1 < 2`: the collection of a sequence is that of its composite, at every value of
the parameters. -/
noncomputable def chainFamily : BoxFamily F k 2 :=
  fun _ _ p _ _ => chainBoxes F e (composePath p)

/-- The family of collections of little boxes on the chain `0 < 1 < 2` is coherent. -/
theorem coherent_chainFamily : Coherent F k (chainFamily F e) := by
  refine ⟨fun _ _ _ _ => continuous_const, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · rintro x z P hP t e' ⟨y, p, q, hp, hq, h, -, rfl⟩
    have h₁ := rank_add_length_le_of_strictMono (fun i : Fin 3 => i.val) (fun _ _ h => h) p hp.1
    have h₂ := rank_add_length_le_of_strictMono (fun i : Fin 3 => i.val) (fun _ _ h => h) q hq.1
    have h₃ := hp.2.1
    have h₄ := hq.2.1
    have h₅ := z.isLt
    have hxy : x.val + 1 = y.val := by
      change x.val + p.length ≤ y.val at h₁
      change y.val + q.length ≤ z.val at h₂
      omega
    have hyz : y.val + 1 = z.val := by
      change x.val + p.length ≤ y.val at h₁
      change y.val + q.length ≤ z.val at h₂
      omega
    change chainBoxes F e (composePath P) = relabel _
      (boxComp (chainBoxes F e (composePath q)) (chainBoxes F e (composePath p)))
    rw [chainBoxes_of_ne (composePath p) (by omega), chainBoxes_of_ne (composePath q) (by omega)]
    exact chainBoxes_comp (composePath p) (composePath q) (composePath P) hxy hyz
  · rintro w z' P hP t e' ⟨x, y, z, p, f, g, q, hP', h, -, rfl⟩
    exact chainBoxes_congr _

end Burnside
