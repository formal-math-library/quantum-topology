import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Evaluation
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.TheoryHomotopy
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CocycleTarget
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.Nerve

/-!
# Maps of framed bordisms to the cocycle groupoids are coboundaries

The nerves of the cocycle groupoids of an abelian group form a connected target, so by the framed
cobordism hypothesis any two field theories with values in it lie in one component.  A homotopy
of theories changes the value at an edge of the classifying diagonal by a coboundary, so the
values of a map of classifying diagonals to this target at the edges are a coboundary.

## Main definitions

* `CobordismGeneral.cocycleTarget Q`: the nerves of the cocycle groupoids.
* `CobordismGeneral.edgeValue s`: the value of an edge of the target at `⟨1⟩`.

## Main results

* `CobordismGeneral.exists_potential`: the values of a map to the target are a coboundary.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace CobordismGeneral

open HigherCat HigherBord NerveFamily

variable {n : ℕ} {Q : Type} [AddCommGroup Q]

/-- The cocycle groupoids as categories. -/
abbrev cocycleCat (Q : Type) [AddCommGroup Q] : SegalGamma ⥤ Cat.{0, 0} :=
  cocycleGamma Q ⋙ Grpd.forgetToCat

/-- The nerves of the cocycle groupoids. -/
abbrev cocycleTarget (Q : Type) [AddCommGroup Q] : SegalGamma ⥤ SSet.{0} :=
  cocycleCat Q ⋙ nerveFunctor

instance (m : SegalGamma) : IsGroupoid ((cocycleCat Q).obj m) :=
  inferInstanceAs (IsGroupoid (CocyclePoint Q m))

/-- The nerves are Kan complexes. -/
theorem kanComplex_cocycleTarget (m : ℕ) : SSet.KanComplex ((cocycleTarget Q).obj m) :=
  kanComplex_nerve_of_groupoid (CocyclePoint Q m)

/-- The target is special. -/
theorem isWeakEquivalence_segal_cocycleTarget (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (cocycleTarget Q).map (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_pi_lift_nerveMap (H := fun _ : Fin m => CocyclePoint Q 1)
    (fun β => CocyclePoint.push (SegalGamma.segalMorphism m β))
    (CocyclePoint.isEquivalence_segal m)

/-- The target is connected. -/
theorem nonempty_edge_cocycleTarget (x y : ((cocycleTarget Q).obj (1 : ℕ)) _⦋0⦌) :
    Nonempty (Edge x y) :=
  ⟨nerve.homEquiv.symm
    (CocyclePoint.existsUnique_hom (nerveEquiv x) (nerveEquiv y) 0).exists.choose⟩

/-- Every object of the constant target is invertible. -/
theorem isInvertibleObj_cocycleTarget (x : ((constTarget 0 (cocycleTarget Q)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constTarget 0 (cocycleTarget Q)) x :=
  ⟨x, ComposableArrows.mk₀ (CocyclePoint.origin Q 2),
    ComposableArrows.mk₀ (CocyclePoint.origin Q 0),
    isEquivalentObj_of_nonempty_edge _ (nonempty_edge_cocycleTarget _ _),
    isEquivalentObj_of_nonempty_edge _ (nonempty_edge_cocycleTarget _ _),
    isEquivalentObj_of_nonempty_edge _ (nonempty_edge_cocycleTarget _ _)⟩

/-- Theories with values in the target lie in one component. -/
theorem π₀_mk_theory_eq
    (Z Z' : (symmMonoidalFun (PBordFrGamma n n) (constTarget n (cocycleTarget Q))).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n)
      (constTarget n (cocycleTarget Q))).core) Z = SSet.π₀.mk Z' :=
  π₀_mk_eq_of_evalPoint n _ kanComplex_cocycleTarget isWeakEquivalence_segal_cocycleTarget
    isInvertibleObj_cocycleTarget (SSet.π₀.sound (nonempty_edge_cocycleTarget _ _).some)

/-- The map of classifying diagonals constant at the zero cocycle. -/
def originMap : bordismDiagonal n ⟶ cocycleTarget Q where
  app m := SSet.const (ComposableArrows.mk₀ (CocyclePoint.origin Q m))
  naturality m m' f := by
    refine (SSet.comp_const _ _).trans ((SSet.const_comp _ _).trans ?_).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ (CocyclePoint.ext rfl))

/-- The value in `Q` of a morphism of cocycles over `⟨1⟩`. -/
abbrev homValue {u v : CocyclePoint Q 1} (e : u ⟶ v) : Q :=
  CocyclePoint.Hom.val e (SegalGamma.segalMorphism 1 0)

/-- Values add along composites. -/
theorem homValue_comp {u v w : CocyclePoint Q 1} (e : u ⟶ v) (e' : v ⟶ w) :
    homValue (e ≫ e') = homValue e + homValue e' :=
  rfl

/-- Morphisms that differ by their endpoints have one value. -/
theorem homValue_heq {u v u' v' : CocyclePoint Q 1} {e : u ⟶ v} {e' : u' ⟶ v'} (hu : u = u')
    (hv : v = v') (h : HEq e e') : homValue e = homValue e' := by
  subst hu hv
  rw [eq_of_heq h]

/-- The value of an edge of the target at `⟨1⟩`. -/
def edgeValue (s : ComposableArrows (CocyclePoint Q 1) 1) : Q :=
  homValue s.hom

/-- The value of the morphism at an edge is that of the image edge. -/
theorem homValue_valueHom {X : SSet.{0}} (f : X ⟶ nerve (CocyclePoint Q 1)) {x y : X _⦋0⦌}
    (e : Edge x y) : homValue (valueHom f e) = edgeValue (f.app _ e.edge) :=
  (homValue_heq (valueObj_src f e) (valueObj_tgt f e) (valueHom_heq f e).symm).symm

/-- **The values of a map of the diagonals to the target at the edges are a coboundary.** -/
theorem exists_potential (β : bordismDiagonal n ⟶ cocycleTarget Q) :
    ∃ c : (bordismDiagonal n).obj (1 : ℕ) _⦋0⦌ → Q, ∀ {x y} (e : Edge x y),
      edgeValue ((β.app (1 : ℕ)).app _ e.edge) + c y = c x := by
  obtain ⟨θ, hθ⟩ := exists_natIso_theoryNerve (P := cocycleCat Q)
    (π₀_mk_theory_eq (diagonalTheory β) (diagonalTheory originMap))
  have h : ∀ (γ : bordismDiagonal n ⟶ cocycleTarget Q) {x y} (e : Edge x y),
      homValue (valueHom (theoryNerve (P := cocycleCat Q) (diagonalTheory γ)
          ((1 : ℕ) : SegalGamma)) e) = edgeValue ((γ.app (1 : ℕ)).app _ e.edge) :=
    fun γ x y e => (homValue_valueHom _ e).trans
      (congrArg (fun f => edgeValue (f.app (op ⦋1⦌) e.edge))
        (theoryNerve_diagonalTheory (P := cocycleCat Q) γ ((1 : ℕ) : SegalGamma)))
  refine ⟨fun x => homValue (θ ((1 : ℕ) : SegalGamma) x), fun {x y} e => ?_⟩
  have key := (homValue_comp _ _).symm.trans ((congrArg (fun g => homValue g)
    (hθ ((1 : ℕ) : SegalGamma) e)).trans (homValue_comp _ _))
  refine (congrArg (· + _) (h β e)).symm.trans (key.trans ?_)
  exact (congrArg (_ + ·) (h originMap e)).trans (add_zero _)

end CobordismGeneral
