import Canon.DerivedGeometry.AffineMorphism
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus

/-!
# Left fibrations with an initial vertex over an initial one

A left fibration with a strongly initial vertex over a strongly initial vertex has contractible
fibres.  The fibre of the identity at a point is the slice under it, so it has an initial point.

## Main results

* `InfinityCat.trivialFibrations_of_isStronglyInitial`
* `DerivedGeometry.exists_isStronglyInitial_pointFibreProduct_id`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat underObjects

noncomputable section

namespace InfinityCat

/-- A left fibration that carries a strongly initial vertex to a strongly initial vertex is a
trivial fibration. -/
theorem trivialFibrations_of_isStronglyInitial {E B : SSet.{u}} {p : E ⟶ B}
    (hp : leftFibrations p) {e : E _⦋0⦌} (he : IsStronglyInitial e)
    (hb : IsStronglyInitial (p.app _ e)) : trivialFibrations p := by
  let T := toBaseObjects p (𝟙 B) e
  let t : underObjects (pullback.fst p (𝟙 B)) e ⟶ E := base _ _ ≫ pullback.fst p (𝟙 B)
  have ht : trivialFibrations t := (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
    (trivialFibrations_base_along _ he) (MorphismProperty.rlp_of_isIso _ _)
  have htp : t ≫ p = T ≫ base (𝟙 B) (p.app _ e) := by
    rw [Category.assoc, pullback.condition, Category.comp_id]
    exact (underObjects.mk_base _ _ _ _).symm
  have htot : trivialFibrations (t ≫ p) := htp ▸ (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
    (trivialFibrations_toBaseObjects hp _ e) (trivialFibrations_base_along _ hb)
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations ht
  intro Y Z i hi
  refine ⟨fun {f g} sq => ?_⟩
  have := htot i hi
  have sq' : CommSq (f ≫ σ) i (t ≫ p) g := ⟨by
    rw [Category.assoc, reassoc_of% hσ, sq.w]⟩
  exact ⟨⟨⟨sq'.lift ≫ t, by rw [← Category.assoc, sq'.fac_left, Category.assoc, hσ,
    Category.comp_id], by rw [Category.assoc, sq'.fac_right]⟩⟩⟩

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The fibre of the identity at a point has an initial point, over the algebra of the point. -/
theorem exists_isStronglyInitial_pointFibreProduct_id {W : Over (animatedAlgebras k)}
    (hW : leftFibrations W.hom) (b : W.left _⦋0⦌) :
    ∃ x : (pointFibreProduct (𝟙 W.left) b : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial x ∧
      ((pointFibreProduct (𝟙 W.left) b).ι ≫ fst _ _ ≫ W.hom).app _ x = W.hom.app _ b := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration W.hom := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let π := altSlice.forget (SSet.const b : Δ[0] ⟶ W.left)
  have hsq := isPullback_fibreProduct (𝟙 W.left) π
  have : IsIso ((pointFibreProduct (𝟙 W.left) b).ι ≫ snd _ _) := hsq.isIso_snd_of_isIso
  let e := (pointFibreProduct (𝟙 W.left) b).ι ≫ snd _ _
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex b
  have hes : e.app _ ((inv e).app _ s) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) _) s
  refine ⟨(inv e).app _ s, (isStronglyInitial_app_iff_of_isIso (inv e) s).2 hs, ?_⟩
  refine congrArg (W.hom.app _) ?_
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w _) _).trans ?_)
  exact (congrArg (π.app _) hes).trans hsy

end DerivedGeometry

end
