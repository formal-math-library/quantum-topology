/-
Shifting the quantum degree of shifted smoothings.
-/
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.JonesWenzl.AboveShift
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Quantum degree shifts

The functor `O{m} ↦ O{m + s}` commutes with the operations of arc diagrams, adding the shifts of
the holes, and moves the degree parts of Khovanov's field theory.

## Main definitions and results

* `BarNatan.ShiftedDotted.shiftBy`: the functor.
* `BarNatan.ArcDiagram.shiftedDotOpShiftIso`: it commutes out of operations.
* `BarNatan.ShiftedDotted.nonempty_homology_lift_tqftPart_shiftedComplex`: the homology in each
  bidegree of a moved complex.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R]

namespace ShiftedDotted

/-- The morphisms of degree `0` between shifted objects depend on the difference of the shifts. -/
theorem mem_shiftedHom_of_sub_eq {k : ℕ} {M N : Cob3Dotl R k} {m n m' n' : ℤ}
    (h : m - n = m' - n') {f : M ⟶ N} (hf : f ∈ Cob3Dotl.shiftedHom R ⟨M, m⟩ ⟨N, n⟩) :
    f ∈ Cob3Dotl.shiftedHom R ⟨M, m'⟩ ⟨N, n'⟩ := by
  unfold Cob3Dotl.shiftedHom at hf ⊢
  change f ∈ Cob3Dotl.homogeneous R _ _ (m' - n')
  rw [← h]
  exact hf

/-- The cobordisms of a sum of morphisms are the sum of their cobordisms. -/
theorem add_hom {k : ℕ} {X Y : ShiftedDotted R k} (f g : X ⟶ Y) :
    (f + g).hom = (show X.obj.obj ⟶ Y.obj.obj from f.hom) + g.hom :=
  (forget R k).map_add

/-- The cobordisms of a multiple of a morphism are the multiple of its cobordisms. -/
theorem smul_hom {k : ℕ} {X Y : ShiftedDotted R k} (r : R) (f : X ⟶ Y) :
    (r • f).hom = r • (show X.obj.obj ⟶ Y.obj.obj from f.hom) :=
  (forget R k).map_smul r f

variable (R) in
/-- The functor that moves all quantum degree shifts up by `s`. -/
def shiftBy (k : ℕ) (s : ℤ) : ShiftedDotted R k ⥤ ShiftedDotted R k where
  obj X := ⟨⟨X.obj.obj, X.obj.shift + s⟩⟩
  map {X Y} f := homMk R f.hom
    (mem_shiftedHom_of_sub_eq (add_sub_add_right_eq_sub X.obj.shift Y.obj.shift s).symm f.property)
  map_id _ := WideSubcategory.hom_ext _ rfl
  map_comp _ _ := WideSubcategory.hom_ext _ rfl

instance shiftBy_additive (k : ℕ) (s : ℤ) : (shiftBy R k s).Additive where
  map_add {_ _ f g} := WideSubcategory.hom_ext _
    ((add_hom f g).trans (add_hom ((shiftBy R k s).map f) ((shiftBy R k s).map g)).symm)

/-- Two shifted objects with the same smoothing and the same shift are the same. -/
theorem eq_of_obj_eq {k : ℕ} {X Y : ShiftedDotted R k} (hM : X.obj.obj = Y.obj.obj)
    (h : X.obj.shift = Y.obj.shift) : X = Y := by
  obtain ⟨⟨M, m⟩⟩ := X
  obtain ⟨⟨N, n⟩⟩ := Y
  obtain rfl : M = N := hM
  obtain rfl : m = n := h
  rfl

/-- Morphisms with the same underlying cobordisms commute with the identifications. -/
theorem eqToHom_square {k : ℕ} {X X' Y Y' : ShiftedDotted R k} (h : X = X') (h' : Y = Y')
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (hf : HEq f.hom g.hom) :
    f ≫ eqToHom h' = eqToHom h ≫ g := by
  subst h h'
  refine (Category.comp_id f).trans (Eq.trans ?_ (Category.id_comp g).symm)
  exact WideSubcategory.hom_ext _ (eq_of_heq hf)

end ShiftedDotted

namespace ArcDiagram

/-- **Shifts commute out of the operation of an arc diagram**, adding up. -/
def shiftedDotOpShiftIso {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (s : ι → ℤ) :
    Functor.pi (fun i => ShiftedDotted.shiftBy R (ks i) (s i)) ⋙ D.shiftedDotOp hD ≅
      D.shiftedDotOp hD ⋙ ShiftedDotted.shiftBy R k (∑ i, s i) :=
  NatIso.ofComponents
    (fun _ => eqToIso (ShiftedDotted.eq_of_obj_eq rfl Finset.sum_add_distrib))
    fun {_ _} f => by
      simp only [eqToIso.hom]
      exact ShiftedDotted.eqToHom_square _ _ _ _ (HEq.refl (D.dotlMap R hD fun i => (f i).hom))

end ArcDiagram

namespace ShiftedDotted

/-- The morphisms from `∅{j}` to a moved object are those from the object moved back. -/
def tqftPartShiftEquiv (s j : ℤ) (X : ShiftedDotted R 0) :
    (of R (Smoothing.circles 0) j ⟶ (shiftBy R 0 s).obj X) ≃ₗ[R]
      (of R (Smoothing.circles 0) (j - s) ⟶ X) where
  toFun f := homMk R f.hom (mem_shiftedHom_of_sub_eq
    (show j - (X.obj.shift + s) = j - s - X.obj.shift by ring) f.property)
  invFun f := homMk R f.hom (mem_shiftedHom_of_sub_eq
    (show j - s - X.obj.shift = j - (X.obj.shift + s) by ring) f.property)
  map_add' f g := WideSubcategory.hom_ext _ ((add_hom f g).trans
    (add_hom (X := of R (Smoothing.circles 0) (j - s)) (Y := X) (homMk R f.hom _)
      (homMk R g.hom _)).symm)
  map_smul' r f := WideSubcategory.hom_ext _ ((smul_hom r f).trans
    (smul_hom (X := of R (Smoothing.circles 0) (j - s)) (Y := X) r (homMk R f.hom _)).symm)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The degree parts of the field theory at a moved object are those at the object, with the
degree moved back. -/
def tqftPartShiftIso (s j : ℤ) :
    shiftBy R 0 s ⋙ (tqftPart R ⋙ GradedObject.eval j) ≅ (tqftPart R ⋙ GradedObject.eval (j - s)) :=
  NatIso.ofComponents (fun X => (tqftPartShiftEquiv s j X).toModuleIso)
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => WideSubcategory.hom_ext _ rfl)

/-- **The homology of a moved complex in a bidegree** is that of the complex in the bidegree
moved back. -/
theorem nonempty_homology_lift_tqftPart_shiftedComplex (s a j : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ) (i : ℤ) :
    haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    Nonempty ((((Mat_.lift (tqftPart R ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (shiftedComplex (shiftBy R 0 s) a (Or.inl rfl) K)).homology i ≅
      (((Mat_.lift (tqftPart R ⋙ GradedObject.eval (j - s))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        K).homology (i - a)) := by
  have : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  have := additive_mapMat (shiftBy R 0 s)
  exact nonempty_homology_shiftedComplex (shiftBy R 0 s) a (Mat_.lift
      (tqftPart R ⋙ GradedObject.eval j))
    (Mat_.lift (tqftPart R ⋙ GradedObject.eval (j - s)))
    (Mat_.liftUnique (tqftPart R ⋙ GradedObject.eval (j - s)) ((shiftBy R 0 s).mapMat_ ⋙ Mat_.lift
        (tqftPart R ⋙ GradedObject.eval j))
      (NatIso.ofComponents (fun X => Iso.refl _) (fun f => (Category.comp_id _).trans
          (Category.id_comp _).symm) ≪≫
        Functor.isoWhiskerLeft (shiftBy R 0 s) (Mat_.embeddingLiftIso
            (tqftPart R ⋙ GradedObject.eval j)) ≪≫
        tqftPartShiftIso s j)) K i

end ShiftedDotted

end BarNatan

end
