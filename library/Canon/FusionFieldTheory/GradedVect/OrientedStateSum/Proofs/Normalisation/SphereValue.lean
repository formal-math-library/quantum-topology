/-
The value of the sphere: the label of the unit followed by its right adjoint.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.UnitSimple
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularCap
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.VecFinrank

/-!
# The label of the unit followed by its right adjoint

Over a separable product with scalar simples the label `s` of the unit of an adjunction with the
evaluation of `C` has a simple value at the unit, so, over an algebraically closed field, its
endomorphisms there are a line.  A right adjoint `t` of `s` carries that value to a vector space
that injects into this line and is not zero: the composite `s ≫ t` has one-dimensional value and
is the identity.

## Main results

* `FusionFieldTheory.Normalisation.finrank_comp_rightAdjoint`: from a simple value.
* `FusionFieldTheory.Normalisation.finrank_comp_unit_label_rightAdjoint`: at the label of the unit.
* `FusionFieldTheory.Normalisation.nonempty_comp_unit_label_rightAdjoint_iso`: the identity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Normalisation

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k]

/-- Transposing along an adjunction of bimodule functors is injective. -/
theorem transpose_injective {A B : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k A B}
    {f : M ⟶ N} {g : N ⟶ M} (a : Bicategory.Adjunction f g) {m : M.carrier} {n : N.carrier}
    {x y : m ⟶ g.toFunctor.obj n}
    (h : f.toFunctor.map x ≫ a.counit.1.app n = f.toFunctor.map y ≫ a.counit.1.app n) :
    x = y := by
  have key : ∀ z : m ⟶ g.toFunctor.obj n,
      a.unit.1.app m ≫ g.toFunctor.map (f.toFunctor.map z ≫ a.counit.1.app n) = z := fun z => by
    have hn : a.unit.1.app m ≫ g.toFunctor.map (f.toFunctor.map z) =
        z ≫ a.unit.1.app (g.toFunctor.obj n) := (a.unit.1.naturality z).symm
    exact (congrArg (a.unit.1.app m ≫ ·) (g.toFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
        ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
          (adjunction_right_triangle_app a n)).trans (Category.comp_id z)))))
  rw [← key x, h, key y]

/-- A vector space `V` is a line if a linear functor `S` with simple value at the unit has a
morphism `S V ⟶ S 𝟙` that splits the image of a vector and separates the images of vectors. -/
theorem finrank_eq_one_of_transpose [IsAlgClosed k] {D : Type*} [Category D] [Preadditive D]
    [Linear k D] [HasKernels D] (S : FGModuleCat.{0} k ⥤ D) (_ : S.Additive)
    (_ : Functor.Linear k S) (_ : Simple (S.obj (𝟙_ (FGModuleCat.{0} k))))
    (_ : ∀ X Y : D, Module.Finite k (X ⟶ Y)) {V : FGModuleCat.{0} k}
    (u : 𝟙_ (FGModuleCat.{0} k) ⟶ V) (e : S.obj V ⟶ S.obj (𝟙_ (FGModuleCat.{0} k)))
    (hu : S.map u ≫ e = 𝟙 _)
    (he : ∀ f g : 𝟙_ (FGModuleCat.{0} k) ⟶ V, S.map f ≫ e = S.map g ≫ e → f = g) :
    finrank k V = 1 := by
  let vec : V →ₗ[k] (𝟙_ (FGModuleCat.{0} k) ⟶ V) :=
    { toFun := fun v => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
      map_add' := fun v w => FGModuleCat.hom_ext (LinearMap.ext_ring (by
        change (1 : k) • (v + w) = (1 : k) • v + (1 : k) • w; exact smul_add _ _ _))
      map_smul' := fun c v => FGModuleCat.hom_ext (LinearMap.ext_ring (by
        change (1 : k) • c • v = c • (1 : k) • v; exact smul_comm _ _ _)) }
  let Φ : V →ₗ[k] (S.obj (𝟙_ (FGModuleCat.{0} k)) ⟶ S.obj (𝟙_ (FGModuleCat.{0} k))) :=
    { toFun := fun v => S.map (vec v) ≫ e
      map_add' := fun v w => by rw [map_add, Functor.map_add, Preadditive.add_comp]
      map_smul' := fun c v => by
        rw [map_smul, Functor.map_smul, Linear.smul_comp, RingHom.id_apply] }
  have hinj : Function.Injective Φ := fun v w h => by
    have := LinearMap.congr_fun (congrArg (fun g => g.hom.hom) (he _ _ h)) (1 : k)
    change (1 : k) • v = (1 : k) • w at this
    simpa using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_endomorphism_simple_eq_one k] at hle
  have hne : finrank k V ≠ 0 := fun h0 => by
    rw [((fgModuleCat_isZero_iff_finrank V).2 h0).eq_of_tgt u 0, Functor.map_zero, zero_comp] at hu
    exact Simple.not_isZero _ ((IsZero.iff_id_eq_zero _).2 hu.symm)
  omega

/-- **A simple value and a right adjoint.** A functor out of the vector spaces with simple value
at the unit, followed by a right adjoint, has one-dimensional value at the unit. -/
theorem finrank_comp_rightAdjoint [IsAlgClosed k] {Q : FinBimodCat k (vect k) (vect k)}
    {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (a : Bicategory.Adjunction s t)
    [Simple (s.toFunctor.obj (𝟙_ (vect k).carrier))] :
    finrank k ((show FGModuleCat.{0} k from
      (s ≫ t).toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) = 1 := by
  let o : FGModuleCat.{0} k := 𝟙_ (FGModuleCat.{0} k)
  let X : Q.carrier := s.toFunctor.obj o
  have hX : Simple X := ‹_›
  have : HasKernels Q.carrier :=
    let _ := IsLocallyFinite.toAbelian k Q.carrier
    inferInstance
  exact finrank_eq_one_of_transpose (k := k) s.toFunctor s.isRightExactLinear.1
    s.isRightExactLinear.2.1 hX (IsLocallyFinite.finite_hom (k := k))
    (V := t.toFunctor.obj X) (a.unit.1.app o) (a.counit.1.app X)
    (adjunction_left_triangle_app a o) fun f g h => transpose_injective a h

variable [IsAlgClosed k] {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
  [Simple (𝟙_ C.carrier)] [IsSemisimple C.carrier]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (hE : IsSeparable k E.carrier)
  (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q)
  {s : regular (vect k) ⟶ Q} (hs' : R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom)
  {t : Q ⟶ regular (vect k)} (a : Bicategory.Adjunction s t)

include hE hs hC adj hs' a in
/-- **The label of the unit and its right adjoint**: the composite has one-dimensional value. -/
theorem finrank_comp_unit_label_rightAdjoint :
    finrank k ((show FGModuleCat.{0} k from
      (s ≫ t).toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) = 1 := by
  have := Boundary.isSemisimple_composite_evaluation P R adj hE hs hC cQ
  have := Boundary.simple_unit_adjunction P R adj cQ s hs'
  exact finrank_comp_rightAdjoint a

include hE hs hC adj hs' a in
/-- **The label of the unit followed by its right adjoint is the identity.** -/
theorem nonempty_comp_unit_label_rightAdjoint_iso : Nonempty (s ≫ t ≅ 𝟙 (regular (vect k))) :=
  Boundary.nonempty_iso_id_of_finrank _
    (finrank_comp_unit_label_rightAdjoint P R hE hs hC adj cQ hs' a)

end FusionFieldTheory.Normalisation
