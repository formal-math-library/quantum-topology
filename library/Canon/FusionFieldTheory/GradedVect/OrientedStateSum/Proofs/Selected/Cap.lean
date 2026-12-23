/-
The selected cap at the regular boundary as one bundle of data.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularSelectedCap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Halves

/-!
# The cap at the regular boundary as data

The squares at the regular boundaries of `Vec_G^ω` in a reading with labelled pairs of products,
the tensor products at which they are taken, the translations of the two factors of their middle
and the two properties which select: the zigzag is the identity and every cap of non-zero value at
the circle closes it.

## Main results

* `FusionFieldTheory.Boundary.RegularCap`: the cap with its tensor products.
* `FusionFieldTheory.Boundary.exists_regularCap`: **the cap exists.**
* `FusionFieldTheory.Boundary.RegularCap.exists_halves`: its circle is cut in halves.
-/

open CategoryTheory Simplicial HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open CobordismLow.Local (model)
open CobordismLow.Slices (HasAdjointElbows)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

variable {C₀ D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model D₀))}
  {k : Type} [Field k] (R : TCReading k (LabelBicat hM oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  (c : FinBimodCat k (vect k) E) (o : LabelBicat hM noLabel)

/-- A cap at the regular boundaries: points equivalent to those of the reading, tensor products
with the unit and of the two factors, the regular boundaries with the translations of their
product, and squares at them with identity zigzag which every cap of non-zero value closes. -/
structure RegularCap where
  /-- The points. -/
  x : FinTensorCat.{0, 0, 1} k → LabelBicat hM oneLabel
  /-- They are the points of the reading. -/
  e : ∀ D : FinTensorCat.{0, 0, 1} k, Bicategory.Equivalence (R.pt D) (x D)
  /-- Products with the unit. -/
  ux : ∀ D, TensorObj hM (x D) (x (vect k)) (x D)
  /-- The triple of units. -/
  zu : TripleObj hM (x (vect k)) (x (vect k)) (x (vect k))
  /-- The triple product. -/
  t : LabelBicat hM oneLabel
  /-- The product of the two factors. -/
  wm : TensorObj hM (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop) (x E)
  /-- The product of the pair and the first factor. -/
  wt : TensorObj hM (x E) (x (VecG.finTensorCat k ω)) t
  /-- The product of the first factor and the pair. -/
  wt' : TensorObj hM (x (VecG.finTensorCat k ω)) (x E) t
  /-- The triple of factors. -/
  zt : TripleObj hM (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop)
    (x (VecG.finTensorCat k ω))
  units : TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k))
  factors : TripleObj.Bracketing zt wm wt wm.swap wt'
  unit_obj : (labelMap hM (SegalGamma.unitHom oneLabel)).obj o = x (vect k)
  unit_pair : (labelMap hM (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair
  unit_triple : (labelMap hM (SegalGamma.unitHom threeLabel)).obj o = zu.triple
  ends : ∀ D, (labelMap hM (gammaToZero 1)).obj (x D) = o ∧
    (labelMap hM inlLabel).obj (x D) = (ux D).pair ∧
    (labelMap hM inrLabel).obj (x D) = (ux D).swap.pair
  /-- The left unit law. -/
  hl : TensorObj.tensorAt (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
    ((Functor.const (x (vect k) ⟶ x (VecG.finTensorCat k ω))).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _
  hl_eq : hl = TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
    ((ends _).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o unit_pair)))
    (ends _).2.2 (ends _).1 (ends _).1 unit_obj
  /-- The right unit law. -/
  hr : TensorObj.tensorAt (ux (vect k)) (ux (VecG.finTensorCat k ω))
    (𝟭 (x (vect k) ⟶ x (VecG.finTensorCat k ω))) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _
  hr_eq : hr = TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω)) (ends _).2.1
    (ends _).2.1 (ends _).1 (ends _).1 unit_obj
  /-- The exchange of the factors. -/
  κ : TensorObj.tensor (ux (vect k)) wm.swap ≅
    (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
      TensorObj.tensor (ux (vect k)) wm
  κ_eq : κ = exchangeIso (swap_eq_self (ux (vect k)) o unit_pair) rfl
  /-- The regular boundary of the first factor. -/
  u : x (vect k) ⟶ x (VecG.finTensorCat k ω)
  u_eq : u = (R.conj e).one (vectRegular (VecG.finTensorCat k ω))
  /-- The regular boundary of the second factor. -/
  v : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop
  v_eq : v = (R.conj e).one (vectRegular (VecG.finTensorCat k ω).mop)
  /-- The product of the boundaries is regular, in a way carrying the first translations. -/
  ju : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≅ (R.conj e).one (vectRegular E)
  ju_translation : ∀ (f : vectRegular (VecG.finTensorCat k ω) ⟶
      vectRegular (VecG.finTensorCat k ω)) (a : (VecG.finTensorCat k ω).carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).carrier) ≅ a) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (eqToHom u_eq ≫
            (R.conj e).two f ≫ eqToHom u_eq.symm) (𝟙 v)) ≫ ju.hom =
          ju.hom ≫ (R.conj e).two h ∧
        Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
          P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _))
  /-- The product of the boundaries is regular, in a way carrying the second translations. -/
  jv : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≅ (R.conj e).one (vectRegular E)
  jv_translation : ∀ (f : vectRegular (VecG.finTensorCat k ω).mop ⟶
      vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (𝟙 u) (eqToHom v_eq ≫
            (R.conj e).two f ≫ eqToHom v_eq.symm)) ≫ jv.hom =
          jv.hom ≫ (R.conj e).two h ∧
        Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
          P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b))
  /-- The bending of the second boundary is left adjoint to the first. -/
  bend : (TensorObj.bendBefore (ux (VecG.finTensorCat k ω)).swap wm.swap
    ((R.conj e).one P.evaluation)).obj v ⊣ u
  /-- The square of the cap. -/
  capCell : (R.conj e).one c ⟶ (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u)
  /-- The square of the cup. -/
  cupCell : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≫ (R.conj e).one P.evaluation ⟶
    𝟙 (x (vect k))
  isEvaluation : IsEvaluation wm.swap ((R.conj e).one P.evaluation)
  zigzag : BicatCoslice.homMk (X := ⟨x (VecG.finTensorCat k ω), u⟩)
        (Y := ⟨t, (TensorObj.tensor (ux (vect k)) wt).obj
          ((TensorObj.tensor (ux (vect k)) wm).obj (u, v), u)⟩)
        ((TensorObj.tensor (ux (VecG.finTensorCat k ω)) wt').obj
          (𝟙 (x (VecG.finTensorCat k ω)), (R.conj e).one c))
        (bracketedCell units factors hr capCell u) ≫
      BicatCoslice.homMk (Y := ⟨x (VecG.finTensorCat k ω), u⟩)
        (evBesideSelf wt (ux (VecG.finTensorCat k ω)).swap ((R.conj e).one P.evaluation))
        (closedCell wt hl cupCell u) =
    𝟙 (⟨x (VecG.finTensorCat k ω), u⟩ : BicatCoslice (x (vect k)))
  closes : ∀ adjc : (R.conj e).one c ⊣ (R.conj e).one P.evaluation,
    (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
      adjc.unit ≫ (capCell ≫ κ.hom.app (v, u)) ▷ (R.conj e).one P.evaluation ≫ cupCell =
          ((R.conj e).unit (vect k)).inv ≫ (R.conj e).two f ≫
            ((R.conj e).unit (vect k)).hom →
        Module.finrank k ((show FGModuleCat.{0} k from
          f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adjc.unit ≫ (capCell ≫ κ.hom.app (v, u)) ▷ (R.conj e).one P.evaluation ≫ cupCell = 𝟙 _

namespace RegularCap

variable {R P c o} (K : RegularCap R P c o)

/-- The reading at the points of the cap. -/
abbrev reading : TCReading k (LabelBicat hM oneLabel) := R.conj K.e

/-- The first half of the circle, as a cell. -/
abbrev circle : K.reading.one c ⟶ (TensorObj.tensor (K.ux (vect k)) K.wm).obj (K.u, K.v) :=
  K.capCell ≫ K.κ.hom.app (K.v, K.u)

variable [CharZero k]

/-- The circle of a cap is cut in halves with the classes of a selection. -/
theorem exists_halves (adj : K.reading.one c ⊣ K.reading.one P.evaluation) :
    Nonempty (CircleHalves P K.reading adj K.circle K.cupCell) := by
  with_reducible
    have h := exists_circleHalves (R.conj K.e) P K.units K.factors K.hl K.hr K.κ adj
      (eqToIso K.u_eq) (eqToIso K.v_eq) K.ju K.ju_translation K.jv K.jv_translation K.capCell
      K.cupCell K.zigzag
  exact h

end RegularCap

variable [CharZero k] {R c}

/-- **The cap exists**, where the reading has labelled pairs of products and reads every arrow,
and the point of `Vec_G^ω` is the image of one with adjoint elbows. -/
theorem exists_regularCap (hC₀ : IsSymmetricMonoidalComplete C₀) (p : ProductPairs R)
    (ho : SSet.π₀.mk ((labelMap hM (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk (R.pt (vect k)).mark)
    (hR : ∀ (A B : FinTensorCat.{0, 0, 1} k) (f : R.pt A ⟶ R.pt B),
      ∃ M, Nonempty (R.one M ≅ f))
    (hC : IsSeparable k (VecG.finTensorCat k ω).carrier)
    (adj : R.one c ⊣ R.one P.evaluation) (hD₀ : IsSymmetricMonoidalComplete D₀)
    (hd : HasDuals D₀) {x₀ : levelPoint (labelCells (model D₀) 1) 0}
    (hel : HasAdjointElbows hN x₀)
    (F : Functor.curry.obj (model D₀) ⟶ Functor.curry.obj (model C₀))
    (hx₀ : SSet.π₀.mk ((targetMap hN hM F oneLabel).obj ⟨x₀⟩).mark =
      SSet.π₀.mk (R.pt (VecG.finTensorCat k ω)).mark) :
    Nonempty (RegularCap R P c o) := by
  obtain ⟨x, e, ux, zu, t, wm, wt, wt', zt, hu, ht, hv, hue, hzu, hx, hl, hleq, hr, hreq, κ, hκ,
      u, hu₁, v, hv₁, ⟨ju, hju⟩, ⟨jv, hjv⟩, ⟨adjb⟩, β, ε, hev, hzig, hwit⟩ :=
    exists_regularSelectedCap P hC₀ p o ho hR hC adj hD₀ hd hel F hx₀
  exact ⟨{ x, e, ux, zu, t, wm, wt, wt', zt, units := hu, factors := ht, unit_obj := hv,
           unit_pair := hue, unit_triple := hzu, ends := hx, hl, hl_eq := hleq, hr,
           hr_eq := hreq, κ, κ_eq := hκ, u, u_eq := hu₁, v, v_eq := hv₁, ju, ju_translation := hju,
           jv, jv_translation := hjv, bend := adjb, capCell := β, cupCell := ε,
           isEvaluation := hev, zigzag := hzig,
           closes := hwit }⟩

end FusionFieldTheory.Boundary
