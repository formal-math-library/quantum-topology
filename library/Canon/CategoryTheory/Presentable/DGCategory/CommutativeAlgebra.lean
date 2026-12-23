import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Monoidal.CommComon_
import Mathlib.CategoryTheory.Monoidal.CommMon_

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

local notation "Fin∗" => InducedCategory Pointed fun n : ℕ => Pointed.of (none : Option (Fin n))

namespace SSet

abbrev nerveFinStar : SSet.{u} := nerve (AsSmall.{u} Fin∗)

namespace nerveFinStar

def vertex (n : ℕ) : nerveFinStar.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (show Fin∗ from n))

def segalEdge (n : ℕ) (i : Fin n) : nerveFinStar.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := AsSmall.up.obj (show Fin∗ from n))
    (X₁ := AsSmall.up.obj (show Fin∗ from (1 : ℕ))) (AsSmall.up.map
      (InducedCategory.homMk ⟨fun x => x.bind fun j => if j = i then some 0 else none, rfl⟩))

def IsInert (e : nerveFinStar.{u} _⦋1⦌) : Prop :=
  ∀ y, y ≠ none → ∃! x,
    (AsSmall.down.map (ComposableArrows.hom (C := AsSmall.{u} Fin∗) (n := 1) e)).hom.toFun x = y

end nerveFinStar

open nerveFinStar

structure FinStarSegalTransport {E : SSet.{u}} (p : E ⟶ nerveFinStar.{u}) (n : ℕ) where
  proj : Fin n → (fiber p (vertex n) ⟶ fiber p (vertex 1))
  transport : Fin n → (fiber p (vertex n) ⊗ Δ[1] ⟶ E)
  transport_over (i : Fin n) : transport i ≫ p = snd _ _ ≫ yonedaEquiv.symm (segalEdge n i)
  transport_zero (i : Fin n) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport i = pullback.fst _ _
  transport_one (i : Fin n) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport i = proj i ≫ pullback.fst _ _
  transport_cocartesian (i : Fin n) (c : (fiber p (vertex n)) _⦋0⦌) :
    IsCocartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ transport i))

structure IsSymmetricMonoidalFibration {E : SSet.{u}} (p : E ⟶ nerveFinStar.{u}) : Prop where
  innerFibration : InnerFibration p
  exists_cocartesian (e : nerveFinStar.{u} _⦋1⦌) (x : E _⦋0⦌)
      (hx : p.app _ x = nerveFinStar.δ 1 e) :
    ∃ e' : E _⦋1⦌, E.δ 1 e' = x ∧ p.app _ e' = e ∧ IsCocartesianEdge p e'
  segal (n : ℕ) : ∃ T : FinStarSegalTransport p n, IsCategoricalEquivalence (Pi.lift T.proj)

structure SymmetricMonoidalInfinityCategory where
  total : SSet.{u}
  proj : total ⟶ nerveFinStar.{u}
  isSymmetricMonoidalFibration : IsSymmetricMonoidalFibration proj

structure SymmetricMonoidalInfinityCategory.CommAlgebraObject
    (M : SymmetricMonoidalInfinityCategory.{u}) where
  sec : nerveFinStar.{u} ⟶ M.total
  sec_proj : sec ≫ M.proj = 𝟙 _
  map_inert (e : nerveFinStar.{u} _⦋1⦌) (he : IsInert e) : IsCocartesianEdge M.proj (sec.app _ e)

def SymmetricMonoidalInfinityCategory.CommAlgebraObject.diag
    {M : SymmetricMonoidalInfinityCategory.{u}} (O : SymmetricMonoidalInfinityCategory.{u})
    (s : M.CommAlgebraObject) : O.total ⟶ M.total :=
  O.proj ≫ s.sec

noncomputable abbrev laxLimit {E B : SSet.{u}} (p : E ⟶ B) : SSet.{u} :=
  fiber (eHomWhiskerLeft SSet B p) (yonedaEquiv (toUnit Δ[0] ≫ eHomEquiv SSet (𝟙 B)))

noncomputable def SymmetricMonoidalInfinityCategory.ComAlg
    (M : SymmetricMonoidalInfinityCategory.{u}) : SSet.{u} :=
  (fullSubcomplex (laxLimit M.proj) fun x => ∀ e : nerveFinStar.{u} _⦋1⦌, IsInert e →
    IsCocartesianEdge M.proj
      ((homOfVertex ((pullback.fst _ _ : laxLimit M.proj ⟶ _).app _ x)).app _ e)).toSSet

noncomputable def SymmetricMonoidalInfinityCategory.ComAlg.oblvCom
    (M : SymmetricMonoidalInfinityCategory.{u}) : M.ComAlg ⟶ M.total :=
  Subcomplex.ι _ ≫ pullback.fst _ _ ≫ evalAt M.total (vertex 1)

end SSet

namespace CategoryTheory.CommMon

variable {O : Type*} [Category O] [MonoidalCategory O] [BraidedCategory O]

def IsCoEndPairing (A : CommMon O) (K : CommComon O) (R : CommMon O) (φ : A.X ⊗ K.X ⟶ R.X) :
    Prop :=
  MonObj.mul (X := A.X) ▷ K.X ≫ φ = (A.X ⊗ A.X) ◁ ComonObj.comul (X := K.X) ≫
      tensorμ A.X A.X K.X K.X ≫ (φ ⊗ₘ φ) ≫ MonObj.mul (X := R.X) ∧
    MonObj.one (X := A.X) ▷ K.X ≫ φ = (λ_ K.X).hom ≫ ComonObj.counit (X := K.X) ≫ MonObj.one

def IsCoEnd (A : CommMon O) (K : CommComon O) (R : CommMon O) (φ : A.X ⊗ K.X ⟶ R.X) : Prop :=
  IsCoEndPairing A K R φ ∧ ∀ (R' : CommMon O) (φ' : A.X ⊗ K.X ⟶ R'.X),
    IsCoEndPairing A K R' φ' → ∃! f : R ⟶ R', φ ≫ (CommMon.forget O).map f = φ'

end CategoryTheory.CommMon

noncomputable def CategoryTheory.Functor.commMonLeftAdjoint {A A' : Type*} [Category A]
    [MonoidalCategory A] [BraidedCategory A] [Category A'] [MonoidalCategory A']
    [BraidedCategory A'] (Φ : A' ⥤ A) [Φ.LaxBraided] [Φ.mapCommMon.IsRightAdjoint] :
    CommMon A ⥤ CommMon A' :=
  Φ.mapCommMon.leftAdjoint

/-- A complex `L` as a *deformation retract* of `K`: chain maps `p : K → L` and `i : L → K` with
`p i = id`, and a homotopy from `i p` to the identity of `K`. -/
structure CochainComplex.DeformationRetractData {V : Type*} [Category V] [Preadditive V]
    (K L : CochainComplex V ℤ) where
  /-- The projection `p`. -/
  proj : K ⟶ L
  /-- The inclusion `i`. -/
  incl : L ⟶ K
  incl_proj : incl ≫ proj = 𝟙 L
  /-- The homotopy from `i p` to the identity. -/
  homotopy : Homotopy (proj ≫ incl) (𝟙 K)
