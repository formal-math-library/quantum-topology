import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits


universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

def IsRestriction {U W : SSet.{v}} (i : U ⟶ W) {A : C} (AW : Cotensor W A) (AU : Cotensor U A)
    (r : AW.obj ⟶ AU.obj) : Prop :=
  i ≫ AW.counit = AU.counit ≫ eHomWhiskerRight SSet r A

def IsCotensorMap {U : SSet.{v}} {E B : C} (f : E ⟶ B) (EU : Cotensor U E) (BU : Cotensor U B)
    (g : EU.obj ⟶ BU.obj) : Prop :=
  EU.counit ≫ eHomWhiskerLeft SSet EU.obj f = BU.counit ≫ eHomWhiskerRight SSet g B

structure HornLeibniz {E B : C} (p : E ⟶ B) (P : ArrowObject E) where
  E₂ : Cotensor (Δ[2] : SSet.{v}) E
  EΛ : Cotensor (Λ[2, 2] : SSet.{v}) E
  B₂ : Cotensor (Δ[2] : SSet.{v}) B
  BΛ : Cotensor (Λ[2, 2] : SSet.{v}) B
  r : E₂.obj ⟶ EΛ.obj
  s : B₂.obj ⟶ BΛ.obj
  q : EΛ.obj ⟶ BΛ.obj
  t : E₂.obj ⟶ B₂.obj
  e : EΛ.obj ⟶ P.obj
  hr : IsRestriction Λ[2, 2].ι E₂ EΛ r
  hs : IsRestriction Λ[2, 2].ι B₂ BΛ s
  hq : IsCotensorMap p EΛ BΛ q
  ht : IsCotensorMap p E₂ B₂ t
  he : IsRestriction (SSet.horn.ι (n := 1) 2 0 (by decide)) EΛ P e
  L : C
  a : L ⟶ EΛ.obj
  b : L ⟶ B₂.obj
  isPullback : IsPullback a b q s
  ℓ : E₂.obj ⟶ L
  ℓ_a : ℓ ≫ a = r
  ℓ_b : ℓ ≫ b = t

def IsCartesianArrow {E B X : C} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) : Prop :=
  Fibration p ∧ ∀ (D : HornLeibniz p P) (Q₁ Q₂ : C) (u₁ : Q₁ ⟶ X) (v₁ : Q₁ ⟶ D.E₂.obj)
    (u₂ : Q₂ ⟶ X) (v₂ : Q₂ ⟶ D.L) (m : Q₁ ⟶ Q₂), IsPullback u₁ v₁ ψ (D.r ≫ D.e) →
      IsPullback u₂ v₂ ψ (D.a ≫ D.e) → m ≫ u₂ = u₁ → m ≫ v₂ = v₁ ≫ D.ℓ → IsTrivialFibration m

structure RightComma {E B : C} (p : E ⟶ B) where
  arrE : ArrowObject E
  arrB : ArrowObject B
  arrMap : arrE.obj ⟶ arrB.obj
  isCotensorMap : IsCotensorMap p arrE arrB arrMap
  dom_comm : arrE.dom ≫ p = arrMap ≫ arrB.dom
  cod_comm : arrE.cod ≫ p = arrMap ≫ arrB.cod
  obj : C
  φ : obj ⟶ arrB.obj
  q₁ : obj ⟶ E
  q₀ : obj ⟶ B
  isRightRepresentation : IsRightRepresentation arrB p φ q₁ q₀

def IsLift {E B X : C} {p : E ⟶ B} (R : RightComma p) (ψ : X ⟶ R.arrE.obj) (β : X ⟶ R.obj) :
    Prop :=
  ψ ≫ R.arrMap = β ≫ R.φ ∧ ψ ≫ R.arrE.cod = β ≫ R.q₁

def IsCartesianLift {E B X : C} {p : E ⟶ B} (R : RightComma p) (ψ : X ⟶ R.arrE.obj)
    (β : X ⟶ R.obj) : Prop :=
  IsCartesianArrow p R.arrE ψ ∧ IsLift R ψ β

def IsCartesianFibration {E B : C} (p : E ⟶ B) : Prop :=
  Fibration p ∧ ∀ (R : RightComma p) (X : C) (β : X ⟶ R.obj),
    ∃ ψ : X ⟶ R.arrE.obj, IsCartesianLift R ψ β

def IsGenericCartesianLift {E B : C} {p : E ⟶ B} (R : RightComma p) (χ : R.obj ⟶ R.arrE.obj) :
    Prop :=
  IsCartesianLift R χ (𝟙 R.obj)

def IsActionOnFibers {E B X Ea Eb : C} {p : E ⟶ B} (R : RightComma p) (β : X ⟶ R.arrB.obj)
    (ℓa : Ea ⟶ E) (πa : Ea ⟶ X) (ℓb : Eb ⟶ E) (πb : Eb ⟶ X) (f : Eb ⟶ Ea) : Prop :=
  IsPullback ℓa πa p (β ≫ R.arrB.dom) ∧ IsPullback ℓb πb p (β ≫ R.arrB.cod) ∧ f ≫ πa = πb ∧
    ∃ χ : Eb ⟶ R.arrE.obj, IsCartesianArrow p R.arrE χ ∧ χ ≫ R.arrMap = πb ≫ β ∧
      χ ≫ R.arrE.cod = ℓb ∧ χ ≫ R.arrE.dom = f ≫ ℓa

noncomputable def reindexing {E B X Ea Eb : C} {p : E ⟶ B} {R : RightComma p}
    {χ : R.obj ⟶ R.arrE.obj} (hχ : IsGenericCartesianLift R χ) (β : X ⟶ R.arrB.obj)
    {ℓa : Ea ⟶ E} {πa : Ea ⟶ X} (ha : IsPullback ℓa πa p (β ≫ R.arrB.dom)) (πb : Eb ⟶ X)
    (k : Eb ⟶ R.obj) (hk : k ≫ R.φ = πb ≫ β) : Eb ⟶ Ea :=
  ha.lift (k ≫ χ ≫ R.arrE.dom) πb (by
    rw [Category.assoc, Category.assoc, R.dom_comm, reassoc_of% hχ.2.1,
      reassoc_of% hk])

noncomputable def fiberReindexing {E B X Ea Eb : C} {p : E ⟶ B} {R : RightComma p}
    {χ : R.obj ⟶ R.arrE.obj} (hχ : IsGenericCartesianLift R χ) (β : X ⟶ R.arrB.obj)
    {ℓa : Ea ⟶ E} {πa : Ea ⟶ X} (ha : IsPullback ℓa πa p (β ≫ R.arrB.dom)) (πb : Eb ⟶ X)
    {ℓb : Eb ⟶ E} (_hb : IsPullback ℓb πb p (β ≫ R.arrB.cod)) (k : Eb ⟶ R.obj)
    (hk : k ≫ R.φ = πb ≫ β) (_hkq : k ≫ R.q₁ = ℓb) : Eb ⟶ Ea :=
  ha.lift (k ≫ χ ≫ R.arrE.dom) πb (by
    rw [Category.assoc, Category.assoc, R.dom_comm, reassoc_of% hχ.2.1,
      reassoc_of% hk])

def IsCartesianFunctor {E B F A : C} (p : E ⟶ B) (q : F ⟶ A) (h : F ⟶ E) (k : A ⟶ B) : Prop :=
  IsCartesianFibration p ∧ IsCartesianFibration q ∧ q ≫ k = h ≫ p ∧
    ∀ (PF : ArrowObject F) (PE : ArrowObject E) (hArr : PF.obj ⟶ PE.obj),
      IsCotensorMap h PF PE hArr → ∀ (X : C) (ψ : X ⟶ PF.obj),
        IsCartesianArrow q PF ψ → IsCartesianArrow p PE (ψ ≫ hArr)

def cartesianFunctorSpace {E F B : C} (p : E ⟶ B) (q : F ⟶ B) : (sHom F E).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (homEquiv' F B q)).preimage (eHomWhiskerLeft SSet F p) ⊓
    { obj n := {σ | ∀ i : ⦋0⦌ ⟶ n.unop,
        IsCartesianFunctor p q ((homEquiv' F E).symm ((sHom F E).map i.op σ)) (𝟙 B)}
      map g σ hσ i := by
        have h := hσ (i ≫ g.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, types_comp_apply] at h }

end CategoryTheory.InfinityCosmos
