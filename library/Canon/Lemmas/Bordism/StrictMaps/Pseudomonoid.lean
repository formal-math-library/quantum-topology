/-
Strict homomorphisms take balanced pseudomonoids to balanced pseudomonoids.
-/
import Canon.Bordism.CircleCells
import Canon.Lemmas.Bordism.StrictMaps.CellValues

/-!
# The image of a balanced pseudomonoid under a strict homomorphism

Each equation of a balanced pseudomonoid is an equality of two composites of its cells and of
structure cells.  A strict symmetric monoidal homomorphism takes each composite to the same
composite of the values, so the values satisfy the same equation.

## Main results

* `BordismB.MonoidalCells.exists_carriesPseudomonoid`: a strict homomorphism carries every balanced
  pseudomonoid to a balanced pseudomonoid.
-/

open CategoryTheory Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace BordismB.StrictMaps

open BicategoryCells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂)

section Laws

variable {a : M.carrier} {A : N.carrier} [ha : IsObjValue K a A] {m : M.monoidal.tensorObj a a ⟶ a}
  {m' : N.monoidal.tensorObj A A ⟶ A} [hm : IsHomValue K m m']
  {α : M.monoidal.tensorHom m (𝟙 a) ≫ m ≅
    M.monoidal.assocApp a a a ≫ M.monoidal.tensorHom (𝟙 a) m ≫ m}
  {α' : N.monoidal.tensorHom m' (𝟙 A) ≫ m' ≅
    N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m' ≫ m'}
  [hα : IsCellValue K α.hom α'.hom]

include K ha hm hα

set_option synthInstance.maxSize 1000 in
-- the equation has many cells
/-- The values satisfy the pentagon equation. -/
theorem pentagonLaw (h : Pseudomonoid.PentagonLaw M.monoidal.pentagonator m α) :
    Pseudomonoid.PentagonLaw N.monoidal.pentagonator m' α' := by
  refine IsCellValue.congr (K := K) ?_ ?_ h <;>
  · dsimp only [bicategoricalComp, BicategoricalCoherence.iso, TensorAssociator.tensorRightIso₂₃,
      TensorAssociator.tensorLeftIso₂₃, TensorAssociator.tensorCompRight,
      TensorAssociator.tensorCompLeft, TensorAssociator.tensorInterchange₂,
      TensorAssociator.tensorInterchange]
    infer_instance

set_option synthInstance.maxSize 1000 in
-- the equation has many cells
/-- The values satisfy the triangle equation. -/
theorem triangleLaw {e : M.monoidal.tensorUnit.unit ⟶ a} {e' : N.monoidal.tensorUnit.unit ⟶ A}
    [IsHomValue K e e'] {l : M.monoidal.tensorHom e (𝟙 a) ≫ m ≅ M.monoidal.tensorUnit.lApp a}
    {l' : N.monoidal.tensorHom e' (𝟙 A) ≫ m' ≅ N.monoidal.tensorUnit.lApp A}
    [IsCellValue K l.hom l'.hom]
    {r : M.monoidal.tensorHom (𝟙 a) e ≫ m ≅ M.monoidal.tensorUnit.rApp a}
    {r' : N.monoidal.tensorHom (𝟙 A) e' ≫ m' ≅ N.monoidal.tensorUnit.rApp A}
    [IsCellValue K r.hom r'.hom] (h : Pseudomonoid.TriangleLaw M.monoidal.twoUnitors m e α l r) :
    Pseudomonoid.TriangleLaw N.monoidal.twoUnitors m' e' α' l' r' := by
  refine IsCellValue.congr (K := K) ?_ ?_ h <;>
  · dsimp only [bicategoricalComp, BicategoricalCoherence.iso, TensorAssociator.tensorCompRight,
      TensorAssociator.tensorCompLeft, TwoUnitors.middleApp]
    infer_instance

variable {c : m ≅ M.symmetric.braiding.bApp a a ≫ m}
  {c' : m' ≅ N.symmetric.braiding.bApp A A ≫ m'} [hc : IsCellValue K c.hom c'.hom]

include hc

set_option synthInstance.maxSize 1000 in
-- the equation has many cells
/-- The values satisfy the first hexagon equation. -/
theorem hexagonLaw (h : BalancedPseudomonoid.HexagonLaw M.symmetric.hexagonators m α c) :
    BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators m' α' c' := by
  refine IsCellValue.congr (K := K) ?_ ?_ h <;>
  · dsimp only [bicategoricalComp, BicategoricalCoherence.iso, TensorAssociator.tensorCompRight,
      TensorAssociator.tensorCompLeft]
    infer_instance

set_option synthInstance.maxSize 1000 in
-- the equation has many cells
/-- The values satisfy the second hexagon equation. -/
theorem hexagonLaw' (h : BalancedPseudomonoid.HexagonLaw' M.symmetric.hexagonators m α c) :
    BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators m' α' c' := by
  refine IsCellValue.congr (K := K) ?_ ?_ h <;>
  · dsimp only [bicategoricalComp, BicategoricalCoherence.iso, Pseudomonoid.assocInv,
      TensorAssociator.tensorCompRight, TensorAssociator.tensorCompLeft]
    infer_instance

variable {θ : 𝟙 a ≅ 𝟙 a} {θ' : 𝟙 A ≅ 𝟙 A} [hθ : IsCellValue K θ.hom θ'.hom]

include hθ

omit hα in
/-- The values satisfy the balance equation. -/
theorem balanceLaw (h : BalancedPseudomonoid.BalanceLaw M.symmetric.syllepsis m c θ) :
    BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis m' c' θ' := by
  refine IsCellValue.congr (K := K) inferInstance ?_ h
  dsimp only [BalancedPseudomonoid.doubleBraid, Syllepsis.fullTwistIso]
  infer_instance

omit hm hα hc in
/-- The values satisfy the unit equation of the twist. -/
theorem twistUnitLaw {e : M.monoidal.tensorUnit.unit ⟶ a} {e' : N.monoidal.tensorUnit.unit ⟶ A}
    [IsHomValue K e e'] (h : BalancedPseudomonoid.TwistUnitLaw e θ) :
    BalancedPseudomonoid.TwistUnitLaw e' θ' :=
  IsCellValue.congr (K := K) inferInstance inferInstance h

end Laws

section Existence

variable {x y : M.carrier} {X Y : N.carrier}

/-- A 1-cell has a value between values of its ends. -/
theorem exists_isHomValue (f : x ⟶ y) (X Y) [hx : IsObjValue K x X] [hy : IsObjValue K y Y] :
    ∃ u : X ⟶ Y, IsHomValue K f u := by
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  exact ⟨F.map f, ⟨.refl f⟩⟩

/-- An invertible 2-cell has a value between values of its ends. -/
theorem exists_isCellValue {f g : x ⟶ y} (η : f ≅ g) (u v : X ⟶ Y) [hf : IsHomValue K f u]
    [hg : IsHomValue K g v] : ∃ θ : u ≅ v, IsCellValue K η.hom θ.hom := by
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨-, -, ⟨⟩⟩ := hg
  exact ⟨F.map₂Iso η, ⟨.refl f, .refl g, HEq.rfl⟩⟩

end Existence

end BordismB.StrictMaps

namespace BordismB.MonoidalCells

open StrictMaps

/-- **A strict homomorphism carries every balanced pseudomonoid to a balanced pseudomonoid.** -/
theorem exists_carriesPseudomonoid {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
    {obj : M.carrier → N.carrier} {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
    (cells : MonoidalCells N M obj hom hom₂) (P : BalancedPseudomonoid M) :
    ∃ Q : BalancedPseudomonoid N, cells.CarriesPseudomonoid P Q := by
  have key : ∀ {F : StrictPseudofunctor M N} {G : PrelaxFunctorStruct M N},
      F.toPrelaxFunctorStruct = G → ∀ K : MonoidalCells N M G.obj G.map G.map₂,
        ∃ Q : BalancedPseudomonoid N, K.CarriesPseudomonoid P Q := by
    rintro F _ rfl K
    obtain ⟨A, hA⟩ : ∃ A, IsObjValue K P.carrier A := ⟨_, ⟨rfl⟩⟩
    obtain ⟨m, hm⟩ := exists_isHomValue K P.mul (N.monoidal.tensorObj A A) A
    obtain ⟨e, he⟩ := exists_isHomValue K P.one N.monoidal.tensorUnit.unit A
    obtain ⟨α, hα⟩ := exists_isCellValue K P.assoc (N.monoidal.tensorHom m (𝟙 A) ≫ m)
      (N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m ≫ m)
    obtain ⟨l, hl⟩ := exists_isCellValue K P.leftUnit (N.monoidal.tensorHom e (𝟙 A) ≫ m)
      (N.monoidal.tensorUnit.lApp A)
    obtain ⟨r, hr⟩ := exists_isCellValue K P.rightUnit (N.monoidal.tensorHom (𝟙 A) e ≫ m)
      (N.monoidal.tensorUnit.rApp A)
    obtain ⟨c, hc⟩ := exists_isCellValue K P.braid m (N.symmetric.braiding.bApp A A ≫ m)
    obtain ⟨θ, hθ⟩ := exists_isCellValue K P.twist (𝟙 A) (𝟙 A)
    exact ⟨⟨⟨A, m, e, α, l, r, pentagonLaw K P.pentagon, triangleLaw K P.triangle⟩, c, θ,
      hexagonLaw K P.hexagon, hexagonLaw' K P.hexagon', balanceLaw K P.balance,
      twistUnitLaw K P.twist_one⟩, hA.eq, hm.goesTo.2.2, he.goesTo.2.2, hα.heq, hl.heq, hr.heq,
      hc.heq, hθ.heq⟩
  obtain ⟨F, e⟩ := cells.exists_strictPseudofunctor
  exact key e cells

end BordismB.MonoidalCells
