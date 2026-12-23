/-
Multiplications at two strips along an inclusion of properties of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripRound
import Canon.Bridge.Proofs.FactorizationHomology.Reading.FamiliesReading

/-!
# Strips from a restricted functor

A multiplication at two strips of the planes of a restricted functor is one of the functor, its
cells are kept.

## Main definitions

* `StripMultiplication.ofLE`: the multiplication at strips of the functor.
* `StripMultiplication.ofDisk`: that of the reading of a map at all families of surfaces.

## Main results

* `StripMultiplication.HasCells.ofLE`, `StripMultiplication.HasCells.ofDisk`: the cells are kept.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P P' : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  (hP : ∀ X, P' X → P X) {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates (F.ofLE hP) A}

/-- Pairing is kept. -/
theorem PlaneCoordinates.leHom_pairTo {X : (F.ofLE hP).Elements} (f : X.base.1 ⟶ planes.{w} 2)
    {a b : A} (c₀ : X ⟶ K.val a) (c₁ : X ⟶ K.val b) (h₀ : f ≫ planeProj 0 = Hom.base c₀)
    (h₁ : f ≫ planeProj 1 = Hom.base c₁) :
    leHom hP (K.pairTo f c₀ c₁ h₀ h₁) =
      (K.ofLE hP).pairTo (X := leElement hP X) f (leHom hP c₀) (leHom hP c₁) h₀ h₁ :=
  (K.ofLE hP).hom_ext (Fin.cases
    ((congrArg (leHom hP) (K.pairTo_π_zero f c₀ c₁ h₀ h₁)).trans
      ((K.ofLE hP).pairTo_π_zero (X := leElement hP X) f (leHom hP c₀) (leHom hP c₁) h₀ h₁).symm)
    fun i => i.cases
      ((congrArg (leHom hP) (K.pairTo_π_one f c₀ c₁ h₀ h₁)).trans
        ((K.ofLE hP).pairTo_π_one (X := leElement hP X) f (leHom hP c₀) (leHom hP c₁) h₀ h₁).symm)
      fun j => j.elim0)

namespace StripMultiplication

variable [MonoidalCategory A] (S : StripMultiplication K)

/-- A multiplication at two strips for the restriction, as one of the functor. -/
def ofLE : StripMultiplication (K.ofLE hP) :=
  ⟨S.mul, S.unit⟩

omit [MonoidalCategory A] in
/-- Moves by row paths are kept. -/
theorem rowEq_leHom {l : ℕ} {x : Fin l → A} {a : A} {f g : K.pt l x ⟶ K.val a} (h : RowEq f g) :
    RowEq (K := K.ofLE hP) (leHom hP f) (leHom hP g) := by
  obtain ⟨e, p, hp, hm⟩ := h
  exact ⟨e, p, hp, congrArg (leHom hP) hm⟩

theorem leHom_leftS (x : Fin 3 → A) : leHom hP (S.leftS x) = (S.ofLE hP).leftS x := by
  refine (K.leHom_pairTo hP _ _ _ _ _).trans ?_
  congr 1

theorem leHom_rightS (x : Fin 3 → A) : leHom hP (S.rightS x) = (S.ofLE hP).rightS x := by
  refine (K.leHom_pairTo hP _ _ _ _ _).trans ?_
  congr 1

theorem leHom_unitLeftS (x : Fin 1 → A) :
    leHom hP (S.unitLeftS x) = (S.ofLE hP).unitLeftS x := by
  refine (K.leHom_pairTo hP _ _ _ _ _).trans ?_
  congr 1

theorem leHom_unitRightS (x : Fin 1 → A) :
    leHom hP (S.unitRightS x) = (S.ofLE hP).unitRightS x := by
  refine (K.leHom_pairTo hP _ _ _ _ _).trans ?_
  congr 1

variable {S}

/-- The cells of strips are kept. -/
theorem HasCells.ofLE {α' : ∀ a b c : A, (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)} {l' : ∀ a : A, 𝟙_ A ⊗ a ≅ a}
    {r' : ∀ a : A, a ⊗ 𝟙_ A ≅ a} {β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a} {θ : ∀ a : A, a ≅ a}
    (h : S.HasCells α' l' r' β' θ) : (S.ofLE hP).HasCells α' l' r' β' θ where
  assoc a b c := by
    rw [← S.leHom_rightS hP, ← S.leHom_leftS hP]
    exact rowEq_leHom hP (h.assoc a b c)
  unit_left a := by
    rw [← S.leHom_unitLeftS hP]
    exact rowEq_leHom hP (h.unit_left a)
  unit_right a := by
    rw [← S.leHom_unitRightS hP]
    exact rowEq_leHom hP (h.unit_right a)
  braiding a b g γ ht := by
    have e : leHom hP (swapS K a b) = swapS (K.ofLE hP) a b := K.leHom_sel hP _ _ _ _ _
    refine (move_ext (congrArg (· ≫ (S.ofLE hP).mulS (pairObj b a)) e).symm γ γ
      fun _ => rfl).trans ?_
    exact congrArg (leHom hP) (h.braiding a b g γ ht)
  twist a g γ ht := congrArg (leHom hP) (h.twist a g γ ht)

end StripMultiplication

section Disk

universe uk

variable {k : Type uk} [CommRing k] {𝔽 : (Mfld2Op.{uk + 1} false).1 ⟶ PrTensor.PrOp.{uk} k}
  {B : Type uA} [Category.{vA} B] [MonoidalCategory B]
  {L : PlaneCoordinates (disksReading 𝔽) B}

/-- A multiplication at two strips for the restriction to disks, as one for all families. -/
def StripMultiplication.ofDisk (S : StripMultiplication L) : StripMultiplication (L.ofDisk 𝔽) :=
  StripMultiplication.ofLE (F := familiesReading 𝔽) (fun _ (_ : IsDiskFamily.{uk} _) => trivial) S

/-- The cells of strips are kept at all families. -/
theorem StripMultiplication.HasCells.ofDisk {S : StripMultiplication L}
    {α' : ∀ a b c : B, (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)} {l' : ∀ a : B, 𝟙_ B ⊗ a ≅ a}
    {r' : ∀ a : B, a ⊗ 𝟙_ B ≅ a} {β' : ∀ a b : B, a ⊗ b ≅ b ⊗ a} {θ : ∀ a : B, a ≅ a}
    (h : S.HasCells α' l' r' β' θ) : S.ofDisk.HasCells α' l' r' β' θ :=
  HasCells.ofLE (F := familiesReading 𝔽) (fun _ (_ : IsDiskFamily.{uk} _) => trivial) h

end Disk

end FactorizationHomology.Bridge

end
