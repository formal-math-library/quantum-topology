import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.DerivedGeometry.AffineMorphism
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# The rational numbers as a ring that no algebra of finite type over the integers receives

The prestack of the algebras under a ring holds a discrete algebra exactly when that algebra
receives the ring.  No subalgebra of finite type of `ℚ` over `ℤ` receives `ℚ`, and neither does
`ℤ`.

## Main results

* `DerivedGeometry.discrete_mem_underVertices_iff`: membership of discrete algebras.
* `DerivedGeometry.RationalExamples.isEmpty_hom_of_fg`: the subalgebras of finite type.
* `DerivedGeometry.RationalExamples.rationalTower`: `ℤ` under a constant diagram at `ℚ`.
* `SSet.not_isWeakEquivalence_of_isEmpty`: no weak equivalence from nothing to something.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace SSet

/-- A map from a simplicial set without vertices to one with a vertex is no weak homotopy
equivalence. -/
theorem not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) [IsEmpty (X _⦋0⦌)]
    (y : Y _⦋0⦌) : ¬IsWeakEquivalence f := by
  intro hf
  let Z : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  have : KanComplex Z := SSet.kanComplex_const _
  let h : Bool → (Y ⟶ Z) := fun b =>
    { app := fun _ => ↾fun _ => ULift.up b, naturality := fun _ _ _ => rfl }
  have hX : f ≫ h true = f ≫ h false :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      isEmptyElim (X.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)
  have e := (hf Z).2 (h true) (h false) (hX ▸ Relation.EqvGen.refl _)
  have key : ∀ a b : Y ⟶ Z, Relation.EqvGen (fun a b : Y ⟶ Z => Nonempty (SSet.Homotopy a b)) a b →
      a.app _ y = b.app _ y := fun a b e => by
    induction e with
    | rel a b H =>
      obtain ⟨H⟩ := H
      let E : (Y ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋1⦌ :=
        (Y.σ 0 y, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      refine ((congrArg (fun φ => φ.app (op ⦋0⦌) y) H.h₀).symm.trans ?_).trans
        (congrArg (fun φ => φ.app (op ⦋0⦌) y) H.h₁)
      have hd : ∀ i : Fin 2, (Y ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ i E =
          (y, stdSimplex.objEquiv.symm (SimplexCategory.δ i)) := fun i => Prod.ext
        (by
          change Y.map _ (Y.map _ y) = y
          rw [← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), op_id,
            Functor.map_id_apply])
        (stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.δ i)))
      have hZ : ∀ i, H.h.app _ ((Y ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ i E) = H.h.app _ E := fun i =>
        SSet.δ_naturality_apply H.h i E
      refine Eq.trans (congrArg (H.h.app _) ?_) ((hZ 1).trans ((hZ 0).symm.trans
        (congrArg (H.h.app _) ?_)))
      · rw [hd]
        exact Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)
      · rw [hd]
        exact Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact Bool.true_eq_false.mp (ULift.up.inj (key _ _ e))

end SSet

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- A discrete algebra is in the prestack of algebras under `R` exactly when it receives `R`. -/
theorem discrete_mem_underVertices_iff (R B : CommAlgCat.{u} k) :
    (ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B :
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) ∈ underVertices R ↔
      Nonempty (R ⟶ B) := by
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have h : piZeroAt ((ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B :
      (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) = Φ.obj B :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) _)
  change Nonempty (R ⟶ piZeroAt _) ↔ _
  rw [h]
  exact ⟨fun ⟨f⟩ => ⟨f ≫ e.hom.app B⟩, fun ⟨f⟩ => ⟨f ≫ e.inv.app B⟩⟩

namespace RationalExamples

/-- The rational numbers, as an algebra over the integers. -/
abbrev rationals : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℚ

/-- The rational numbers whose denominator a prime `p` does not divide. -/
def integralAt (p : ℕ) [Fact p.Prime] : Subalgebra ℤ ℚ where
  carrier := {x | ¬p ∣ x.den}
  mul_mem' {x y} hx hy h := ((Fact.out : p.Prime).dvd_mul.1
    (h.trans (Rat.mul_den_dvd x y))).elim hx hy
  add_mem' {x y} hx hy h := ((Fact.out : p.Prime).dvd_mul.1
    (h.trans (Rat.add_den_dvd x y))).elim hx hy
  algebraMap_mem' z := by simpa using (Fact.out : p.Prime).one_lt.ne'

/-- No subalgebra of finite type of the rational numbers receives them. -/
theorem isEmpty_hom_of_fg (S : Subalgebra ℤ ℚ) (hS : S.FG) :
    IsEmpty (rationals ⟶ CommAlgCat.of ℤ S) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨t, rfl⟩ := hS
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (t.sup Rat.den + 1)
  have : Fact p.Prime := ⟨hpp⟩
  have hle : Algebra.adjoin ℤ (↑t : Set ℚ) ≤ integralAt p := Algebra.adjoin_le fun x hx h =>
    absurd (Nat.le_of_dvd x.den_pos h) (by have := Finset.le_sup (f := Rat.den) hx; omega)
  have hid : ((Algebra.adjoin ℤ (↑t : Set ℚ)).val.comp f.hom).toRingHom = RingHom.id ℚ :=
    Subsingleton.elim _ _
  have he := congrArg (fun g : ℚ →+* ℚ => g (1 / (p : ℚ))) hid
  refine hle (f.hom (1 / (p : ℚ))).2 ?_
  rw [show ((f.hom (1 / (p : ℚ))).1 : ℚ) = 1 / (p : ℚ) from he, one_div,
    Rat.inv_natCast_den_of_pos hpp.pos]

/-- The integers do not receive the rational numbers. -/
theorem isEmpty_hom_int : IsEmpty (rationals ⟶ CommAlgCat.of ℤ ℤ) := by
  refine ⟨fun f => ?_⟩
  have h : 2 * f.hom (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat f.hom 2, ← map_mul, mul_one_div_cancel two_ne_zero, map_one]
  have : ∀ z : ℤ, 2 * z ≠ 1 := fun z => by omega
  exact this _ h

/-- The integers with their map to a constant diagram at the rational numbers. -/
def rationalDiagram : WithInitial ℕᵒᵖ ⥤ CommAlgCat.{0} ℤ :=
  WithInitial.lift ((Functor.const ℕᵒᵖ).obj rationals) (Z := CommAlgCat.of ℤ ℤ)
    (fun _ => CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)) fun _ _ _ => Category.comp_id _

/-- The same as a diagram of animated algebras. -/
def rationalTower : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) ⟶ animatedAlgebras ℤ :=
  ({ app := fun d => ↾fun x : ComposableArrows (AsSmall.{1} (WithInitial ℕᵒᵖ)) d.unop.len =>
      x ⋙ AsSmall.down ⋙ rationalDiagram
     naturality := fun _ _ _ => rfl } :
    (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) ⟶ nerve (CommAlgCat.{0} ℤ)) ≫
    ofAlgebraFunctor ℤ

/-- The cone point of the rational diagram does not receive the rational numbers. -/
theorem rationalTower_conePoint :
    rationalTower.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star) :
        (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌) ∉ underVertices rationals := by
  have e : rationalTower.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star) :
      (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌) =
      (ofAlgebraFunctor ℤ).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of ℤ ℤ) :
        (nerve (CommAlgCat.{0} ℤ) : SSet.{1}) _⦋0⦌) :=
    congrArg ((ofAlgebraFunctor ℤ).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [e, discrete_mem_underVertices_iff]
  exact fun ⟨f⟩ => isEmpty_hom_int.false f

/-- The stages of the rational diagram receive the rational numbers. -/
theorem rationalTower_stage (n : ℕ) :
    rationalTower.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of (op n))) :
        (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌) ∈ underVertices rationals := by
  have e : rationalTower.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of (op n))) :
      (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌) =
      (ofAlgebraFunctor ℤ).app (op ⦋0⦌) (nerveEquiv.symm rationals :
        (nerve (CommAlgCat.{0} ℤ) : SSet.{1}) _⦋0⦌) :=
    congrArg ((ofAlgebraFunctor ℤ).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [e, discrete_mem_underVertices_iff]
  exact ⟨𝟙 _⟩

end RationalExamples

end DerivedGeometry

end
