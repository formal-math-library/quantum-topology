/-
Values of a field theory at sums of one object.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology

/-!
# Values of a field theory at several copies of one object

If `c C` is a sum of `C` copies of `c 1`, up to isomorphisms that are closed of degree zero, then
the homology of an h-split theory at `c C` is the tensor power of its homology at `c 1`, and the
value is the tensor power of the value in the localisation at quasi-isomorphisms.  For no copies
this needs the homology of the ground field at the empty sum.

* `ChainFactorization.ClosedSector.value_iso_chainTensorPower`: both statements.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension

variable {K : Type u} [Field K] {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B] (E : LeftModule.{u, u, u, u} K B)

/-- Two objects are joined by closed morphisms of degree zero that are inverse to each other. -/
def ClosedIso (a b : B) : Prop :=
  ∃ (g : a ⟶ b) (g' : b ⟶ a), closedDegZero B g ∧ closedDegZero B g' ∧ g ≫ g' = 𝟙 a ∧ g' ≫ g = 𝟙 b

variable {E}

/-- Closed isomorphisms keep the homology of values. -/
theorem HasHomology.of_closedIso {a b : B} (hab : ClosedIso a b) {H : ℤ → ModuleCat.{u} K}
    (h : HasHomology E.toComplexFamily a H) : HasHomology E.toComplexFamily b H := by
  obtain ⟨g, g', hg, -, h₁, h₂⟩ := hab
  refine h.map (g := E.act g) (fun hx => by simpa using E.act_mem hg.1 hx)
    (IsHomologyIso.of_bijective (LinearMap.ext fun x => ?_)
      (Function.bijective_iff_has_inverse.2 ⟨E.act g', fun x => ?_, fun x => ?_⟩))
  · show E.act g (E.d a x) = E.d b (E.act g x)
    rw [E.d_act x hg.1, hg.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero,
      one_smul]
  · rw [← E.act_comp, h₁, E.act_id]
  · rw [← E.act_comp, h₂, E.act_id]

/-- **The homology at `C` copies is the `C`th tensor power.** -/
theorem hasHomology_tensorPower {e : B} (hE : IsHSplit E) {c : ℕ → B}
    (h₀ : ClosedIso e (c 0)) (hs : ∀ C, ClosedIso (tensorObj (c 1) (c C)) (c (C + 1)))
    {V : ChainComplex (ModuleCat.{u} K) ℤ} (h₁ : HasHomology E.toComplexFamily (c 1) V.X) :
    ∀ C, (C = 0 → HasUnitHomology E e) →
      HasHomology E.toComplexFamily (c C) (chainTensorPower V C).X
  | 0, hu => by
    obtain ⟨x, hx, hq⟩ := hu rfl
    exact (hasHomology_tensorUnit hx hq).of_closedIso h₀
  | C + 1, _ =>
    match C with
    | 0 => h₁.congr fun n =>
        ⟨((GradedObject.eval n).mapIso (HomologicalComplex.rightUnitor' V)).symm⟩
    | C + 1 =>
      (h₁.pairing (hasHomology_tensorPower hE h₀ hs h₁ (C + 1) (fun h => absurd h (by omega)))
        (fun hx hy => E.μ_mem hx hy) (hE (c 1) (c (C + 1)))).of_closedIso (hs (C + 1))

/-- **The value at `C` copies**: its homology is the tensor power of the homology of `Y`, and it
is the tensor power of `Y` once quasi-isomorphisms are inverted, if the value at one copy has the
homology of `Y`. -/
theorem value_iso_chainTensorPower {e : B} (hE : IsHSplit E) {c : ℕ → B}
    (h₀ : ClosedIso e (c 0)) (hs : ∀ C, ClosedIso (tensorObj (c 1) (c C)) (c (C + 1)))
    {Y : ChainComplex (ModuleCat.{u} K) ℤ}
    (h₁ : HasHomology E.toComplexFamily (c 1) (homologyComplex Y).X) (C : ℕ)
    (hu : C = 0 → HasUnitHomology E e) :
    (∀ n : ℤ, Nonempty ((valueComplex E (c C)).homology n ≅
      (chainTensorPower (homologyComplex Y) C).X n)) ∧
    Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (valueComplex E (c C)) ≅
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (chainTensorPower Y C)) := by
  have h : ∀ n : ℤ, Nonempty ((valueComplex E (c C)).homology n ≅
      (chainTensorPower (homologyComplex Y) C).X n) := fun n =>
    (nonempty_valueComplex_homology_iso (c C) n).elim fun i =>
      ((hasHomology_tensorPower hE h₀ hs h₁ C hu).nonempty_homology_iso n).map fun j => i ≪≫ j
  exact ⟨h, nonempty_Q_iso_chainTensorPower Y C _ h⟩

end ChainFactorization.ClosedSector
