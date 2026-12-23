import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Suspension
import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# Suspension spectra of `G`-spaces

The suspension spectrum `Σ^∞ Y₊` of a space `Y` with a continuous action of a locally compact group
`G` is an orthogonal `G`-spectrum. The group acts on its levels `Sⁿ ∧ Y₊` through `Y`.

## Main definitions

* `ComplementaryLemmas.EquivariantSuspension.spectrum`: the orthogonal `G`-spectrum `Σ^∞ Y₊`.
* `ComplementaryLemmas.EquivariantSuspension.unit`: the map `Y → S⁰ ∧ Y₊`.
-/

open CategoryTheory MatrixGroupSpectrum OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.EquivariantSuspension

open OrthogonalSmash

section Map

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- The map `Sⁿ ∧ A₊ → Sⁿ ∧ B₊` of a map `A → B`. -/
def levelMap (f : A → B) (n : ℕ) : (suspension A).X n → (suspension B).X n :=
  Quot.map (Prod.map id (Sum.map f id)) fun _ _ h =>
    ⟨h.1.imp_right (congrArg (Sum.map f id)), h.2.imp_right (congrArg (Sum.map f id))⟩

/-- The map `Σ^∞ A₊ → Σ^∞ B₊` of a continuous map `A → B`. -/
def map (f : C(A, B)) : suspension A ⟶ suspension B where
  f := levelMap f
  continuous_f _ := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_id.prodMap (f.continuous.sumMap continuous_id)))
  f_base _ := rfl
  f_act _ _ := Quot.ind fun _ => rfl
  f_σ _ _ _ _ := Quot.ind fun _ _ => rfl

end Map

/-- An action on `Y` is continuous on `Y₊`. -/
theorem continuous_smul_plus {G Y : Type} [TopologicalSpace G] [TopologicalSpace Y] [SMul G Y]
    [ContinuousSMul G Y] : Continuous fun p : G × (Y ⊕ Unit) => Sum.map (p.1 • ·) id p.2 := by
  refine (Homeomorph.prodSumDistrib (X := G) (Y := Y) (Z := Unit)).symm.isQuotientMap
    |>.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  exacts [continuous_inl.comp continuous_smul, continuous_inr.comp continuous_snd]

variable (G Y : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- The suspension spectrum `Σ^∞ Y₊` of a `G`-space `Y`, with the action of `G` through `Y`. -/
def spectrum : OrthogonalGSpectrum.{0} G where
  obj :=
    { V := suspension Y
      ρ :=
        { toFun g := map ⟨(g • ·), continuous_const_smul g⟩
          map_one' := OrthogonalGSpectrum.hom_ext_of_f_eq (funext fun _ => funext
            (Quot.ind fun ⟨v, y⟩ => congrArg (fun y => Quot.mk _ (v, y)) (by cases y <;> simp)))
          map_mul' g h := OrthogonalGSpectrum.hom_ext_of_f_eq (funext fun _ => funext
            (Quot.ind fun ⟨v, y⟩ => congrArg (fun y => Quot.mk _ (v, y))
              (by cases y <;> simp [mul_smul]))) } }
  property _ := isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
    (continuous_snd.fst.prodMk
      (continuous_smul_plus.comp (continuous_fst.prodMk continuous_snd.snd))))

/-- The map `Y → S⁰ ∧ Y₊`. -/
def unit : C(Y, (spectrum G Y).obj.V.X 0) where
  toFun y := point ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) y
  continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_inl)

variable {G Y}

/-- The unit is equivariant. -/
theorem smul_unit (g : G) (y : Y) :
    ((spectrum G Y).obj.ρ g).f 0 (unit G Y y) = unit G Y (g • y) := rfl

/-- The points `y ∧ v` of the levels. -/
theorem σ_unit (n : ℕ) (y : Y) (v : OnePoint (Fin n → ℝ)) :
    (spectrum G Y).obj.V.σ 0 n n (zero_add n) (unit G Y y) v = point v y :=
  congrArg (point · y) (FurtherTheory.SphereRing.sphereSmash_zero v)

end ComplementaryLemmas.EquivariantSuspension
