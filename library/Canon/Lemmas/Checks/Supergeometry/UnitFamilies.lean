import Canon.Lemmas.Supergeometry.ConnectedValues
import Canon.Lemmas.Supergeometry.PointSupermanifold
import Canon.Lemmas.Supergeometry.TensorFrames

/-!
# The value of a field theory on the empty manifolds

The family of vector spaces that a field theory of dimension `0|1` gives the empty manifold over a
supermanifold is free on its unit.  So it is pulled back along maps of supermanifolds, and it is its
own tensor square.

## Main definitions and results

* `Supermanifold.EuclideanFieldTheory.isPullback_map`: pullbacks of sections are pullbacks of
  families.
* `Supermanifold.EuclideanFieldTheory.existsUnique_product`: the product of the family with itself.
* `Supermanifold.EuclideanFieldTheory.neg`: the theory with the opposite units.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.EuclideanFieldTheory

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {n : ℤ} (Φ : EuclideanFieldTheory n I X) {S' S : Supermanifold.{u}}

theorem map_smul_unit (f : Supermanifold.Hom S' S) (U : Opens S.space) (a : S.functions U) :
    (Φ.map f).app U (a • (Φ.space S).restrict le_top (Φ.unit S)) =
      f.pullback U a • (Φ.space S').restrict le_top (Φ.unit S') := by
  rw [(Φ.map f).app_smul, (Φ.map f).natural]
  exact congrArg (fun u => _ • (Φ.space S').restrict _ u) (Φ.map_unit f)

theorem isPullback_map (f : Supermanifold.Hom S' S) : (Φ.map f).IsPullback := by
  intro W ψ
  have h := Φ.isFreeOn_unit S'
  have hw : W.parity ⊤ (ψ.app ⊤ (Φ.unit S)) = ψ.app ⊤ (Φ.unit S) :=
    (ψ.app_parity ⊤ _).symm.trans (congrArg (ψ.app ⊤) (Φ.parity_unit S))
  refine ⟨h.lift (Φ.parity_unit S') hw, fun U x => ?_, fun L hL => h.operator_ext ?_⟩
  · rw [← (Φ.isFreeOn_unit S).coordinate_smul x, map_smul_unit, ψ.app_smul, ψ.natural,
      Operator.map_smul, Operator.natural]
    exact congrArg (fun z => _ • W.restrict _ z) (h.lift_self _ hw)
  · exact (congrArg (L.app ⊤) (Φ.map_unit f).symm).trans ((hL ⊤ _).trans (h.lift_self _ hw).symm)

/-- The identification of the functions with the sections. -/
abbrev ofFunctions (S : Supermanifold.{u}) : Operator (functionsSheaf S) (Φ.space S) :=
  smulOperator _ (Φ.unit S) (Φ.parity_unit S)

/-- The identification of the sections with the functions. -/
abbrev toFunctions (S : Supermanifold.{u}) : Operator (Φ.space S) (functionsSheaf S) :=
  (Φ.isFreeOn_unit S).coordinateOperator (Φ.parity_unit S)

theorem ofFunctions_toFunctions (U : Opens S.space) (x : (Φ.space S).sections U) :
    (Φ.ofFunctions S).app U ((Φ.toFunctions S).app U x) = x :=
  (Φ.isFreeOn_unit S).coordinate_smul x

theorem toFunctions_ofFunctions (U : Opens S.space) (a : (functionsSheaf S).sections U) :
    (Φ.toFunctions S).app U ((Φ.ofFunctions S).app U a) = a :=
  ((Φ.isFreeOn_unit S).bijective U).1 (Φ.ofFunctions_toFunctions U _)

/-- The product of the family with itself, for which the unit is neutral. -/
def product (S : Supermanifold.{u}) : Bilinear (Φ.space S) (Φ.space S) (Φ.space S) :=
  ((mulBilinear S).precomp (Φ.toFunctions S) (Φ.toFunctions S)).postcomp (Φ.ofFunctions S)

theorem isTensor_product (S : Supermanifold.{u}) : (Φ.product S).IsTensor :=
  (isTensor_mulBilinear S).congr (K := Φ.toFunctions S) (K₁ := Φ.ofFunctions S)
    (K' := Φ.toFunctions S) (K₁' := Φ.ofFunctions S) (L := Φ.ofFunctions S) (L₁ := Φ.toFunctions S)
    Φ.ofFunctions_toFunctions Φ.toFunctions_ofFunctions Φ.ofFunctions_toFunctions
    Φ.toFunctions_ofFunctions Φ.toFunctions_ofFunctions Φ.ofFunctions_toFunctions fun _ _ _ => rfl

theorem product_unit (U : Opens S.space) (x : (Φ.space S).sections U) :
    (Φ.product S).app U ((Φ.space S).restrict le_top (Φ.unit S)) x = x := by
  refine Eq.trans (congrArg ((Φ.ofFunctions S).app U) ?_) (Φ.ofFunctions_toFunctions U x)
  exact (congrArg ((mulBilinear S).app U · _) ((Φ.isFreeOn_unit S).coordinate_self U)).trans
    (one_mul (show S.functions U from (Φ.toFunctions S).app U x))

/-- **The family is its own tensor square**, by exactly one product for which the unit is
neutral. -/
theorem existsUnique_product (S : Supermanifold.{u}) :
    ∃! m : Bilinear (Φ.space S) (Φ.space S) (Φ.space S), m.IsTensor ∧
      ∀ U x, m.app U ((Φ.space S).restrict le_top (Φ.unit S)) x = x := by
  refine ⟨Φ.product S, ⟨Φ.isTensor_product S, Φ.product_unit⟩, fun m hm => ?_⟩
  refine Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  rw [← (Φ.isFreeOn_unit S).coordinate_smul x, m.app_smul_left, hm.2, Bilinear.app_smul_left,
    Φ.product_unit]

/-- The same theory with the opposite units. -/
def neg : EuclideanFieldTheory n I X where
  __ := Φ
  unit S := -Φ.unit S
  isFreeOn_unit S U := by
    let := functionsTopology S U
    refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
      ((Homeomorph.neg ((Φ.space S).sections U)).isHomeomorph.comp (Φ.isFreeOn_unit S U))
    exact ((congrArg (a • ·) (_root_.map_neg _ _)).trans (smul_neg a _)).symm
  map_unit f := (_root_.map_neg _ _).trans (congrArg Neg.neg (Φ.map_unit f))

/-- It has the same values. -/
theorem neg_onPath (P : OddPath I X S) : Φ.neg.onPath P = Φ.onPath P := by
  let x := OddFamily.frameSection (EuclideanBordism.single P).isProperMap n
    (EuclideanBordism.singleFrame P) rfl
  have hu : Φ.neg.unitOn (⊤ : Opens S.space) = -Φ.unitOn ⊤ := _root_.map_neg _ _
  have h := Φ.neg.scalar_smul_unitOn (B := .single P) x
  have h' := Φ.scalar_smul_unitOn (B := .single P) x
  rw [← scalar_single, ← scalar_single]
  refine Φ.smul_unitOn_injective ⊤ (neg_injective ?_)
  exact (smul_neg _ _).symm.trans <| (congrArg (_ • ·) hu).symm.trans <| h.trans <|
    (congrArg ((Φ.act _).app ⊤ x) hu).trans <| (_root_.map_neg _ _).trans (congrArg Neg.neg h'.symm)

/-- Over a point a generator of a family is not its own negative. -/
theorem _root_.Supermanifold.ModuleSheaf.IsFreeOn.ne_neg {V : ModuleSheaf pointSupermanifold}
    {v : V.sections ⊤} (hv : V.IsFreeOn v) : v ≠ -v := fun h => by
  have e : (1 : pointSupermanifold.functions ⊤) = -1 := by
    refine (hv.bijective ⊤).1 ((one_smul (pointSupermanifold.functions ⊤) _).trans (Eq.trans ?_
      (neg_one_smul (pointSupermanifold.functions ⊤) _).symm))
    rwa [V.restrict_refl]
  have e' := (map_one pointFunctionsEquiv).symm.trans ((congrArg pointFunctionsEquiv e).trans
    ((_root_.map_neg pointFunctionsEquiv 1).trans (congrArg Neg.neg (map_one pointFunctionsEquiv))))
  norm_num at e'

theorem neg_ne {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (Φ : EuclideanFieldTheory n I X) : Φ ≠ Φ.neg := fun h => (Φ.isFreeOn_unit _).ne_neg <| eq_of_heq
  (Sigma.mk.inj (congrArg (fun Ψ : EuclideanFieldTheory n I X =>
    (⟨_, Ψ.unit _⟩ : Σ V : ModuleSheaf pointSupermanifold, V.sections ⊤)) h)).2

end Supermanifold.EuclideanFieldTheory

end
