/-
The first sector of the triangle identity on the evaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.ScalarHorizontal
import Canon.Lemmas.ConformalNet.Dual.UnitFusion

/-!
# The evaluation padded on its black side, and the first sector of the triangle

The evaluation does not see the black side of an interval, so padded there it is its tensor
product with the identity of the trivial net. Hence a sector of the evaluation tensored with one
from that identity to a scalar fusion is the horizontal fusion of the two.

## Main results

* `ConformalNet.Net.IsEvaluation.map_congr`: only the white side matters.
* `ConformalNet.Net.IsEvaluation.exists_tensorProduct_padded`: the padded evaluation.
* `ConformalNet.Net.IsEvaluation.exists_triangleFirst`: the sector `U₁`.
-/

open VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

attribute [local instance] TensorUnit.nontrivial_scalarAlgebra

open BiInterval (standard)

variable {A T : Net} {τ : Net.TensorProduct A A.reverse T} {r : BicolouredNet T Net.trivial}

/-- The inclusion of an interval in itself padded on the black side. -/
def BiInterval.blackPadIncl (I : BiInterval) (b : ℝ≥0) : BiInterval.Emb I (I.pad 0 b) :=
  BiInterval.Emb.incl (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ I.lo by simp)
    (show I.hi ≤ I.hi + (b : ℝ) from le_add_of_nonneg_right b.coe_nonneg)

namespace Net

/-- Embeddings that agree on the white side have the same map under the evaluation. -/
theorem IsEvaluation.map_congr (hr : IsEvaluation τ r) {I J : BiInterval}
    {f g : BiInterval.Emb I J}
    (h : ∀ u : I.toInterval.carrier, (u : ℝ) ≤ 0 → (f.toFun u : ℝ) = g.toFun u)
    (x : (r.alg I).Elements) :
    r.map f x = r.map g x := by
  obtain ⟨e, hb, hnat, -, -⟩ := hr
  refine (hb J).1 ?_
  show e J (r.map f x) = e J (r.map g x)
  rw [hnat f g.whiteDouble (fun u v hu =>
      ⟨fun e₁ => ((BiInterval.Emb.isWhiteDouble_whiteDouble g u v hu).1 e₁).trans (h u hu).symm,
        fun e₁ => ((BiInterval.Emb.isWhiteDouble_whiteDouble g u v hu).2 e₁).trans
          (congrArg Neg.neg (h u hu).symm)⟩),
    hnat g g.whiteDouble (BiInterval.Emb.isWhiteDouble_whiteDouble g)]

/-- Padding on the black side does not enlarge the evaluation. -/
theorem IsEvaluation.surjective_map_blackPadIncl (hr : IsEvaluation τ r) (I : BiInterval)
    (b : ℝ≥0) : Function.Surjective (r.map (I.blackPadIncl b)) := by
  obtain ⟨e, hb, hnat, -, -⟩ := hr
  intro y
  let back : BiInterval.Emb (I.pad 0 b).mirrorWhite I.mirrorWhite :=
    BiInterval.Emb.incl (show I.lo ≤ I.lo - ((0 : ℝ≥0) : ℝ) by simp)
      (show -(I.lo - ((0 : ℝ≥0) : ℝ)) ≤ -I.lo by simp)
  obtain ⟨w, hw⟩ := (hb I).2 ((BicolouredNet.identity A).map back (e _ y))
  refine ⟨w, (hb _).1 ?_⟩
  show e _ (r.map _ w) = e _ y
  let fwd : BiInterval.Emb I.mirrorWhite (I.pad 0 b).mirrorWhite :=
    BiInterval.Emb.incl (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ I.lo by simp)
      (show -I.lo ≤ -(I.lo - ((0 : ℝ≥0) : ℝ)) by simp)
  rw [hnat (I.blackPadIncl b) fwd (fun u v _ => ⟨fun h => h, fun h => h⟩)]
  refine (congrArg ((BicolouredNet.identity A).map fwd) hw).trans ?_
  rw [← (BicolouredNet.identity A).map_comp]
  exact (congrArg (fun k => (BicolouredNet.identity A).map k (e _ y))
    (BiInterval.Emb.ext (funext fun u => rfl) : fwd.comp back = BiInterval.Emb.id _)).trans
      ((BicolouredNet.identity A).map_id _ _)

/-- **The evaluation padded on the black side** is its tensor product with the identity of the
trivial net. -/
theorem IsEvaluation.exists_tensorProduct_padded (hr : IsEvaluation τ r) (b : ℝ≥0) :
    ∃ tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft Net.trivial) r
        (BicolouredNet.identity Net.trivial) (r.padded 0 b),
      ∀ I x, tp.iso I (r.map (I.blackPadIncl b) x) = leftFactor _ x := by
  have hj : ∀ I : BiInterval, Function.Bijective (r.map (I.blackPadIncl b)) := fun I =>
    ⟨r.map_injective _, hr.surjective_map_blackPadIncl I b⟩
  choose π hπ using fun I : BiInterval =>
    ((r.map_oriented (I.blackPadIncl b)).toNormalStarAlgHom rfl).exists_inverse (hj I)
  have hπj : ∀ I x, π I (r.map (I.blackPadIncl b) x) = x := fun I x =>
    congrArg (fun f => f x) (hπ I).1
  have hjπ : ∀ I y, r.map (I.blackPadIncl b) (π I y) = y := fun I y =>
    congrArg (fun f => f y) (hπ I).2
  let iso : ∀ I : BiInterval, NormalStarAlgHom ((r.padded 0 b).alg I).alg
      (spatialTensor (r.alg I).alg ((BicolouredNet.identity Net.trivial).alg I).alg) := fun I =>
    (leftFactorHom (r.alg I).alg scalarAlgebra.alg).comp (π I)
  have hiso : ∀ I x, iso I (r.map (I.blackPadIncl b) x) = leftFactor _ x := fun I x =>
    congrArg (leftFactor scalarAlgebra.alg) (hπj I x)
  have hsm : ∀ {M M' : VonNeumannAlgCat.{0}} (φ : M.Elements →ₗ[ℂ] M'.Elements), φ 1 = 1 →
      ∀ c : ℂ, φ (c • 1) = c • 1 := fun φ h c => by rw [φ.map_smul, h]
  have hscalar : ∀ I (c : ℂ), π I (c • 1) = c • 1 := fun I c => by
    rw [map_smul, _root_.map_one]
  have hb₁ : ∀ I, Function.Bijective (iso I).toStarAlgHom := fun I =>
    Function.Bijective.comp (g := leftFactorHom (r.alg I).alg scalarAlgebra.alg)
      ⟨injective_leftFactorHom, surjective_leftFactorHom TensorUnit.isScalar_scalarAlgebra⟩
      ⟨Function.LeftInverse.injective (g := r.map (I.blackPadIncl b)) (hjπ I),
        fun x => ⟨_, hπj I x⟩⟩
  refine ⟨{
    iso := iso
    bijective := hb₁
    map_left := fun {I J} f z x hz => ?_
    map_right := fun {I J} f z y hz => ?_
    white_left := fun {K I} g z x hz => ?_
    white_right := fun {K I} g z y hz => ?_
    black_left := fun {K I} g z x hz => ?_
    black_right := fun {K I} g z y hz => ?_ }, hiso⟩
  · obtain rfl : z = r.map (I.blackPadIncl b) x := (hb₁ I).1 (hz.trans (hiso I x).symm)
    show iso J (r.map (f.pad 0 b) (r.map (I.blackPadIncl b) x)) = _
    rw [← r.map_comp]
    refine (congrArg (iso J) (hr.map_congr (g := (J.blackPadIncl b).comp f)
      (fun (u : I.toInterval.carrier) hu => ?_) x)).trans ?_
    · refine (BiInterval.Emb.pad_apply_nonpos (a := 0) (b := b) f _ u hu ?_).trans ?_
      · show (u : ℝ) = u - ((0 : ℝ≥0) : ℝ)
        simp
      · show (f.toFun u : ℝ) - ((0 : ℝ≥0) : ℝ) = f.toFun u
        simp
    · rw [r.map_comp]
      exact hiso J _
  · obtain ⟨c, hc, rfl⟩ := TensorUnit.eq_smul_one_of_leftFactor
      (hz : leftFactor scalarAlgebra.alg (π I z) = rightFactor (r.alg I).alg y)
    have hz' : (z : (r.alg (I.pad 0 b)).Elements) = c • 1 :=
      (hjπ I z).symm.trans ((congrArg (r.map (I.blackPadIncl b)) hc).trans
        (hsm _ (r.map_oriented _).map_one c))
    refine (congrArg (leftFactor scalarAlgebra.alg) ((congrArg (π J)
      ((congrArg (r.map (f.pad 0 b)) hz').trans (hsm _ (r.map_oriented _).map_one c))).trans
        (hscalar J c))).trans ?_
    exact (TensorUnit.leftFactor_smul_one c).trans
      (congrArg (rightFactor _) (hsm _ ((BicolouredNet.identity trivial).map_oriented f).map_one
          c).symm)
  · obtain rfl : z = x := injective_leftFactorHom hz
    show iso I (r.white (g.pad 0 b) z) = _
    rw [show g.pad 0 b = (I.blackPadIncl b).compWhite g from BiInterval.WhiteEmb.ext (funext
      fun u => Subtype.ext (show (g.toFun u : ℝ) - ((0 : ℝ≥0) : ℝ) = g.toFun u by simp)),
      r.map_white]
    exact hiso I _
  · obtain ⟨c, rfl, rfl⟩ := TensorUnit.eq_smul_one_of_leftFactor hz
    exact (congrArg (leftFactor scalarAlgebra.alg) ((congrArg (π I)
      (hsm _ (r.white_oriented (g.pad 0 b)).map_one c)).trans (hscalar I c))).trans
        ((TensorUnit.leftFactor_smul_one c).trans
          (congrArg (rightFactor _)
            (hsm _ ((BicolouredNet.identity trivial).white_oriented g).map_one c).symm))
  · obtain ⟨c, rfl, rfl⟩ := TensorUnit.eq_smul_one_of_rightFactor hz
    exact (congrArg (leftFactor scalarAlgebra.alg) ((congrArg (π I)
      (hsm _ (r.black_oriented (g.pad 0 b)).map_one c)).trans (hscalar I c))).trans
        (congrArg (leftFactor _) (hsm _ (r.black_oriented g).map_one c).symm)
  · obtain rfl : z = y := injective_rightFactorHom hz
    obtain ⟨c, rfl⟩ := TensorUnit.isScalar_scalarAlgebra z
    exact (congrArg (leftFactor scalarAlgebra.alg) ((congrArg (π I)
      (hsm _ (r.black_oriented (g.pad 0 b)).map_one c)).trans (hscalar I c))).trans
        ((TensorUnit.leftFactor_smul_one c).trans
          (congrArg (rightFactor _)
            (hsm _ ((BicolouredNet.identity trivial).black_oriented g).map_one c).symm))

/-- **The first sector of the triangle.** A sector `H` of the evaluation tensored with a sector
`K` from the identity of the trivial net to `G` is their horizontal fusion, from the evaluation
fused with the identity to a scalar fusion of the evaluation with `G`. -/
theorem IsEvaluation.exists_triangleFirst (hr : IsEvaluation τ r)
    {G : BicolouredNet trivial trivial}
    {Q : BicolouredNet T trivial}
    (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r G Q)
    (c : BicolouredNet.Fusion r G Q)
    (hc₁ : ∀ x, tpQ.iso standard (c.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hc₂ : ∀ y, tpQ.iso standard (c.right standard y) =
      rightFactor _ (G.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    (htriv : trivial.IsConformal) (hD : r.IsDefect) (hV : ∃ V : Sector r r, V.IsVacuum)
    (H : Sector r r) (K : Sector (BicolouredNet.identity trivial) G) :
    ∃ (tpX : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r
        (BicolouredNet.identity trivial) (r.padded 0 unitGap))
      (U₁ : Sector (r.padded 0 unitGap) Q)
      (U : U₁.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space),
      (∀ I x, tpX.iso I (r.map (I.blackPadIncl unitGap) x) = leftFactor _ x) ∧
        Sector.IsTensor tpX tpQ H K U₁ U ∧
          Sector.HasFusedHalves (BicolouredNet.rightUnitFusion htriv hD hV) c H K U₁ := by
  obtain ⟨tpX, htpX⟩ := hr.exists_tensorProduct_padded unitGap
  obtain ⟨U₁, U, hU⟩ := Sector.exists_tensorProduct tpX tpQ H K
  refine ⟨tpX, U₁, U, htpX, hU, hU.hasFusedHalves (fun x => ?_) (fun y => ?_) hc₁ hc₂⟩
  · show tpX.iso standard (r.map standard.leftIncl x) = _
    rw [show standard.leftIncl = (standard.blackPadIncl unitGap).comp
        (standard.leftPartIncl BiInterval.third_le_standard_hi) from
      BiInterval.Emb.ext (funext fun u => rfl), r.map_comp]
    exact htpX standard _
  · obtain ⟨z, rfl⟩ : ∃ z : ℂ, y = z • 1 := TensorUnit.isScalar_scalarAlgebra y
    show tpX.iso standard (r.black standard.rightUnit (z • 1)) = _
    rw [map_smul, (r.black_oriented _).map_one, map_smul,
      ((BicolouredNet.identity Net.trivial).map_oriented _).map_one, ←
          TensorUnit.leftFactor_smul_one]
    rw [← (r.map_oriented (standard.blackPadIncl unitGap)).map_one, ← map_smul]
    exact htpX standard _

end Net

end ConformalNet
