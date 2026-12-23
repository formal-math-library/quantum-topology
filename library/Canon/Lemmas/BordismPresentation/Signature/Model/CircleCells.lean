/-
The data and the oriented classes of the circle in a bicategory whose cells are bordisms.
-/
import Canon.Bordism.SignatureCircle
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.Bordism.CircleTwistProfile
import Canon.Lemmas.Bordism.SignatureBallHom
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cells of the circle in a bicategory of bordisms

For an arbitrary symmetric monoidal bicategory whose cells are bordisms, every pair of pants and
disc with standard models on an object over the circle have classes of bordisms which are an
associator, two unitors, a braiding and a Dehn twist: 2-cells over these classes are cells of the
circle.  In a componentwise-signature bordism bicategory such a pair of pants and disc exist with
balls as bounding 3-manifolds, over a circle bounded by a disc.

## Main results

* `BordismPresentation.Signature.exists_isDehnTwist`: every product over the circle has a class
  of a Dehn twist.
* `BordismPresentation.Signature.exists_isCircleCells_of_classes`: the five classes.
* `BordismPresentation.Signature.exists_circle_data`: the object, the pair of pants and the disc.
-/

open CategoryTheory Bicategory Set Function Bordism BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation.Signature

/-- Every product over the circle has a class of a positive Dehn twist. -/
theorem exists_isDehnTwist {M : ClosedOrientedManifold 1} (hM : M = circle) {S : BordismB M M}
    (hS : ∃ c, IsProduct S id c) : ∃ a : TwoBordism.Class S S, a.IsDehnTwist := by
  subst hM
  obtain ⟨c, hc⟩ := hS
  obtain ⟨g, hg, g0, g1⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ t in 𝓝 0, g t = 0) ∧
      ∀ᶠ t in 𝓝 1, g t = 1 :=
    ⟨fun t => Real.smoothTransition (3 * t - 1),
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun t ht =>
        Real.smoothTransition.zero_of_nonpos (by linarith),
      (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun t ht =>
        Real.smoothTransition.one_of_one_le (by linarith)⟩
  obtain ⟨D, hD, -⟩ := exists_twist_of_profile hg g0 g1
  -- transport the twist of the cylinder along the chart
  let e : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S.carrier :=
    (cylinderDiffeomorph circle).trans c
  have he : ((cylinder circle).orientation).Preserves S.orientation e := by
    have h := (isProduct_cylinderChart circle).1.diffeomorph_symm
    exact h.diffeomorph_trans hc.1
  have hin : ∀ q, e ((cylinder circle).inCollar q) = S.inCollar q := fun q => by
    rw [(isProduct_cylinderChart circle).collars_eq.1, hc.collars_eq.1]
    exact congrArg c ((cylinderDiffeomorph circle).apply_symm_apply _)
  have hout : ∀ q, e ((cylinder circle).outCollar q) = S.outCollar q := fun q => by
    rw [show (cylinder circle).outCollar q = (cylinder circle).outCollar (q.1, id q.2) from rfl,
      (isProduct_cylinderChart circle).collars_eq.2,
      show S.outCollar q = S.outCollar (q.1, id q.2) from rfl, hc.collars_eq.2]
    exact congrArg c ((cylinderDiffeomorph circle).apply_symm_apply _)
  let E : CollarDiffeo (cylinder circle) S :=
    ⟨e, he, ⟨1, one_pos, fun q _ => hin q⟩, ⟨1, one_pos, fun q _ => hout q⟩⟩
  refine ⟨TwoBordism.Class.ofDiffeo ((E.symm.trans D).trans E), _,
    ⟨_, CollarDiffeo.preserves _, CollarDiffeo.inCollar _,
      CollarDiffeo.outCollar _, fun _ => rfl, rfl⟩,
    fun (a : ℝ) (w : Circle) => Circle.exp a * w, id, c, g, ⟨rfl, HEq.rfl⟩, hc, hg, g0, g1,
    fun u x => ?_⟩
  change e (D (e.symm (c (u, x)))) = _
  rw [show e.symm (c (u, x)) = (cylinderDiffeomorph circle).symm (u, x) from
    congrArg (cylinderDiffeomorph circle).symm (c.symm_apply_apply _)]
  exact (congrArg e (hD u x)).trans
    (congrArg c ((cylinderDiffeomorph circle).apply_symm_apply _))

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}

/-- Over every pair of pants and disc with standard models there are five classes of bordisms
such that 2-cells over them are cells of the circle. -/
theorem exists_isCircleCells_of_classes (K : MonoidalCells 1 M obj hom hom₂) {A : M.carrier}
    (hA : obj A = circle) {m : M.monoidal.tensorObj A A ⟶ A} {ι : (hom m).carrier → ℂ}
    (hm : IsPantsModel (hom m) ι) {u : M.monoidal.tensorUnit.unit ⟶ A}
    {κ : (hom u).carrier → ℂ} (hu : IsDiscModel (hom u) κ) :
    ∃ (a : TwoBordism.Class (hom (M.monoidal.tensorHom m (𝟙 A) ≫ m))
        (hom (M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m)))
      (b : TwoBordism.Class (hom (M.monoidal.tensorHom u (𝟙 A) ≫ m))
        (hom (M.monoidal.tensorUnit.lApp A)))
      (c : TwoBordism.Class (hom (M.monoidal.tensorHom (𝟙 A) u ≫ m))
        (hom (M.monoidal.tensorUnit.rApp A)))
      (d : TwoBordism.Class (hom m) (hom (M.symmetric.braiding.bApp A A ≫ m)))
      (t : TwoBordism.Class (hom (𝟙 A)) (hom (𝟙 A))),
      ∀ (α : M.monoidal.tensorHom m (𝟙 A) ≫ m ⟶
          M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m)
        (l : M.monoidal.tensorHom u (𝟙 A) ≫ m ⟶ M.monoidal.tensorUnit.lApp A)
        (r : M.monoidal.tensorHom (𝟙 A) u ≫ m ⟶ M.monoidal.tensorUnit.rApp A)
        (β : m ⟶ M.symmetric.braiding.bApp A A ≫ m) (θ : 𝟙 A ⟶ 𝟙 A),
        hom₂ α = a → hom₂ l = b → hom₂ r = c → hom₂ β = d → hom₂ θ = t →
          K.IsCircleCells m ι κ α l r β θ := by
  obtain ⟨σ, hσ⟩ := hm.exists_reflection
  obtain ⟨δ, hδ⟩ := hu.exists_reflection
  have hT := K.obj_monoidal.1 A A
  obtain ⟨a, ha⟩ := exists_associator_class hm hσ (K.hom_id A) hT (K.obj_monoidal.1 _ A)
    (K.obj_monoidal.1 A _) (K.hom_assoc A A A).1 (K.hom_tensor m (𝟙 A)) (K.hom_tensor (𝟙 A) m)
    (K.isGluing (M.monoidal.tensorHom m (𝟙 A)) m) (K.isGluing (M.monoidal.tensorHom (𝟙 A) m) m)
    (K.isGluing (M.monoidal.assocApp A A A) (M.monoidal.tensorHom (𝟙 A) m ≫ m))
  obtain ⟨b, hb⟩ := exists_leftUnitor_class hm hσ hu hδ (K.hom_id A) hT (K.obj_monoidal.1 _ A)
    (K.hom_leftUnitor A).1 (K.hom_tensor u (𝟙 A))
    (K.isGluing (M.monoidal.tensorHom u (𝟙 A)) m)
  obtain ⟨c, hc⟩ := exists_rightUnitor_class hm hσ hu hδ (K.hom_id A) hT (K.obj_monoidal.1 A _)
    (K.hom_rightUnitor A).1 (K.hom_tensor (𝟙 A) u)
    (K.isGluing (M.monoidal.tensorHom (𝟙 A) u) m)
  obtain ⟨d, f, cd, ψ, hf, hd, hψ⟩ := exists_braiding_class hm hT (K.hom_braiding A A).1
    (K.isGluing (M.symmetric.braiding.bApp A A) m)
  obtain ⟨t, ht⟩ := exists_isDehnTwist hA (K.hom_id A)
  refine ⟨a, b, c, d, t, fun α l r β θ eα el er eβ eθ => ?_⟩
  subst eα el er eβ eθ
  exact ⟨hm, hu, σ, δ, hσ, hδ, ha, hb, hc, ⟨f, cd, ψ, hf, hd, hψ⟩, ht⟩

/-- A boundary whose manifold and bounded manifold are connected is componentwise. -/
theorem isComponentwise_outEnd_of_connected {N : ClosedOrientedManifold 1}
    (W : BordismB (ClosedOrientedManifold.empty 1) N) [ConnectedSpace N.carrier]
    [ConnectedSpace W.carrier] : IsComponentwise W.outEnd :=
  ⟨fun w => ⟨Classical.arbitrary _, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩,
    fun x y _ => by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩

open ComponentwiseSignatureBordismBicategory in
/-- In every componentwise-signature bordism bicategory there are a circle bounded by a disc, a
pair of pants on it and a disc into it, with standard models and balls as bounding 3-manifolds. -/
theorem exists_circle_data (B : ComponentwiseSignatureBordismBicategory) :
    ∃ (A : B.toSymMonBicat.carrier) (m : B.toSymMonBicat.monoidal.tensorObj A A ⟶ A)
      (u : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ A) (ι : (B.hom m).bordism.carrier → ℂ)
      (κ : (B.hom u).bordism.carrier → ℂ),
      (B.obj A).manifold = circle ∧ IsCirclePseudomonoid.IsDiscBounded (B.obj A) ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom m) ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom u) ∧
      IsPantsModel (B.hom m).bordism ι ∧ IsDiscModel (B.hom u).bordism κ := by
  obtain ⟨κ₀, hκ₀⟩ := disc_spec
  have e : disc.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    hκ₀.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hκ₀.2.1)
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace disc.carrier := e.contractibleSpace
  have := connectedSpace_circle
  obtain ⟨A, hA⟩ := B.obj.surjective ⟨circle, disc, isComponentwise_outEnd_of_connected disc⟩
  have hAm : (B.obj A).manifold = circle := by rw [hA]
  have hAd : IsCirclePseudomonoid.IsDiscBounded (B.obj A) := hA ▸ ⟨e⟩
  obtain ⟨eA⟩ := hAd
  obtain ⟨f₁, hf₁, hb₁⟩ := exists_ballHom (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)
    (B.obj A) B.cells.obj_unit hAm eA (W := disc) (BordismB.Equiv.refl disc)
  have hsum := (B.obj_tensor A A).1
  have hT : (B.obj (B.toSymMonBicat.monoidal.tensorObj A A)).manifold = circle.sum circle := by
    rw [B.cells.obj_tensor, hAm]
  obtain ⟨ι₀, hι₀⟩ := pants_spec
  have := connectedSpace_pants
  obtain ⟨f₂, hf₂, hb₂⟩ := exists_pantsBallHom (B.obj (B.toSymMonBicat.monoidal.tensorObj A A))
    (B.obj A) hT hAm eA eA hsum.2.2.1.1.contMDiff.continuous hsum.2.2.2.1.contMDiff.continuous
    hsum.1.1 hsum.1.2 hsum.2.1 eA (W := pants) genus_pants
  obtain ⟨m, rfl⟩ := B.hom.surjective f₂
  obtain ⟨u, rfl⟩ := B.hom.surjective f₁
  have hc : ∀ {M N M' N' : ClosedOrientedManifold 1} (W : BordismB M N) (W' : BordismB M' N')
      (ι : W'.carrier → ℂ), M = M' → N = N' → HEq W W' → ∃ ι' : W.carrier → ℂ, HEq ι' ι := by
    rintro _ _ _ _ W W' ι rfl rfl h
    obtain rfl := eq_of_heq h
    exact ⟨ι, HEq.rfl⟩
  obtain ⟨ι, hι⟩ := hc _ _ ι₀ hT hAm hf₂
  obtain ⟨κ, hκ⟩ := hc _ _ κ₀ B.cells.obj_unit hAm hf₁
  exact ⟨A, m, u, ι, κ, hAm, ⟨eA⟩, hb₂, hb₁, ⟨hT, hAm, pants, ι₀, hι₀, hf₂, hι⟩,
    B.cells.obj_unit, hAm, disc, κ₀, hκ₀, hf₁, hκ⟩

end BordismPresentation.Signature
