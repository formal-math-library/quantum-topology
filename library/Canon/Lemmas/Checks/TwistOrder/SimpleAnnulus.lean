/-
A simple element of a surface group runs round an annulus through the base point.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Simple elements and annuli through the base point

A simple element of the fundamental group of an oriented surface is conjugate, up to inversion, to
the core of an oriented annulus through the base point.

## Main results

* `Checks.TwistOrder.exists_annulus_of_isSimpleElement`
-/

open scoped Manifold ContDiff
open Function Set Topology
open Surface

noncomputable section

namespace Checks.TwistOrder

variable {S : Type*} [TopologicalSpace S] [T2Space S] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} [ChartedSpace H S] [IsManifold I ∞ S]

/-- A smoothly embedded open annulus contains an oriented closed annulus with the same core, up to
the direction of the core. -/
theorem exists_annulus_of_diffeomorph (o : Manifold.Orientation I S)
    {U : TopologicalSpace.Opens S} (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding e ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      ((∀ z, e (z, ⟨1 / 2, by norm_num⟩) = Ψ (z, 0)) ∨
        ∀ z, e (z, ⟨1 / 2, by norm_num⟩) = Ψ (z⁻¹, 0)) := by
  let b : Circle × ℝ → S := fun q => Ψ q
  have hbl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ b := fun q =>
    (Ψ.isLocalDiffeomorph q).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val U _)
  have hbi : Injective b := Subtype.val_injective.comp Ψ.injective
  have hbm : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℝ)) I b := hbl.contMDiff.mdifferentiable (by simp)
  let s : Icc (0 : ℝ) 1 → ℝ := fun t => (t : ℝ) - 1 / 2
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ s := contMDiff_subtypeVal_Icc.sub contMDiff_const
  have hso : (Manifold.Orientation.icc 0 1).Preserves Manifold.lineOrientation s := fun t =>
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      ((hasDerivAt_id (t : ℝ)).sub_const (1 / 2)) one_pos _).comp
      (Manifold.Orientation.preserves_subtypeVal_Icc t)
      ((hasDerivAt_id (t : ℝ)).sub_const (1 / 2)).differentiableAt.mdifferentiableAt
      ((contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero)
  -- an annulus from a smooth map of the circle that keeps or reverses the orientation
  have key : ∀ (v : Circle → Circle) (o' : Manifold.Orientation (𝓡 1) Circle),
      ContMDiff (𝓡 1) (𝓡 1) ∞ v → Injective v → circleOrientation.Preserves o' v →
      (o'.prod Manifold.lineOrientation).Preserves o b →
      ∃ e : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding e ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      ∀ z, e (z, ⟨1 / 2, by norm_num⟩) = Ψ (v z, 0) := by
    intro v o' hv hvi hvo hb
    have hj : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map v s) :=
      hv.prodMap hs
    have he : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ (b ∘ Prod.map v s) := hbl.contMDiff.comp hj
    refine ⟨b ∘ Prod.map v s, (he.continuous.isClosedEmbedding (hbi.comp (hvi.prodMap
      fun t t' h => Subtype.ext (sub_left_injective h)))).isEmbedding, he, fun p => ?_,
      fun z => ?_⟩
    · exact (hb _).comp (Manifold.Orientation.Preserves.prodMap hvo hso
        (hv.mdifferentiable (by simp)) (hs.mdifferentiable (by simp)) p) (hbm _)
        (hj.mdifferentiable (by simp) p)
    · show b (v z, 1 / 2 - 1 / 2) = _
      rw [sub_self]
  have hpre : ∀ o' : Manifold.Orientation I S,
      (circleOrientation.prod Manifold.lineOrientation).PreservesAt o' b (1, 0) →
      (circleOrientation.prod Manifold.lineOrientation).Preserves o' b := fun o' h p =>
    h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hbl x) (mem_univ _) (mem_univ p)
  rcases Manifold.Orientation.preservesAt_or_neg (circleOrientation.prod Manifold.lineOrientation) o
    ((hbl (1, 0)).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · obtain ⟨e, he, hes, heo, hec⟩ := key id circleOrientation contMDiff_id injective_id
      (fun x => Manifold.Orientation.preservesAt_id _ x) (hpre o h)
    exact ⟨e, he, hes, heo, .inl hec⟩
  · obtain ⟨e, he, hes, heo, hec⟩ := key (fun z => z⁻¹) (-circleOrientation)
      (contMDiff_inv (𝓡 1) ∞) inv_injective reverses_circleOrientation_inv fun p => by
        rw [Manifold.Orientation.neg_prod]
        have := hpre _ h p
        rwa [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg] at this
    exact ⟨e, he, hes, heo, .inr hec⟩

variable [BoundarylessManifold I S]

/-- **A simple element** is conjugate, up to inversion, to the core of an oriented annulus through
the base point. -/
theorem exists_annulus_of_isSimpleElement (o : Manifold.Orientation I S) {x₀ : S}
    {g : FundamentalGroup S x₀} (hg : IsSimpleElement g) :
    ∃ (e : Circle × Icc (0 : ℝ) 1 → S) (q : Path x₀ x₀), IsEmbedding e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      (∀ t : unitInterval, q t = e (Circle.exp (2 * Real.pi * t), ⟨1 / 2, by norm_num⟩)) ∧
      (IsConj g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ∨
        IsConj g⁻¹ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
  obtain ⟨U, Ψ, γ, hγ, hrep⟩ := FiniteOrderSimple.exists_smooth_annulus o hg
  obtain ⟨e, he, hsm, heo, hec⟩ := exists_annulus_of_diffeomorph o Ψ
  let c : C(Circle, S) := ⟨fun z => e (z, ⟨1 / 2, by norm_num⟩), he.continuous.comp (by fun_prop)⟩
  have hrep' : FundamentalGroup.RepresentsLoop g c ∨ FundamentalGroup.RepresentsLoop g⁻¹ c := by
    rcases hec with hec | hec
    · rwa [show c = γ from ContinuousMap.ext fun z => (hec z).trans (hγ z).symm]
    · have h : ∀ z, c z = γ z⁻¹ := fun z => (hec z).trans (hγ z⁻¹).symm
      exact hrep.symm.imp (fun h' => inv_inv g ▸ h'.inv h) fun h' => h'.inv h
  -- an isotopy that moves the core to the base point
  obtain ⟨p⟩ : Joined (c 1) x₀ := hrep'.elim (fun h => h.joined.symm) fun h => h.joined.symm
  obtain ⟨F, p', hF, hFs, hF0, hp', -⟩ := exists_isotopy_tracking o p
    fun _ => BoundarylessManifold.isInteriorPoint
  have h1 : F 1 (c 1) = x₀ := (hp' 1).symm.trans p'.target
  let c' : C(Circle, S) := (F 1 : C(S, S)).comp c
  have hcc' : c.Homotopic c' := ⟨⟨⟨fun w => F w.1 (c w.2), hFs.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (c.continuous.comp continuous_snd))⟩,
    fun z => by simp [hF0], fun z => rfl⟩⟩
  have hsmF := contMDiff_of_mem_diffeoGroup (hF 1)
  let q : Path x₀ x₀ := (FundamentalGroup.circleLoop c').cast h1.symm h1.symm
  have hq : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) c' :=
    FundamentalGroup.representsLoop_fromPath q c' fun t => rfl
  refine ⟨F 1 ∘ e, q, (F 1).isEmbedding.comp he, hsmF.comp hsm, fun x => ?_, fun t => rfl,
    hrep'.imp (fun h => (h.of_homotopic hcc').isConj hq) fun h => (h.of_homotopic hcc').isConj hq⟩
  exact ((hF 1).1.1.2.2 _).comp (heo x) (hsmF.mdifferentiableAt (by simp))
    (hsm.mdifferentiableAt (by simp))

end Checks.TwistOrder

end
