import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# Pictures in space under isotopies and linear maps

Pictures of isotopic closed graphs of space are isotopic ribbon graphs, a linear map that keeps
the orientation carries pictures to pictures, and a turn about a coordinate axis is an isotopy.

## Main results

* `Export.SpacePictures.isotopic_of_isIsotopic`
* `Export.SpacePictures.isPictureOf_map`
* `Export.SpacePictures.isIsotopic_map_turn`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Export.SpacePictures

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open RibbonSkein.OtherBridge

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space}
  {A B : InManifold V o₃}

/-- **Pictures of isotopic graphs of space are isotopic.** -/
theorem isotopic_of_isIsotopic (h : S.IsIsotopic S') (hA : IsPictureOf S A)
    (hB : IsPictureOf S' B) : RibbonSkein.EmbeddedRibbonGraph.Isotopic A B :=
  rel_of_isIsotopic (Relation.EqvGen.is_equivalence _)
    (fun P P' F hn hc h0 h1 hF =>
      (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
        ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic)
    (fun U => exists_upright_chart (o := o₃) U isOpen_univ (subset_univ _) (D₀ := id)
      contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
        rw [Manifold.Orientation.toOther_euclidean]
        exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x)
    h hA hB

/-- The differential of a linear map. -/
theorem mfderiv_linear (e : Space ≃L[ℝ] Space) (x : Space) :
    mfderiv (𝓡 3) (𝓡 3) (⇑e) x = (e : Space →L[ℝ] Space) := by
  rw [mfderiv_eq_fderiv, e.fderiv]

/-- A linear map keeps the orientation of space when its determinant is positive. -/
theorem preserves_linear (e : Space ≃L[ℝ] Space) (he : 0 < (e : Space →L[ℝ] Space).det) :
    Manifold.Orientation.Preserves o₃ o₃ e.toDiffeomorph := fun x => by
  rw [Manifold.Orientation.preservesAt_iff_other]
  have ho : ∀ y, (o₃).toFun y = Canon.euclideanOrientation 3 := fun y =>
    congrArg (fun O : Canon.ManifoldOrientation (𝓡 3) Space => O.orient y)
      (Manifold.Orientation.toOther_euclidean 3)
  rw [ho, ho]
  have hd : Canon.differential (𝓡 3) (𝓡 3) (⇑e.toDiffeomorph) x = (e : Space →L[ℝ] Space) :=
    mfderiv_eq_fderiv.trans e.fderiv
  rw [hd]
  exact (Canon.preservesOrientation_self_iff_det_pos _ _).2 he

/-- A linear map is an immersion. -/
theorem injective_mfderiv_linear (e : Space ≃L[ℝ] Space) (x : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (⇑e) x) := by
  rw [mfderiv_linear]
  exact e.injective

/-- The image of a graph of space under a linear map. -/
abbrev linearImage (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
    (e : Space ≃L[ℝ] Space) : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space :=
  T.map (f := (e : Space → Space)) e.contDiff.contMDiff e.injective (injective_mfderiv_linear e)

/-- **A linear map carries a picture to a picture.** -/
theorem isPictureOf_map (hA : IsPictureOf T A) (e : Space ≃L[ℝ] Space)
    (he : 0 < (e : Space →L[ℝ] Space).det) :
    IsPictureOf (linearImage T e) (A.mapDiffeomorph e.toDiffeomorph (preserves_linear e he)) := by
  have hcurve : ∀ a t, (linearImage T e).1.curve a t = e (T.1.curve a t) := fun a t =>
    T.1.curve_map e.contDiff.contMDiff e.injective (injective_mfderiv_linear e) a t
  have hvel : ∀ a, ∀ t ∈ T.1.domain a,
      ((linearImage T e).1.velocity a t : Space) = e (T.1.velocity a t) := fun a t ht =>
    (T.1.velocity_map e.contDiff.contMDiff e.injective (injective_mfderiv_linear e) a ht).trans (by rw [mfderiv_linear]; rfl)
  have hdom : ∀ a, (linearImage T e).1.domain a = T.1.domain a := by rintro (i | i) <;> rfl
  have hcol : ∀ a, (linearImage T e).1.strandColour a = T.1.strandColour a := by
    rintro (i | i) <;> rfl
  have hd : ∀ x v : Space, (mfderiv (𝓡 3) (𝓡 3) (⇑e.toDiffeomorph) x v : Space) = e v :=
    fun x v => by
      rw [show (⇑e.toDiffeomorph : Space → Space) = ⇑e from rfl, mfderiv_linear]
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show e '' A.carrier = _
    rw [hA.carrier_eq]
    exact (T.1.image_map e.contDiff.contMDiff e.injective (injective_mfderiv_linear e)).symm
  · show (fun w => (e ∘ w.1, w.2)) '' A.coupons = _
    rw [hA.coupons_eq]
    ext w
    constructor
    · rintro ⟨w₀, ⟨c, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨c, hc, ρ, fun q => congrArg e (hρ q), hρ'⟩
    · rintro ⟨c, hc, ρ, hρ, hρ'⟩
      exact ⟨(e.symm ∘ w.1, w.2), ⟨c, hc, ρ, fun q => (congrArg e.symm (hρ q)).trans
        (e.symm_apply_apply _), hρ'⟩, Prod.ext (funext fun q => by simp) rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hA.exists_strand z hz
    refine ⟨a, t, (hdom a).symm ▸ ht, r, hr, ?_, ?_, hz3.trans (hcol a).symm, ?_⟩
    · exact (congrArg e hz1).trans (hcurve a t).symm
    · exact (hd z.1 z.2.1).trans ((congrArg e hz2).trans ((map_smul e r _).trans
        (congrArg (r • ·) (hvel a t ht).symm)))
    · obtain ⟨hdim, hp⟩ := ((o₃).preservesAt_iff_other o₃ e.toDiffeomorph z.1).1
        (preserves_linear e he z.1)
      refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_)) ((hp _).1 hz4)
      simp only [Canon.frameMap, frame3]
      rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
        Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = k
      fin_cases k
      · rfl
      · refine (hd z.1 _).trans ?_
        refine ((congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
          (T.1.band_map e.contDiff.contMDiff e.injective (injective_mfderiv_linear e) a t)).trans
            ?_).symm
        show (mfderiv (𝓡 3) (𝓡 3) (⇑e) _ (T.1.band a t).2 : Space) = _
        rw [mfderiv_linear]
        rfl
      · rfl
  · intro a t ht r hr
    rw [hdom] at ht
    obtain ⟨n, hn⟩ := hA.strand_mem a t ht r hr
    refine ⟨e n, _, hn, sigma_tangent_ext (hcurve a t).symm ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (hcol a).symm)
    · exact (hd _ _).trans ((map_smul e r _).trans (congrArg (r • ·) (hvel a t ht).symm))
    · exact hd _ _

/-- **A turn about a coordinate axis is an isotopy.** -/
theorem isIsotopic_map_turn (e : Space ≃L[ℝ] Space) (i j : Fin 3) (hij : i ≠ j)
    (he : ∀ p, e p = p + ((-p i - p j) • EuclideanSpace.single i (1 : ℝ) +
      (p i - p j) • EuclideanSpace.single j (1 : ℝ))) :
    T.IsIsotopic (linearImage T e) := by
  set a : ℝ → ℝ := fun s => Real.pi / 2 * Real.smoothTransition s
  set g : ℝ → Space → Space := fun s p =>
    p + ((Real.cos (a s) * p i - Real.sin (a s) * p j - p i) • EuclideanSpace.single i (1 : ℝ) +
      (Real.sin (a s) * p i + Real.cos (a s) * p j - p j) • EuclideanSpace.single j (1 : ℝ))
  have hlin : ∀ s, IsLinearMap ℝ (g s) := fun s => ⟨fun x y => by
    simp only [g, PiLp.add_apply]
    module, fun c x => by
    simp only [g, PiLp.smul_apply, smul_eq_mul]
    module⟩
  have hinj : ∀ s, Injective (g s) := fun s x y h => by
    have hi := congrArg (fun z : Space => z i) h
    have hj := congrArg (fun z : Space => z j) h
    simp [g, hij, hij.symm] at hi hj
    have hc := Real.sin_sq_add_cos_sq (a s)
    ext k
    by_cases hki : k = i
    · subst hki
      linear_combination Real.cos (a s) * hi + Real.sin (a s) * hj - (x k - y k) * hc
    · by_cases hkj : k = j
      · subst hkj
        linear_combination -Real.sin (a s) * hi + Real.cos (a s) * hj - (x k - y k) * hc
      · simpa [g, hki, hkj] using congrArg (fun z : Space => z k) h
  have hsm : ∀ s, mfderiv (𝓡 3) (𝓡 3) (g s) = fun _ =>
      LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (hlin s)) := fun s => funext fun x => by
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (hlin s))).fderiv
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => g p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    simp only [g, a]
    fun_prop
  have h := ClosedEmbeddedRibbonGraph.isIsotopic_map T hg hinj
    (fun s x => by rw [hsm]; exact hinj s) (fun x => by simp [g, a])
  have key : ∀ (u : Space → Space) (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (hui : Injective u)
      (hum : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) u x)), u = e →
      T.IsIsotopic (T.map hu hui hum) → T.IsIsotopic (linearImage T e) := by
    rintro u hu hui hum rfl h'
    exact h'
  refine key _ _ _ _ (funext fun p => ?_) h
  rw [he]
  simp [g, a, sub_eq_add_neg, add_comm]

end Export.SpacePictures

end
