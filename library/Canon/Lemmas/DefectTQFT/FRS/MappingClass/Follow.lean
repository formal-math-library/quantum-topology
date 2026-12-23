/-
An isomorphism of world sheets followed by an isotopy that keeps the decoration.
-/
import Canon.DefectTQFT.FRS.Isotopy
import Canon.Lemmas.DefectTQFT.FRS.Transport.Differential
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryEquation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Isomorphisms followed by isotopies

An isotopy of a world sheet which starts at the identity and fixes the insertion points and the
directions of the bulk insertions keeps all the decoration.  An isomorphism followed by it is a
smooth family of isomorphisms.

## Main results

* `DefectTQFT.FRS.WorldSheet.exists_follow`: the family.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- An orientation preserving diffeomorphism keeps the directions along the boundary at the
boundary points which it fixes. -/
theorem exists_mfderiv_eq_smul_of_boundary {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 2) Y} {ψ : Y ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y} (ho : o.Preserves o ψ) {y : Y}
    (hy : y ∈ (𝓡∂ 2).boundary Y) (hfix : ψ y = y) {v : TangentSpace (𝓡∂ 2) y}
    (hv : tangentCoord v 0 = 0) :
    ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v) = c • tangentCoord v := by
  obtain ⟨q, -, -, -, -, -, hq, hq0, hqb, hqr, -⟩ := Manifold.exists_boundaryEquation Y
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isBoundaryPositive o y
  obtain ⟨a, ha, hav⟩ := exists_coord_mfderiv ψ hq hq0 hqb hqr hy
  have key : ∀ u : TangentSpace (𝓡∂ 2) y, tangentCoord u 0 = 0 → 0 < σ * tangentCoord u 1 →
      0 < σ * tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y u) 1 := fun u hu hpos => by
    have h := (isBoundaryPositive_map_iff ho hq hq0 hqb hqr hy).2 ((hσ u).2 ⟨hu, hpos⟩)
    have hz : ∀ (z : Y) (x : EuclideanSpace ℝ (Fin 2)), z = y → IsBoundaryPositive o z x →
        0 < σ * x 1 := by
      rintro z x rfl hz
      exact ((hσ x).1 hz).2
    exact hz _ _ hfix h
  by_cases h1 : tangentCoord v 1 = 0
  · have hv0 : v = 0 := PiLp.ext fun i => by
      fin_cases i
      exacts [hv, h1]
    refine ⟨1, one_pos, ?_⟩
    subst hv0
    exact ((mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y).map_zero).trans (smul_zero (1 : ℝ)).symm
  have hpos : 0 < tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v) 1 / tangentCoord v 1 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hσ0 h1) with h | h
    · have h2 := key (-v) (show -(tangentCoord v 0) = 0 by rw [hv, neg_zero])
        (show 0 < σ * -(tangentCoord v 1) by linarith)
      rw [show mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y (-v) = -(mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v) from
        map_neg (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y) v] at h2
      replace h2 : 0 < σ * -(tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v) 1) := h2
      have h3 := div_pos_of_neg_of_neg (show σ * tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v) 1 < 0
        by linarith) h
      rwa [mul_div_mul_left _ _ hσ0] at h3
    · have h3 := div_pos (key v hv h) h
      rwa [mul_div_mul_left _ _ hσ0] at h3
  refine ⟨_, hpos, PiLp.ext fun i => ?_⟩
  fin_cases i
  · exact (hav v).trans (by simp [hv])
  · exact (div_mul_cancel₀ _ h1).symm

namespace WorldSheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- An isotopy of diffeomorphisms which fixes the boundary insertions keeps the labels of the
segments. -/
theorem segmentLabel_eq_of_isotopy {ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × Y.carrier => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞)
    (hbdry : ∀ t b, ψ t (Y.bdryPt b) = Y.bdryPt b) (t : ℝ)
    (y z : ↥((𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt)) (h : ψ t y.1 = z.1) :
    Y.segmentLabel z = Y.segmentLabel y := by
  have hmem : ∀ s, ψ s y.1 ∈ (𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt := fun s => by
    refine ⟨?_, ?_⟩
    · exact (IsLocalDiffeomorph.preimage_boundary (by simp) (ψ s).isLocalDiffeomorph).ge y.2.1
    · rintro ⟨b, hb⟩
      exact y.2.2 ⟨b, (ψ s).injective ((hbdry s b).trans hb)⟩
  have hc : Continuous fun s => (⟨ψ s y.1, hmem s⟩ :
      ↥((𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt)) :=
    (hψ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have h1 := (Y.isLocallyConstant_segmentLabel.comp_continuous hc).apply_eq_of_preconnectedSpace t 0
  refine Eq.trans (congrArg Y.segmentLabel (Subtype.ext h.symm)) (h1.trans
    (congrArg Y.segmentLabel (Subtype.ext ?_)))
  show ψ 0 y.1 = y.1
  rw [h0]
  rfl

/-- **An isomorphism followed by an isotopy that keeps the decoration** is a family of
isomorphisms. -/
theorem exists_follow (f : Iso X Y) {ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × Y.carrier => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞)
    (hbulk : ∀ t b, ψ t (Y.bulkPt b) = Y.bulkPt b)
    (hvec : ∀ t b, ∃ c > (0 : ℝ),
      tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) (Y.bulkVec b)) =
        c • tangentCoord (Y.bulkVec b))
    (hbdry : ∀ t b, ψ t (Y.bdryPt b) = Y.bdryPt b) :
    ∃ F : ℝ → Iso X Y, F 0 = f ∧ (∀ t, (F t).toDiffeomorph = f.toDiffeomorph.trans (ψ t)) ∧
      (∀ t, (F t).bulkEquiv = f.bulkEquiv) ∧ ∀ t, (F t).bdryEquiv = f.bdryEquiv := by
  have ho := Y.orientation.preserves_of_diffeomorph_family ψ hψ h0
  -- vectors at the images of the insertions
  have hmul : ∀ t {y z : Y.carrier} {c : ℝ} {v u : EuclideanSpace ℝ (Fin 2)}, 0 < c → y = z →
      v = c • u → (∃ d > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) z u : EuclideanSpace ℝ (Fin 2)) =
        d • u) → ∃ d > (0 : ℝ),
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) y v : EuclideanSpace ℝ (Fin 2)) = d • u := by
    rintro t y _ c _ u hc rfl rfl ⟨d, hd, h⟩
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    rw [mul_smul, ← h]
    exact (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) y).map_smul c u
  let F : ℝ → Iso X Y := fun t =>
    { toDiffeomorph := f.toDiffeomorph.trans (ψ t)
      preserves := f.preserves.diffeomorph_trans (ho t)
      bulkEquiv := f.bulkEquiv
      map_bulkPt := fun b => (congrArg (ψ t) (f.map_bulkPt b)).trans (hbulk t _)
      map_bulkVec := fun b => by
        obtain ⟨c, hc, h⟩ := f.map_bulkVec b
        obtain ⟨d, hd, h'⟩ := hmul t hc (f.map_bulkPt b) h (hvec t _)
        exact ⟨d, hd, (mfderiv_comp_apply _ ((ψ t).mdifferentiable (by simp) _)
          (f.toDiffeomorph.mdifferentiable (by simp) _) _).trans h'⟩
      bulkLeft_eq := f.bulkLeft_eq
      bulkRight_eq := f.bulkRight_eq
      bulkField_eq := f.bulkField_eq
      bdryEquiv := f.bdryEquiv
      map_bdryPt := fun b => (congrArg (ψ t) (f.map_bdryPt b)).trans (hbdry t _)
      map_bdryVec := fun b => by
        obtain ⟨c, hc, h⟩ := f.map_bdryVec b
        obtain ⟨d, hd, h'⟩ := hmul t hc (f.map_bdryPt b) h (exists_mfderiv_eq_smul_of_boundary
          (ho t) (Y.bdryPt_boundary _) (hbdry t _) (Y.bdryVec_tangent _))
        exact ⟨d, hd, (mfderiv_comp_apply _ ((ψ t).mdifferentiable (by simp) _)
          (f.toDiffeomorph.mdifferentiable (by simp) _) _).trans h'⟩
      bdryColour_eq := f.bdryColour_eq
      bdrySource_eq := f.bdrySource_eq
      bdryTarget_eq := f.bdryTarget_eq
      bdryField_eq := f.bdryField_eq
      segmentLabel_eq := fun x y h => by
        have hz : f.toDiffeomorph x.1 ∈ (𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt := by
          refine ⟨(IsLocalDiffeomorph.preimage_boundary (by simp)
            f.toDiffeomorph.isLocalDiffeomorph).ge x.2.1, ?_⟩
          rintro ⟨b, hb⟩
          refine x.2.2 ⟨f.bdryEquiv.symm b, f.toDiffeomorph.injective ?_⟩
          exact (f.map_bdryPt _).trans ((congrArg Y.bdryPt (Equiv.apply_symm_apply _ b)).trans hb)
        exact (segmentLabel_eq_of_isotopy hψ h0 hbdry t ⟨_, hz⟩ y h).trans
          (f.segmentLabel_eq x ⟨_, hz⟩ rfl) }
  refine ⟨F, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have key : ∀ g : Iso X Y, g.toDiffeomorph = f.toDiffeomorph → g.bulkEquiv = f.bulkEquiv →
      g.bdryEquiv = f.bdryEquiv → g = f := by
    intro g h1 h2 h3
    cases g
    cases f
    cases h1
    cases h2
    cases h3
    rfl
  exact key _ (Diffeomorph.ext fun x => by
    show ψ 0 (f.toDiffeomorph x) = f.toDiffeomorph x
    rw [h0]
    rfl) rfl rfl

end WorldSheet

end DefectTQFT.FRS

end
