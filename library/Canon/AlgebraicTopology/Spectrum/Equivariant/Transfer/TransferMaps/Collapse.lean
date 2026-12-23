import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps.Induction
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.Wirthmuller.Continuity

/-!
# Smashing with a representation sphere, and the Wirthmüller collapse

For an orthogonal representation `V` of a group `K`, the functor `Y ↦ Y ∧ S^V` on orthogonal
`K`-spectra, with the maps induced by the origin `S^0 → S^V` and by `-1` on `V`. For a subgroup `H`
of a compact Lie group `G` and a slice, the Wirthmüller collapse from `G ⋉_H Y` to `Y ∧ S^L`.
-/

open CategoryTheory
open scoped Matrix Manifold ContDiff

universe u

noncomputable section

namespace ComplementaryLemmas

open OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

section Sphere

variable {K : Type} [Group K] [TopologicalSpace K] [LocallyCompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)

/-- The functor `Y ↦ Y ∧ S^V` on orthogonal `K`-spectra, for a representation `V = (ℝᵐ, ρ)`. -/
def sphereSmash : OrthogonalGSpectrum.{u} K ⥤ OrthogonalGSpectrum.{u} K where
  obj Y := smashG Y ρ hρ
  map φ := ObjectProperty.homMk ⟨(smashSphereFunctor m).map φ.hom.hom, fun k =>
    spectrumHom_ext fun n => Quot.ind fun p =>
      congrArg (fun y => (Quot.mk _ (y, _) : SmashLevel _ m n)) (gSpectrumHom_smul φ n k p.1)⟩
  map_id _ := gSpectrumHom_ext fun _ => Quot.ind fun _ => rfl
  map_comp _ _ := gSpectrumHom_ext fun _ => Quot.ind fun _ => rfl

/-- The map `Y ∧ i : Y → Y ∧ S^V`, `y ↦ y ∧ 0`, of the origin `i : S^0 → S^V`. -/
def sphereOrigin : 𝟭 (OrthogonalGSpectrum.{u} K) ⟶ sphereSmash ρ hρ where
  app Y := ObjectProperty.homMk
    ⟨{ f _ y := SmashProduct.mk _ _ y ((0 : Fin m → ℝ) : OnePoint (Fin m → ℝ))
       continuous_f _ := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
       f_base _ := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
       f_act _ _ _ := rfl
       f_σ _ _ _ _ _ _ := rfl },
     fun k => spectrumHom_ext fun n y => congrArg (fun v : Fin m → ℝ =>
       (Quot.mk _ ((Y.obj.ρ k).f n y, (v : OnePoint (Fin m → ℝ))) : SmashLevel _ m n))
         (Matrix.mulVec_zero (ρ k : Matrix (Fin m) (Fin m) ℝ)).symm⟩
  naturality _ _ _ := gSpectrumHom_ext fun _ _ => rfl

theorem map_neg_eq_infty {v : OnePoint (Fin m → ℝ)} (hv : v = .infty) :
    OnePoint.map Neg.neg v = .infty := by
  rw [hv]; rfl

theorem map_mulVec_map_neg (A : Matrix (Fin m) (Fin m) ℝ) (v : OnePoint (Fin m → ℝ)) :
    OnePoint.map A.mulVec (OnePoint.map Neg.neg v) =
      OnePoint.map Neg.neg (OnePoint.map A.mulVec v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (A.mulVec_neg v)

/-- The involution `y ∧ v ↦ y ∧ -v` of `Y ∧ S^V`. -/
def sphereNeg : sphereSmash.{u} ρ hρ ⟶ sphereSmash ρ hρ where
  app Y := ObjectProperty.homMk
    ⟨{ f _ := Quot.map (Prod.map id (OnePoint.map Neg.neg)) fun _ _ h =>
         ⟨h.1.imp_right map_neg_eq_infty, h.2.imp_right map_neg_eq_infty⟩
       continuous_f n := (isQuotientMap_smashLevel Y.obj.V m n).continuous_iff.2
         (continuous_quot_mk.comp (continuous_id.prodMap
           (Homeomorph.neg (Fin m → ℝ)).onePointCongr.continuous))
       f_base _ := rfl
       f_act _ _ := Quot.ind fun _ => rfl
       f_σ _ _ _ _ := Quot.ind fun _ _ => rfl },
     fun k => spectrumHom_ext fun n => Quot.ind fun p => congrArg
       (fun v => (Quot.mk _ ((Y.obj.ρ k).f n p.1, v) : SmashLevel Y.obj.V m n))
       (map_mulVec_map_neg (ρ k).1 p.2).symm⟩
  naturality _ _ _ := gSpectrumHom_ext fun _ => Quot.ind fun _ => rfl

end Sphere

section Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] {H : Subgroup G} {m : ℕ} {ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ}
  {T : TangentRepresentation I (CoordinateFreeOrthogonalSpectrum.isometryForm ρ)} (S : H.Slice T)

/-- `A ∧ S^L` with `L = ℝᵐ` in the coordinates of the suspension of a spectrum. -/
def smashCoordinates {A : Type} [TopologicalSpace A] (a₀ : A) :
    Quotient (TopCat.kSmashSetoid (X := TopCat.of A)
      (Y := TopCat.of (OnePoint (EuclideanSpace ℝ (Fin m)))) a₀ .infty) →
      SmashProduct a₀ (.infty : OnePoint (Fin m → ℝ)) :=
  Quotient.lift (fun p => SmashProduct.mk _ _ p.1 (OnePoint.map WithLp.ofLp p.2)) (by
    rintro ⟨a, v⟩ ⟨a', v'⟩ (h | ⟨h, h'⟩)
    · rw [h]
    · refine Quot.sound ⟨h.imp_right fun e => ?_, h'.imp_right fun e => ?_⟩ <;>
        exact congrArg (OnePoint.map WithLp.ofLp) e)

/-- The Wirthmüller map `l : G ⋉_H Y_n → Y_n ∧ S^L` at the levels of an orthogonal `H`-spectrum,
`[s(l) h, y] ↦ h y ∧ l/(1 - |l|)`. -/
def collapseLevel (Y : OrthogonalGSpectrum.{0} H) (n : ℕ) :
    InductionLevel Y n → SmashLevel Y.obj.V m n :=
  smashCoordinates (Y.obj.V.base n) ∘ S.wirthmuller fun h => (Y.obj.ρ h).f_base n

theorem collapseLevel_tube (Y : OrthogonalGSpectrum.{0} H) {n : ℕ}
    {l : EuclideanSpace ℝ (Fin m)} (hl : ‖l‖ < 1) (h : H) (y : Y.obj.V.X n) :
    collapseLevel S Y n (inductionMk (S.s l * h) y) =
      SmashProduct.mk _ _ (h • y) (((1 - ‖l‖)⁻¹ • l.ofLp : Fin m → ℝ) : OnePoint (Fin m → ℝ)) :=
  congrArg (smashCoordinates _) (wirthmuller_tube S _ hl h y)

theorem collapseLevel_of_notMem (Y : OrthogonalGSpectrum.{0} H) {n : ℕ} {g : G}
    (hg : ¬∃ q : EuclideanSpace ℝ (Fin m) × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2) (y : Y.obj.V.X n) :
    collapseLevel S Y n (inductionMk g y) = SmashProduct.base _ _ :=
  congrArg (smashCoordinates _) (wirthmuller_of_notMem S _ hg y)

theorem collapseLevel_ext {n : ℕ} {Y : OrthogonalGSpectrum.{0} H} {Z : Type*}
    {f f' : InductionLevel Y n → Z}
    (h₁ : ∀ l : EuclideanSpace ℝ (Fin m), ‖l‖ < 1 → ∀ (h : H) y,
      f (inductionMk (S.s l * h) y) = f' (inductionMk (S.s l * h) y))
    (h₂ : ∀ g, (¬∃ q : EuclideanSpace ℝ (Fin m) × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2) → ∀ y,
      f (inductionMk g y) = f' (inductionMk g y)) : ∀ x, f x = f' x :=
  inductionLevel_ind fun g y => by
    by_cases hg : ∃ q : EuclideanSpace ℝ (Fin m) × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2
    · obtain ⟨q, hq, rfl⟩ := hg
      exact h₁ q.1 hq q.2 y
    · exact h₂ g hg y

/-- `k s(l) h = s(k l) k h` for `k` in `H`. -/
theorem smul_tube (k h : H) {l : EuclideanSpace ℝ (Fin m)} (hl : ‖l‖ ≤ 1) :
    (k : G) * (S.s l * h) =
      S.s (CoordinateFreeOrthogonalSpectrum.isometryForm ρ k l) * ((k * h : H) : G) := by
  rw [S.s_conj k l hl, Subgroup.coe_mul]; group

theorem collapseLevel_smul (Y : OrthogonalGSpectrum.{0} H) {n : ℕ} (k : H) (g : G)
    (y : Y.obj.V.X n) : collapseLevel S Y n (inductionMk ((k : G) * g) y) =
      smashGAct Y.obj ρ k n (collapseLevel S Y n (inductionMk g y)) := by
  by_cases hg : ∃ q : EuclideanSpace ℝ (Fin m) × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2
  · obtain ⟨⟨l, h⟩, hl, rfl⟩ := hg
    have h₁ : ‖CoordinateFreeOrthogonalSpectrum.isometryForm ρ k l‖ = ‖l‖ :=
      LinearIsometryEquiv.norm_map _ l
    rw [smul_tube S k h hl.le, collapseLevel_tube S Y (h₁.trans_lt hl), h₁,
      collapseLevel_tube S Y hl, mul_smul]
    exact congrArg (fun v : Fin m → ℝ => SmashProduct.mk (Y.obj.V.base n)
      (.infty : OnePoint (Fin m → ℝ)) (k • h • y) v)
      (Matrix.mulVec_smul (ρ k).1 (1 - ‖l‖)⁻¹ l.ofLp).symm
  · rw [collapseLevel_of_notMem S Y hg, collapseLevel_of_notMem S Y]
    · exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
    · rintro ⟨⟨l, h⟩, hl, e⟩
      refine hg ⟨(CoordinateFreeOrthogonalSpectrum.isometryForm ρ k⁻¹ l, k⁻¹ * h),
        (LinearIsometryEquiv.norm_map _ l).trans_lt hl, ?_⟩
      rw [← smul_tube S k⁻¹ h hl.le, ← e, Subgroup.coe_inv, inv_mul_cancel_left]

variable [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H]

theorem continuous_collapseLevel (Y : OrthogonalGSpectrum.{0} H) (n : ℕ) :
    Continuous (collapseLevel S Y n) :=
  have : T1Space G := I.t1Space G
  have : ContinuousSMul H (Y.obj.V.X n) := ⟨Y.property n⟩
  continuous_wirthmuller_smashProduct S _ (isCompact_iff_compactSpace.2 ‹_›).isClosed
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph fun _ _ => rfl

/-- The Wirthmüller collapse `G ⋉_H Y → Y ∧ S^L`. -/
def collapse (hρ : Continuous ρ) :
    induction.{0} H ⋙ OrthogonalGSpectrum.restrict H ⟶ sphereSmash ρ hρ where
  app Y := ObjectProperty.homMk
    ⟨{ f := collapseLevel S Y
       continuous_f := continuous_collapseLevel S Y
       f_base n := by
         have h := collapseLevel_tube S Y (l := 0) (by simp) 1 (Y.obj.V.base n)
         rw [S.s_zero, Subgroup.coe_one, mul_one, one_smul] at h
         exact h.trans (Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)
       f_act n A := collapseLevel_ext S
         (fun l hl h y => (collapseLevel_tube S Y hl h (Y.obj.V.act n A y)).trans <|
           (congrArg (SmashProduct.mk _ _ · _) ((Y.obj.ρ h).f_act n A y)).trans
             (congrArg (smashAct Y.obj.V m n A) (collapseLevel_tube S Y hl h y)).symm)
         fun g hg y => (collapseLevel_of_notMem S Y hg (Y.obj.V.act n A y)).trans <|
           (Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩).trans
             (congrArg (smashAct Y.obj.V m n A) (collapseLevel_of_notMem S Y hg y)).symm
       f_σ n p k hk := fun x v => collapseLevel_ext S
         (f := fun x => collapseLevel S Y k ((inductionSpectrum Y).σ n p k hk x v))
         (f' := fun x => smashσ Y.obj.V m n p k hk (collapseLevel S Y n x) v)
         (fun l hl h y => (collapseLevel_tube S Y hl h (Y.obj.V.σ n p k hk y v)).trans <|
           (congrArg (SmashProduct.mk _ _ · _) ((Y.obj.ρ h).f_σ n p k hk y v)).trans
             (congrArg (smashσ Y.obj.V m n p k hk · v) (collapseLevel_tube S Y hl h y)).symm)
         (fun g hg y => (collapseLevel_of_notMem S Y hg (Y.obj.V.σ n p k hk y v)).trans <|
           (Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩).trans
             (congrArg (smashσ Y.obj.V m n p k hk · v) (collapseLevel_of_notMem S Y hg y)).symm)
         x },
     fun h => spectrumHom_ext fun n => inductionLevel_ind (collapseLevel_smul S Y h)⟩
  naturality Y Y' φ := gSpectrumHom_ext fun n => collapseLevel_ext S
    (fun l hl h y => (collapseLevel_tube S Y' hl h (φ.hom.hom.f n y)).trans <|
      (congrArg (SmashProduct.mk _ _ · _) (gSpectrumHom_smul φ n h y).symm).trans
        (congrArg (((sphereSmash ρ hρ).map φ).hom.hom.f n) (collapseLevel_tube S Y hl h y)).symm)
    fun g hg y => (collapseLevel_of_notMem S Y' hg (φ.hom.hom.f n y)).trans <|
      (Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩).trans (congrArg
        (((sphereSmash ρ hρ).map φ).hom.hom.f n) (collapseLevel_of_notMem S Y hg y)).symm

end Collapse

end ComplementaryLemmas
