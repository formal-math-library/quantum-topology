import Canon.DefectTQFT.HQFT.Surgery
import Canon.DefectTQFT.HQFT.ExtendedHQFT.Sanity
import Canon.DefectTQFT.HQFT.SurgeryInvariant.Sanity
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernarySphere

/-!
# Tests for the theories with the invariants of surgery

* The sphere as a cobordism between empty surfaces is presented by the empty braid, so a theory
  with the surgery invariants has the value `(D / Δ₋)ⁿ D⁻¹` on it.
* The predicate depends on a theory only up to isomorphism and fixes its values on closed
  connected manifolds.
* Without a rank no theory has surgery invariants; the scalar theory has not those of vector
  spaces with `D = -1`, nor has the vacuum HQFT, which vanishes on the sphere, any.
* A theory that forgets the weights has surgery invariants only if `Δ₋ = D`.
* The invariant of a weighted manifold is unique, is the surgery invariant in weight `0`, and is
  multiplied by `D / Δ₋` when the weight goes up by one.
* An invariant exists only for a connected manifold, a `G`-modular category and a rank; over an
  algebraically closed field the anomaly factor is then a quotient of non-zero scalars.
* For the lines of order three with the rank `√3` the 3-sphere of weight `n` has the one invariant
  `iⁿ / √3`; with `D = 1`, which is no rank, it has none.
* In a `G`-modular category every component has a non-zero object.
-/

namespace DefectTQFT.SurgerySanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

/-- The identity presents the sphere over the half-space as surgery on the empty link. -/
theorem isSurgeryMap_overHalfSpace :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) CGP.emptyTube 0 1
      SphereCobordism.orientation
      (Manifold.OverHalfSpace.diffeomorph 3
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) := by
  obtain ⟨-, h1, h2, r, s, hopen, hsm, ⟨oU, hU, hU'⟩, h3, h4, hcov, h5, h6, h7, h8⟩ :=
    CGP.isSurgeryMap_id_emptyTube
  let F := Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  refine ⟨inferInstance, h1, fun i => i.elim0, r, s, ?_, ?_, ⟨oU, hU, fun y => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, ?_, h5, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩
  · exact (F.toHomeomorph.isOpenEmbedding).comp hopen
  · exact F.contMDiff.comp hsm
  · exact (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) _).comp (hU' y)
      ((F.mdifferentiable (by simp)) _) ((hsm.mdifferentiable (by simp)) y)
  · refine Set.eq_univ_of_forall fun p => Or.inl ?_
    obtain ⟨q, rfl⟩ := F.toHomeomorph.surjective p
    refine ⟨⟨q, ?_⟩, rfl⟩
    rw [Knot.Link.mem_complement]
    exact fun i => i.elim0

variable {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) (D : k)
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The sphere with the constant map and a weight. -/
noncomputable def sphereW (x : X) (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := SphereCobordism.xCobordism x
  lagrangian₀ := ⊥
  isLagrangian₀ :=
    have : IsEmpty (toClosedSurface (SphereCobordism.xCobordism x).xBase₀).carrier :=
      inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  lagrangian₁ := ⊥
  isLagrangian₁ :=
    have : IsEmpty (toClosedSurface (SphereCobordism.xCobordism x).xBase₁).carrier :=
      inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  weight := n

/-- The sphere is connected. -/
theorem connectedSpace_sphereW (x : X) (n : ℤ) : ConnectedSpace (sphereW x n).toXCobordism.W := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  exact (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).toHomeomorph.surjective.connectedSpace
    (Homeomorph.continuous _)

/-- The empty braid presents the sphere cobordism. -/
theorem isXBraidSurgery_sphereW (n : ℤ) :
    IsXBraidSurgery φ ([] : List (Fin (0 - 1) × Bool)) (fun i => i.elim0)
      (fun c => Quotient.liftOn' c (fun i => i.elim0) fun i => i.elim0)
      (sphereW x n).toXCobordism.orientation.toOrientation
      (sphereW x n).toXCobordism.charMap := by
  refine ⟨rfl, 0, fun i => i.elim0, SurgeryInvariantSanity.emptyLink, ?_⟩
  rw [show SurgeryInvariantSanity.emptyLink.toSphere = CGP.emptyLink from
    Knot.Link.ext fun i => i.elim0]
  refine ⟨CGP.emptyTube, Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun i => i.elim0, ?_,
    (sphereW x n).toXCobordism.charMap, ContinuousMap.Homotopic.refl _, fun i => i.elim0⟩
  change Manifold3.IsSurgeryMap _ _ 0 1
    (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _
  rw [SphereCobordism.toOrientation_ofOrientation]
  exact isSurgeryMap_overHalfSpace

/-- **Value.**  A theory with the surgery invariants sends the sphere of weight `n` to `(D / Δ₋)ⁿ D⁻¹`. -/
theorem value_sphereW (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (hu : scalarDim k (𝟙_ C) = 1) {E : ExtendedHQFT X x k}
    (hE : E.HasSurgeryInvariants S D φ) (n : ℤ) {N : ℕ} (I : Fin N → C)
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    E.value (sphereW x n) (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
      (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)) =
        (D / neutralGaussSum S I hI.mem false) ^ n * D⁻¹ := by
  obtain ⟨z, hz, hval⟩ := hE (sphereW x n)
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)) (connectedSpace_sphereW x n)
  choose N' R hR using hS.1.exists_simples
  have hz' : D⁻¹ = z := (hz _).1 ⟨N', R, hR, 0, [], _, _, isXBraidSurgery_sphereW φ n, hS, hD,
    connectedSpace_sphereW x n, by
      rw [SurgeryInvariantSanity.xSurgeryValue_empty, hu, mul_one]⟩
  rw [hval N I hI, ← hz']
  rfl

/-- Without a rank no theory has surgery invariants. -/
theorem not_hasSurgeryInvariants_of_not_isNeutralRank (hD : ¬ IsNeutralRank S D)
    (E : ExtendedHQFT X x k) : ¬ E.HasSurgeryInvariants S D φ := fun hE => by
  obtain ⟨z, hz, -⟩ := hE (sphereW x 0) (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)) (connectedSpace_sphereW x 0)
  obtain ⟨_, _, _, _, _, _, _, _, -, hD', -⟩ := (hz z).2 rfl
  exact hD hD'

/-- Having the surgery invariants depends on the theory only up to isomorphism. -/
theorem hasSurgeryInvariants_of_isIsomorphic {E E' : ExtendedHQFT X x k}
    (h : E.IsIsomorphic E') (hE : E.HasSurgeryInvariants S D φ) :
    E'.HasSurgeryInvariants S D φ := fun W h₀ h₁ hc => by
  obtain ⟨z, hz, hval⟩ := hE W h₀ h₁ hc
  exact ⟨z, hz, fun N I hI =>
    (ExtendedHQFTSanity.value_eq_of_isIsomorphic x h W h₀ h₁).symm.trans (hval N I hI)⟩

/-- Two theories with the surgery invariants of the same data have the same values on closed connected
manifolds. -/
theorem value_eq_of_hasSurgeryInvariants (hS : S.IsGModular) {E E' : ExtendedHQFT X x k}
    (hE : E.HasSurgeryInvariants S D φ) (hE' : E'.HasSurgeryInvariants S D φ)
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) (hc : ConnectedSpace W.toXCobordism.W) :
    E.value W h₀ h₁ = E'.value W h₀ h₁ := by
  obtain ⟨z, hz, hval⟩ := hE W h₀ h₁ hc
  obtain ⟨z', hz', hval'⟩ := hE' W h₀ h₁ hc
  obtain ⟨N, I, hI⟩ := hS.1.exists_simples 1
  rw [hval N I hI, hval' N I hI, (hz' z).1 ((hz z).2 rfl)]

/-- A theory without extension data that has the surgery invariants has the value `D⁻¹` on the
sphere. -/
theorem value_sphere_ofHQFT (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (hu : scalarDim k (𝟙_ C) = 1) {H : HQFT.{0} X x 2 k}
    (hH : (ExtendedHQFT.ofHQFT H).HasSurgeryInvariants S D φ) :
    H.unitIso (sphereW x 0).toXCobordism.xBase₁
      (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
      (H.τ (sphereW x 0).toXCobordism ((H.unitIso (sphereW x 0).toXCobordism.xBase₀
        (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))).symm 1)) = D⁻¹ := by
  obtain ⟨N, I, hI⟩ := hS.1.exists_simples 1
  have h := value_sphereW S D φ hS hD hu hH 0 I hI
  rw [zpow_zero, one_mul] at h
  exact h

/-- The vacuum HQFT vanishes on the sphere, so it has no surgery invariants. -/
theorem not_hasSurgeryInvariants_vacuumHQFT (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (hu : scalarDim k (𝟙_ C) = 1) (h0 : D ≠ 0) :
    ¬ (ExtendedHQFT.ofHQFT (Model.vacuumHQFT X x 2 k)).HasSurgeryInvariants S D φ := fun hH => by
  have : Nonempty (sphereW x 0).toXCobordism.W := (connectedSpace_sphereW x 0).toNonempty
  have h := value_sphere_ofHQFT S D φ hS hD hu hH
  rw [Model.vacuumHQFT_τ_of_nonempty, LinearMap.zero_apply, map_zero] at h
  exact inv_ne_zero h0 h.symm

section Weighted

variable {M : Type} [TopologicalSpace M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : Type} [TopologicalSpace J] {I : ModelWithCorners ℝ V J} [ChartedSpace J M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : C(M, X)} {z : k}

/-- **Weight zero.**  The invariant of a manifold of weight zero is its surgery invariant. -/
theorem isWeightedSurgeryInvariant_zero_iff (hS : S.IsGModular) :
    IsWeightedSurgeryInvariant S D φ o g 0 z ↔ IsXSurgeryInvariant k S D φ o g z := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    obtain ⟨N, R, hR⟩ := hS.1.exists_simples 1
    rw [h N R hR, zpow_zero, one_mul]
    exact hτ
  · exact fun h => ⟨z, h, fun _ _ _ => by rw [zpow_zero, one_mul]⟩

/-- **One value.**  A manifold with a map and a weight has at most one invariant. -/
theorem isWeightedSurgeryInvariant_unique (hS : S.IsGModular) {n : ℤ} {z' : k}
    (h : IsWeightedSurgeryInvariant S D φ o g n z)
    (h' : IsWeightedSurgeryInvariant S D φ o g n z') : z = z' := by
  obtain ⟨τ, hτ, hz⟩ := h
  obtain ⟨τ', hτ', hz'⟩ := h'
  obtain ⟨N, R, hR⟩ := hS.1.exists_simples 1
  rw [hz N R hR, hz' N R hR, (hτ' τ).1 ((hτ τ).2 rfl)]

/-- **The anomaly.**  Raising the weight by one multiplies the invariant by `δ = D / Δ₋`. -/
theorem isWeightedSurgeryInvariant_succ {n : ℤ} {N : ℕ} (R : Fin N → C)
    (hR : S.grading.IsRepresentativeSimples k 1 R) (hδ : D / neutralGaussSum S R hR.mem false ≠ 0)
    {z' : k} (h : IsWeightedSurgeryInvariant S D φ o g n z)
    (h' : IsWeightedSurgeryInvariant S D φ o g (n + 1) z') :
    z' = D / neutralGaussSum S R hR.mem false * z := by
  obtain ⟨τ, hτ, hz⟩ := h
  obtain ⟨τ', hτ', hz'⟩ := h'
  rw [hz N R hR, hz' N R hR, (hτ' τ).1 ((hτ τ).2 rfl), zpow_add_one₀ hδ]
  ring

/-- **The standing assumptions.**  An invariant exists only for a connected manifold, a
`G`-modular category and a rank of its neutral component. -/
theorem isWeightedSurgeryInvariant_standing {n : ℤ}
    (h : IsWeightedSurgeryInvariant S D φ o g n z) :
    S.IsGModular ∧ IsNeutralRank S D ∧ ConnectedSpace M := by
  obtain ⟨τ, hτ, -⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hS, hD, hc, -⟩ := (hτ τ).2 rfl
  exact ⟨hS, hD, hc⟩

/-- **No junk quotient.**  Over an algebraically closed field an invariant exists only when the
rank and the Gauss sum `Δ₋` are not zero, so that the anomaly `D / Δ₋` is not zero. -/
theorem isWeightedSurgeryInvariant_anomaly_ne_zero [IsAlgClosed k] [MonoidalPreadditive C]
    [MonoidalLinear k C] {n : ℤ} (h : IsWeightedSurgeryInvariant S D φ o g n z) {N : ℕ}
    (R : Fin N → C) (hR : S.grading.IsRepresentativeSimples k 1 R) :
    D ≠ 0 ∧ neutralGaussSum S R hR.mem false ≠ 0 ∧
      D / neutralGaussSum S R hR.mem false ≠ 0 := by
  obtain ⟨hS, hD, -⟩ := isWeightedSurgeryInvariant_standing S D φ h
  obtain ⟨hmul, hne⟩ := SurgeryInvariantSanity.neutralGaussSum_mul hS hD hR
  have hΔ : neutralGaussSum S R hR.mem false ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmul
    exact pow_ne_zero 2 hne hmul.symm
  exact ⟨hne, hΔ, div_ne_zero hne hΔ⟩

end Weighted

section Ternary

open ShortProofs.SurgeryTernary

/-- **Value.**  For the lines of order three, with `Δ₋ = -i√3` and the rank `√3`, the 3-sphere of
weight `n` with any map has the one invariant `iⁿ / √3`. -/
theorem isWeightedSurgeryInvariant_sphere_ternary_iff {X : Type} [TopologicalSpace X] {x : X}
    (φ : FundamentalGroup.Concat X x ≃* Unit)
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)) (n : ℤ) (z : ℂ) :
    IsWeightedSurgeryInvariant ternary root φ (Manifold.sphereOrientation 3) g n z ↔
      z = Complex.I ^ n * root⁻¹ := by
  have hδ : ∀ (N : ℕ) (R : Fin N → Lines)
      (hR : ternary.grading.IsRepresentativeSimples ℂ 1 R),
      root / neutralGaussSum ternary R hR.mem false = Complex.I := fun N R hR => by
    rw [(neutralGaussSum_ternary hR).2, div_eq_iff (neg_ne_zero.2
      (mul_ne_zero Complex.I_ne_zero root_ne_zero))]
    linear_combination root * Complex.I_sq
  constructor
  · rintro ⟨τ, hτ, hz⟩
    obtain ⟨N, R, hR⟩ := isGModular_ternary.1.exists_simples 1
    rw [hz N R hR, hδ N R hR,
      ((isXSurgeryInvariant_sphere φ g) τ).1 ((hτ τ).2 rfl)]
  · rintro rfl
    exact ⟨root⁻¹, isXSurgeryInvariant_sphere φ g, fun N R hR => by rw [hδ N R hR]⟩

/-- The sphere of weight one has the invariant `i / √3`, and neither `-i / √3` nor `1 / √3`. -/
theorem isWeightedSurgeryInvariant_sphere_ternary_one {X : Type} [TopologicalSpace X] {x : X}
    (φ : FundamentalGroup.Concat X x ≃* Unit)
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)) :
    IsWeightedSurgeryInvariant ternary root φ (Manifold.sphereOrientation 3) g 1
        (Complex.I * root⁻¹) ∧
      ¬ IsWeightedSurgeryInvariant ternary root φ (Manifold.sphereOrientation 3) g 1
        (-Complex.I * root⁻¹) ∧
      ¬ IsWeightedSurgeryInvariant ternary root φ (Manifold.sphereOrientation 3) g 1 root⁻¹ := by
  simp only [isWeightedSurgeryInvariant_sphere_ternary_iff, zpow_one, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Complex.im (mul_right_cancel₀ (inv_ne_zero root_ne_zero) h)
    norm_num at this
  · have := congrArg Complex.im
      (mul_right_cancel₀ (inv_ne_zero root_ne_zero) ((one_mul _).trans h))
    norm_num at this

/-- **Non-example.**  With `D = 1`, no rank of the lines of order three, there is no invariant. -/
theorem not_isWeightedSurgeryInvariant_sphere_ternary_of_one {X : Type} [TopologicalSpace X]
    {x : X} (φ : FundamentalGroup.Concat X x ≃* Unit)
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)) (n : ℤ) (z : ℂ) :
    ¬ IsWeightedSurgeryInvariant ternary 1 φ (Manifold.sphereOrientation 3) g n z := fun h => by
  obtain ⟨hS, hD, -⟩ := isWeightedSurgeryInvariant_standing ternary 1 φ h
  obtain ⟨N, R, hR⟩ := hS.1.exists_simples 1
  have e := (isNeutralRank_iff_sum_sq hS.2.1 ternary 1).1 hD N R hR
  rw [← (isNeutralRank_iff_sum_sq hS.2.1 ternary root).1 isNeutralRank_root N R hR, root_sq] at e
  norm_num at e

end Ternary

/-- In a `G`-modular category no component is zero. -/
theorem exists_not_isZero_of_isGModular (hS : S.IsGModular) (g : G) :
    ∃ Y : C, S.grading.component g Y ∧ ¬ Limits.IsZero Y := by
  obtain ⟨N, I, hI⟩ := hS.1.exists_simples g
  refine ⟨I ⟨0, hI.nonempty⟩, hI.mem _, fun h => ?_⟩
  exact one_ne_zero ((hI.end_scalar _).1 (h.eq_of_src _ _) : (1 : k) = 0)

/-- A theory that forgets the weights has surgery invariants only without anomaly: `Δ₋ = D`. -/
theorem eq_of_hasSurgeryInvariants_ofHQFT (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (hu : scalarDim k (𝟙_ C) = 1) (h0 : D ≠ 0) {H : HQFT.{0} X x 2 k}
    (hE : (ExtendedHQFT.ofHQFT H).HasSurgeryInvariants S D φ) {N : ℕ} (I : Fin N → C)
    (hI : S.grading.IsRepresentativeSimples k 1 I) : neutralGaussSum S I hI.mem false = D := by
  have h0' := value_sphereW S D φ hS hD hu hE 0 I hI
  have h1' := value_sphereW S D φ hS hD hu hE 1 I hI
  rw [zpow_zero, one_mul] at h0'
  rw [zpow_one] at h1'
  have e : D / neutralGaussSum S I hI.mem false = 1 :=
    mul_right_cancel₀ (inv_ne_zero h0) ((h1'.symm.trans h0').trans (one_mul _).symm)
  exact ((div_eq_one_iff_eq fun h => by simp [h] at e).1 e).symm

open groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- **Non-example.**  With `D = -1` for vector spaces the sphere must go to `-1`, so the scalar
theory, which has the value `1` on every closed manifold, has no such invariants. -/
theorem not_hasSurgeryInvariants_scalar {X : Type v'} [TopologicalSpace X] (x : X)
    (φ : FundamentalGroup.Concat X x ≃* Unit) (c : ℚˣ) :
    ¬ (ExtendedHQFTSanity.scalarTheory x ℚ c).HasSurgeryInvariants SurgeryInvariantSanity.vect
      (-1) φ := fun h => by
  have hS := SurgeryInvariantSanity.isGModular_vect
  obtain ⟨N, I, hI⟩ := hS.1.exists_simples 1
  have e := value_sphereW SurgeryInvariantSanity.vect (-1) φ hS
    ((SurgeryInvariantSanity.isNeutralRank_vect_iff _).2 (by norm_num))
    (scalarDim_unit ℚ hS.1.unit_end) h 0 I hI
  rw [ExtendedHQFTSanity.value_scalarTheory, zpow_zero, one_mul] at e
  norm_num at e

end DefectTQFT.SurgerySanity
