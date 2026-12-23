/-
The cusps and the rigidity of hyperbolic 3-manifolds of finite volume.
-/
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspTranslations
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspMargins
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity

/-!
# Cusps and rigidity for hyperbolic 3-manifolds of finite volume

The group of a complete hyperbolic structure of finite volume is a torsion-free lattice of the
half-space model, because the volume bounds the number of separated points of the thick part.  So
the structure has coordinates of its cusps, and by the theorem of Mostow and Prasad an isomorphism
between two such groups is the conjugation by an isometry.

## Main results

* `Checks.ChernSimonsMetric.isTorsionFreeLattice_map`: the lattice.
* `Checks.ChernSimonsMetric.exists_isCuspCoordinates`: coordinates of the cusps.
* `Checks.ChernSimonsMetric.exists_isometry_conj`: rigidity.
-/

noncomputable section

open Hyperbolic MeasureTheory Metric Set
open scoped MatrixGroups

namespace Checks.ChernSimonsMetric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isometry from hyperbolic space onto the half-space model moves the distances of an
isometry to those of its conjugate. -/
theorem dist_conjUpperHalfSpace (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p q : UpperHalfSpace) :
    dist (conjUpperHalfSpace γ (upperHalfSpaceIsometryEquiv p)) (upperHalfSpaceIsometryEquiv q) =
      dist (γ p) q := by
  rw [conjUpperHalfSpace_apply, IsometryEquiv.dist_eq]

/-- Conjugation to the half-space model is injective. -/
theorem conjUpperHalfSpace_injective : Function.Injective conjUpperHalfSpace := fun γ γ' h =>
  IsometryEquiv.ext fun p => upperHalfSpaceIsometryEquiv.injective (by
    rw [← conjUpperHalfSpace_apply, h, conjUpperHalfSpace_apply])

/-- The volume bounds the number of points of the thick part with separated orbits: the balls of
half the distance about them are disjoint and embedded. -/
theorem exists_card_le (S : CompleteStructure X) (hS : S.volume ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ s : Finset UpperHalfSpace,
      (∀ x ∈ s, ∀ γ ∈ S.Γ, γ ≠ 1 → δ ≤ dist (γ x) x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ γ ∈ S.Γ, δ ≤ dist (γ x) y) → s.card ≤ N := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  have hv : volume (ball o (δ / 2)) ≠ 0 :=
    (isOpen_ball.measure_pos volume (nonempty_ball.2 (half_pos hδ))).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv hS
  refine ⟨N, fun s hthick hsep => not_lt.1 fun hs => ?_⟩
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ γ ∈ S.Γ, ∀ p ∈ ball x (δ / 2), γ p ∈ ball y (δ / 2) →
      x = y ∧ γ = 1 := fun x hx y hy γ hγ p hp hq => by
    have hd : dist (γ x) y < δ := by
      have h1 := dist_triangle (γ x) (γ p) y
      rw [γ.dist_eq, dist_comm x p] at h1
      linarith [mem_ball.1 hp, mem_ball.1 hq]
    obtain rfl : x = y := by_contra fun hne => hd.not_ge (hsep x hx y hy hne γ hγ)
    exact ⟨rfl, by_contra fun hne => hd.not_ge (hthick x hx γ hγ hne)⟩
  have hle : volume (⋃ x ∈ s, ball x (δ / 2)) ≤ S.volume := by
    refine le_iSup₂_of_le _ ⟨s.measurableSet_biUnion fun _ _ => measurableSet_ball,
      fun γ hγ hne => Set.disjoint_left.2 ?_⟩ le_rfl
    rintro _ ⟨p, hp, rfl⟩ hγp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨y, hy, hγp⟩ := mem_iUnion₂.1 hγp
    exact hne (key x hx y hy γ hγ p hp hγp).2
  rw [measure_biUnion_finset (fun x hx y hy hne => Set.disjoint_left.2 fun p hp hq =>
      hne (key x hx y hy 1 S.Γ.one_mem p hp hq).1) fun _ _ => measurableSet_ball,
    Finset.sum_congr rfl fun x _ => UpperHalfSpace.volume_ball_eq x o (δ / 2), Finset.sum_const,
    nsmul_eq_mul] at hle
  exact (hN.trans_le (by gcongr)).not_ge hle

/-- **The group of a structure of finite volume is a torsion-free lattice** of the half-space
model. -/
theorem isTorsionFreeLattice_map (S : CompleteStructure X) (hS : S.volume ≠ ⊤) :
    HalfSpaceModel.IsTorsionFreeLattice (S.Γ.map conjUpperHalfSpace) := by
  classical
  set ι := upperHalfSpaceIsometryEquiv
  refine ⟨?_, fun x R => ?_, fun δ hδ => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩ x hx
    obtain ⟨p, rfl⟩ := ι.surjective x
    rw [S.free γ hγ p (ι.injective ((conjUpperHalfSpace_apply γ p).symm.trans hx)), map_one]
  · obtain ⟨p, rfl⟩ := ι.surjective x
    refine ((S.properlyDiscontinuous p |R|).image conjUpperHalfSpace).subset ?_
    rintro _ ⟨⟨γ, hγ, rfl⟩, hR⟩
    rw [dist_conjUpperHalfSpace] at hR
    exact ⟨γ, ⟨hγ, γ p, mem_image_of_mem _ (mem_closedBall_self (abs_nonneg R)),
      mem_closedBall.2 (hR.trans (le_abs_self R))⟩, rfl⟩
  · obtain ⟨N, hN⟩ := exists_card_le S hS hδ
    refine ⟨N, fun s h1 h2 => ?_⟩
    have himg : ∀ {x}, x ∈ s.image ι.symm → ι x ∈ s := fun hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rwa [ι.apply_symm_apply]
    rw [← Finset.card_image_of_injective s ι.symm.injective]
    refine hN _ (fun x hx γ hγ hne => ?_) fun x hx y hy hxy γ hγ => ?_
    · rw [← dist_conjUpperHalfSpace]
      exact h1 _ (himg hx) _ ⟨γ, hγ, rfl⟩ fun h =>
        hne (conjUpperHalfSpace_injective (h.trans (map_one _).symm))
    · rw [← dist_conjUpperHalfSpace]
      exact h2 _ (himg hx) _ (himg hy) (fun h => hxy (ι.injective h)) _ ⟨γ, hγ, rfl⟩

/-- **Rigidity of Mostow and Prasad.** An isomorphism between the groups of two structures of
finite volume is the conjugation by an isometry. -/
theorem exists_isometry_conj {S : CompleteStructure X} {S' : CompleteStructure Y}
    (hS : S.volume ≠ ⊤) (hS' : S'.volume ≠ ⊤) (θ : S.Γ ≃* S'.Γ) :
    ∃ K : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ γ : S.Γ, (θ γ).1 = K * γ.1 * K⁻¹ := by
  set ι := upperHalfSpaceIsometryEquiv
  set r := conjUpperHalfSpace.comp S.Γ.subtype with hr
  set r' := (conjUpperHalfSpace.comp S'.Γ.subtype).comp θ.toMonoidHom with hr'
  have hrr : r.range = S.Γ.map conjUpperHalfSpace := by
    rw [hr, MonoidHom.range_comp, Subgroup.range_subtype]
  have hrr' : r'.range = S'.Γ.map conjUpperHalfSpace := by
    rw [hr', MonoidHom.range_comp, MonoidHom.range_eq_top.2 θ.surjective, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype]
  obtain ⟨Φ, hΦ⟩ := HalfSpaceModel.exists_conj_isometry_of_lattice le_rfl r r'
    (conjUpperHalfSpace_injective.comp Subtype.val_injective)
    ((conjUpperHalfSpace_injective.comp Subtype.val_injective).comp θ.injective)
    (hrr ▸ isTorsionFreeLattice_map S hS) (hrr' ▸ isTorsionFreeLattice_map S' hS')
  refine ⟨ι.trans (Φ.trans ι.symm), fun γ => IsometryEquiv.ext fun p => ι.injective ?_⟩
  show ι ((θ γ).1 p) = ι (ι.symm (Φ (ι (γ.1 (ι.symm (Φ.symm (ι p)))))))
  have h := hΦ γ (Φ.symm (ι p))
  rw [Φ.apply_symm_apply] at h
  rw [ι.apply_symm_apply, ← conjUpperHalfSpace_apply γ.1, ι.apply_symm_apply,
    ← conjUpperHalfSpace_apply]
  exact h.symm

/-- A chart of the half-space model is, up to a reflection, a Möbius transformation: it keeps the
heights of a coordinate `B`, and the isometries that are translations in the chart are
translations in this coordinate, by the images of their vectors under an injective linear map. -/
theorem exists_moebius_chart (α : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) :
    ∃ (B : SL(2, ℂ)) (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ),
      (∀ p, (α (upperHalfSpaceIsometryEquiv (B • p))).height = p.t) ∧
      ∀ (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (v : EuclideanSpace ℝ (Fin 2)),
        (∀ x, α (conjUpperHalfSpace γ x) =
          HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (α x)) →
        ∀ p, γ (B • p) = B • UpperHalfSpace.shift (L v) p := by
  set ι := upperHalfSpaceIsometryEquiv
  set φ : UpperHalfSpace ≃ᵢ UpperHalfSpace := ι.trans (α.trans ι.symm)
  have hφ : ∀ p, α (ι p) = ι (φ p) := fun p => (ι.apply_symm_apply _).symm
  -- a coordinate in which the chart is the identity or the reflection
  obtain ⟨B, J, hz, ht⟩ : ∃ (B : SL(2, ℂ)) (J : ℂ ≃ₗᵢ[ℝ] ℂ),
      (∀ p, (φ (B • p)).z = J p.z) ∧ ∀ p, (φ (B • p)).t = p.t := by
    obtain ⟨B, hB | hB⟩ := exists_moebius_eq_or_eq_mul_reflection φ⁻¹
    · have h : ∀ p, φ (B • p) = p := fun p => by
        rw [← moebius_apply, ← hB, IsometryEquiv.apply_inv_self]
      exact ⟨B, .refl ℝ ℂ, fun p => by rw [h]; rfl, fun p => by rw [h]⟩
    · have h : ∀ p, φ (B • p) = reflection p := fun p => by
        have e : B • p = φ⁻¹ (reflection p) := by
          rw [hB, IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply reflection reflection,
            reflection_mul_reflection, IsometryEquiv.coe_one, id_eq, moebius_apply]
        rw [e, IsometryEquiv.apply_inv_self]
      exact ⟨B, Complex.conjLIE, fun p => by rw [h]; rfl, fun p => by rw [h]; rfl⟩
  have hhor : ∀ p : UpperHalfSpace, HalfSpaceModel.horiz (ι p) =
      Complex.orthonormalBasisOneI.repr p.z := fun p => by
    ext i
    fin_cases i <;> simp [HalfSpaceModel.horiz] <;> rfl
  refine ⟨B, (Complex.orthonormalBasisOneI.repr.symm.trans J.symm).toLinearEquiv, fun p => ?_,
    fun γ v h p => φ.injective ?_⟩
  · rw [hφ]
    exact ht p
  · have h1 := h (ι (B • p))
    rw [conjUpperHalfSpace_apply, hφ, hφ] at h1
    refine UpperHalfSpace.ext ?_ ?_
    · have h2 := congrArg HalfSpaceModel.horiz h1
      rw [HalfSpaceModel.horiz_similarity, hhor, hhor, one_smul, hz] at h2
      refine Complex.orthonormalBasisOneI.repr.injective (h2.trans (Eq.symm ?_))
      rw [hz]
      show Complex.orthonormalBasisOneI.repr
        (J (p.z + J.symm (Complex.orthonormalBasisOneI.repr.symm v))) = _
      rw [map_add, map_add, J.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
    · have h2 := congrArg HalfSpaceModel.height h1
      rw [HalfSpaceModel.height_similarity, one_mul] at h2
      exact h2.trans ((ht p).trans (ht (UpperHalfSpace.shift _ p)).symm)

/-- **A structure of finite volume has coordinates of its cusps.** -/
theorem exists_isCuspCoordinates {S : CompleteStructure X} (hΓ : S.IsOriented)
    (hS : S.volume ≠ ⊤) :
    ∃ (k : ℕ) (m l : Fin k → S.Γ) (g : Fin k → SL(2, ℂ)) (a b : Fin k → ℂ),
      S.IsCuspCoordinates m l g a b := by
  set ι := upperHalfSpaceIsometryEquiv
  have hL := isTorsionFreeLattice_map S hS
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨k, α, R, hα⟩ := hL.exists_cuspSystem two_ne_zero (ι o)
  have htrans : ∀ i, ∀ γ ∈ HalfSpaceModel.cuspStab (S.Γ.map conjUpperHalfSpace) (α i),
      ∃ v, ∀ x, α i (γ x) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (α i x) :=
    fun i γ hγ => LowDimensionalTopology.exists_translation_of_mem_cuspStab hL.free (by
      rintro _ ⟨δ, hδ, rfl⟩
      obtain ⟨A, rfl⟩ := hΓ hδ
      obtain ⟨B, hB⟩ := exists_moebius_eq_sq A
      exact ⟨conjUpperHalfSpace (moebius B), by rw [← map_mul, hB]⟩) _ hγ (hα.height_eq i γ hγ)
  choose p hp q hq v w hvw hv hw hgen using fun i =>
    LowDimensionalTopology.exists_translation_basis hL hα i (htrans i)
  choose m hm hmp using fun i => (hp i).1
  choose l hl hlq using fun i => (hq i).1
  choose B L ht hB using fun i => exists_moebius_chart (α i)
  have hs : 0 < Real.exp (-1) := Real.exp_pos _
  set D := dilationMatrix (Real.exp (-1)) hs
  have hshift : ∀ i (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ),
      (∀ p, γ (B i • p) = B i • UpperHalfSpace.shift u p) → ∀ p, γ ((B i * D) • p) =
        (B i * D) • UpperHalfSpace.shift (u / (Real.exp (-1) : ℝ)) p := fun i γ u h p => by
    rw [mul_smul, mul_smul, h]
    exact congrArg _ (translation_dilationMatrix_smul _ hs u p)
  have hheight : ∀ i p, (α i (ι ((B i * D) • p))).height = Real.exp (-1) * p.t := fun i p => by
    rw [mul_smul, ht, dilationMatrix_smul_t]
  refine ⟨k, fun i => ⟨m i, hm i⟩, fun i => ⟨l i, hl i⟩, fun i => B i * D,
    fun i => L i (v i) / (Real.exp (-1) : ℝ), fun i => L i (w i) / (Real.exp (-1) : ℝ),
    fun i => ?_, fun i => ?_, fun i => ?_, fun i j γ hγ hne => ?_, ?_⟩
  · refine linearIndependent_pair_div ?_ hs.ne'
    have h := (hvw i).map' (L i).toLinearMap (L i).ker
    rwa [show ⇑(L i).toLinearMap ∘ ![v i, w i] = ![L i (v i), L i (w i)] from
      funext fun j => by fin_cases j <;> rfl] at h
  · exact hshift i _ _ (hB i _ _ (by rw [hmp]; exact hv i))
  · exact hshift i _ _ (hB i _ _ (by rw [hlq]; exact hw i))
  · obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨y, hy, hyx⟩⟩ := hne
    have hlow : ∀ z : UpperHalfSpace, 1 < z.t → Real.exp (-3) ≤ Real.exp (-1) * z.t := fun z hz =>
      (Real.exp_le_exp.2 (by norm_num)).trans (le_mul_of_one_le_right hs.le hz.le)
    obtain ⟨rfl, hst⟩ := hα.separated i j _ ⟨γ, hγ, rfl⟩ (ι ((B i * D) • x))
      ((hlow x hx).trans_eq (hheight i x).symm) (by
        rw [conjUpperHalfSpace_apply, ← hyx]
        exact (hlow y hy).trans_eq (hheight j y).symm)
    obtain ⟨s, t, hst⟩ := hgen i _ hst
    rw [← hmp, ← hlq, ← map_zpow, ← map_zpow, ← map_mul] at hst
    refine ⟨rfl, (conjUpperHalfSpace_injective hst).symm ▸ ?_⟩
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert (m i) {l i})) s)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert_of_mem _ (mem_singleton _))) t)
  · refine ⟨closedBall o R, isCompact_closedBall _ _, fun x => ?_⟩
    obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ | ⟨i, _, ⟨γ, hγ, rfl⟩, h⟩ := hα.cover (ι x)
    · rw [dist_comm, dist_conjUpperHalfSpace] at h
      refine ⟨γ⁻¹, inv_mem hγ, Or.inl (mem_closedBall.2 ?_)⟩
      rwa [← γ.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    · refine ⟨γ, hγ, Or.inr (mem_iUnion.2 ⟨i, (B i * D)⁻¹ • γ x, ?_, smul_inv_smul _ _⟩)⟩
      rw [conjUpperHalfSpace_apply, ← smul_inv_smul (B i * D) (γ x), hheight] at h
      exact h.trans_lt (mul_lt_of_lt_one_left (UpperHalfSpace.t_pos _)
        (Real.exp_lt_one_iff.2 (by norm_num)))

end Checks.ChernSimonsMetric

end
