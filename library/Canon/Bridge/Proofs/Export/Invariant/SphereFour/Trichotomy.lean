/-
The classes of the four-marked sphere: a twist word that is not parabolic, finite order, or a kept
circle.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SymmetricChart

/-!
# The trichotomy for mapping classes of the four-marked sphere

A power of a class fixes the marked points and reads in a symmetric chart as a twist word. If the
word is parabolic, a conjugate of the power is a power `T` of the half turn about the circle. When
`T` is trivial the class has finite order. Otherwise a combination `σ` of the half turn and the
symmetry keeps the circle and carries the missed point where the inverse of the class carries it;
the class times `σ` fixes that point and conjugates `T` into a class keeping the circle, so it is
a power of the half turn, and the class has a representative keeping the circle.

## Main results

* `Export.SphereFour.exists_word_or_keeps`: the trichotomy.
-/

noncomputable section

open Set Function Matrix Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff MatrixGroups

namespace Export.SphereFour

/-- The class of a word and that of another agree when the quotient has scalar matrix. -/
theorem turnClass_eq_of_isScalar {x y : FreeGroup Bool} (h : IsScalar (turnMatrix (x⁻¹ * y))) :
    turnClass x = turnClass y :=
  inv_mul_eq_one.1 (by rw [← map_inv, ← map_mul, turnClass_eq_one_iff.2 h])

/-- A parabolic twist word has the class of a conjugate of an even power of the left half turn. -/
theorem exists_conj_eq_of_isParabolic {w : FreeGroup Bool} (h : TwistMonodromy.IsParabolic w) :
    ∃ (v : FreeGroup Bool) (k : ℤ), twistHom Canon.Manifold.planeOrientation w =
      turnClass v * turnClass (.of false) ^ (2 * k) * (turnClass v)⁻¹ := by
  obtain ⟨u, g, n, rfl, hg⟩ := h
  obtain ⟨v, s, hvs⟩ : ∃ (v : FreeGroup Bool) (s : ℤ), turnClass (squareWord g) =
      turnClass v * turnClass (.of false) ^ (2 * s) * (turnClass v)⁻¹ := by
    simp only [← map_zpow, ← map_inv, ← map_mul]
    rcases hg with rfl | rfl | rfl
    · exact ⟨1, 1, by simp [squareWord, sq]⟩
    · refine ⟨.of false * .of true * .of false, 1, turnClass_eq_of_isScalar ?_⟩
      norm_num [IsScalar, squareWord, sq, map_mul, map_inv, map_zpow, zpow_ofNat, pow_succ,
        SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two]
    · refine ⟨.of false * .of true * .of false * .of true, -1, turnClass_eq_of_isScalar ?_⟩
      norm_num [IsScalar, squareWord, sq, map_mul, map_inv, map_zpow, zpow_ofNat, pow_succ,
        SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two]
  refine ⟨squareWord u * v, s * n, ?_⟩
  rw [← turnClass_squareWord]
  simp only [map_mul, map_zpow, map_inv, hvs, conj_zpow]
  rw [← _root_.zpow_mul, mul_assoc (2 : ℤ) s n]
  group

/-- Integral powers of a bijection keep a set that it keeps. -/
theorem image_zpow_eq {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {S : Set X}
    (h : f '' S = S) (n : ℤ) : (f ^ n : X ≃ₜ X) '' S = S := by
  have hs : f.symm '' S = S := by
    conv_lhs => rw [← h]
    rw [← image_comp, f.symm_comp_self, image_id]
  induction n using Int.induction_on with
  | zero => exact image_id S
  | succ i hi =>
    rw [_root_.zpow_add, zpow_one]
    exact (image_comp (f ^ (i : ℤ) : X ≃ₜ X) f S).trans (by rw [h, hi])
  | pred i hi =>
    rw [_root_.zpow_sub, zpow_one]
    exact (image_comp (f ^ (-i : ℤ) : X ≃ₜ X) f.symm S).trans (by rw [hs, hi])

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : ManifoldOrientation (𝓡 2) M} {ψ : ℂ → M} {P : Finset M}

omit [T2Space M] [CompactSpace M] in
/-- Integral powers of readings are readings. -/
theorem Reads.zpow {f : markedDiffeomorphismGroup o (P : Set M)}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (h : Reads ψ f g) (n : ℤ) : Reads ψ (f ^ n) (g ^ n) := by
  induction n using Int.induction_on with
  | zero => exact fun z => rfl
  | succ i hi => simpa [_root_.zpow_add] using hi.mul h
  | pred i hi => simpa [_root_.zpow_sub] using hi.mul h.inv

omit [T2Space M] [CompactSpace M] in
/-- A reading of a map keeping the image of a set keeps the set exactly when the map does. -/
theorem Reads.image_eq_iff (hψ : IsPlaneChart ψ P) {f : markedDiffeomorphismGroup o (P : Set M)}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (h : Reads ψ f g) {S : Set ℂ} :
    (f : M ≃ₜ M) '' (ψ '' S) = ψ '' S ↔ (g : ℂ ≃ₜ ℂ) '' S = S := by
  have e : (f : M ≃ₜ M) '' (ψ '' S) = ψ '' ((g : ℂ ≃ₜ ℂ) '' S) := by
    rw [image_image, image_image]
    exact image_congr fun z _ => (h z).symm
  rw [e]
  exact hψ.isOpenEmbedding.injective.image_injective.eq_iff

omit [T2Space M] [CompactSpace M] in
/-- Equal classes move the marked points alike. -/
theorem apply_eq_of_mk_eq {a b : markedDiffeomorphismGroup o (P : Set M)}
    (h : MappingClassGroup.mk o _ a = MappingClassGroup.mk o _ b) {x : M} (hx : x ∈ P) :
    (a : M ≃ₜ M) x = (b : M ≃ₜ M) x := by
  rw [← MappingClassGroup.coe_perm_mk_apply o (P : Set M) a ⟨x, hx⟩, h,
    MappingClassGroup.coe_perm_mk_apply o (P : Set M) b ⟨x, hx⟩]

/-- A class one of whose powers is a non-trivial even power of the half turn about the circle of
a symmetric chart has a representative that keeps the circle. -/
theorem exists_keeps_of_pow (hψ : IsPlaneChart ψ P)
    (hor : IsOrientationPreserving Canon.Manifold.planeOrientation o ψ) {p : M}
    (hp : range ψ = {p}ᶜ) {s E f : markedDiffeomorphismGroup o (P : Set M)}
    (hsp : (s : M ≃ₜ M) p = ψ 0) (hsm : (s : M ≃ₜ M) (ψ (-1)) = ψ 1)
    (hsc : (s : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet)
    (hEp : (E : M ≃ₜ M) p = p) (hE : Reads ψ E (turnDiffeo (.of false)))
    {N : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hT : MappingClassGroup.mk o _ (E ^ (2 * k)) = MappingClassGroup.mk o _ f ^ N)
    (hTP : ∀ x ∈ P, ((E ^ (2 * k) : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) x = x) :
    ∃ f' : markedDiffeomorphismGroup o (P : Set M),
      MappingClassGroup.mk o _ f' = MappingClassGroup.mk o _ f ∧
      (f' : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet := by
  obtain ⟨q', hq', hPq⟩ := hψ.exists_infinity
  have hqp : q' = p := singleton_injective (compl_injective (hq'.symm.trans hp))
  subst hqp
  have hL : turnDiffeo (FreeGroup.of false) = turn false := FreeGroup.lift_apply_of
  have hEc : (E : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet :=
    (hE.image_eq_iff hψ).2 (by rw [hL]; exact turn_false_image_circleSet)
  have hE0 : (E : M ≃ₜ M) (ψ 0) = ψ (-1) := by
    rw [← hE 0, hL, (turn_apply false).1]
    rfl
  -- a combination of the half turn and the symmetry
  obtain ⟨σ, hσp, hσc⟩ : ∃ σ : markedDiffeomorphismGroup o (P : Set M),
      (σ : M ≃ₜ M) q' = (f : M ≃ₜ M).symm q' ∧
        (σ : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet := by
    have hq : (f : M ≃ₜ M).symm q' ∈ (P : Set M) :=
      (f⁻¹).2.2.2.subset ⟨q', hPq.symm.subset (mem_insert _ _), rfl⟩
    have hq'' := hPq.subset hq
    simp only [points, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      mem_insert_iff, mem_singleton_iff] at hq''
    rcases hq'' with h | h | h | h <;> rw [h]
    · exact ⟨1, rfl, image_id _⟩
    · refine ⟨E * s, (congrArg _ hsp).trans hE0, ?_⟩
      exact (image_comp (E : M ≃ₜ M) (s : M ≃ₜ M) _).trans (by rw [hsc, hEc])
    · exact ⟨s, hsp, hsc⟩
    · refine ⟨s * (E * s), ?_, ?_⟩
      · show (s : M ≃ₜ M) ((E : M ≃ₜ M) ((s : M ≃ₜ M) q')) = ψ 1
        rw [hsp, hE0, hsm]
      · refine (image_comp (s : M ≃ₜ M) ((E * s : markedDiffeomorphismGroup o (P : Set M)) :
          M ≃ₜ M) _).trans ?_
        rw [show ((E * s : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) ''
          (ψ '' circleSet) = ψ '' circleSet from
          (image_comp (E : M ≃ₜ M) (s : M ≃ₜ M) _).trans (by rw [hsc, hEc]), hsc]
  set T := E ^ (2 * k) with hTdef
  have hTc : (T : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet := by
    have := image_zpow_eq hEc (2 * k)
    rwa [← Subgroup.coe_zpow] at this
  have hTp : (T : M ≃ₜ M) q' = q' := hTP q' (Finset.mem_coe.1 (hPq.symm.subset (mem_insert _ _)))
  have hTr : Reads ψ T (turnDiffeo (.of false) ^ (2 * k)) := hE.zpow _
  have hf2 : ((f * σ : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) q' = q' := by
    show (f : M ≃ₜ M) ((σ : M ≃ₜ M) q') = q'
    rw [hσp, Homeomorph.apply_symm_apply]
  obtain ⟨h, hh⟩ := exists_reads hψ hor hp _ hf2
  obtain ⟨u, hu⟩ := exists_turnClass_eq h
  have hc2 : ((σ⁻¹ * T * σ : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) q' = q' := by
    show (σ : M ≃ₜ M).symm ((T : M ≃ₜ M) ((σ : M ≃ₜ M) q')) = q'
    rw [hσp, hTP ((f : M ≃ₜ M).symm q') (Finset.mem_coe.1 ((f⁻¹).2.2.2.subset
      ⟨q', hPq.symm.subset (mem_insert _ _), rfl⟩)), ← hσp, Homeomorph.symm_apply_apply]
  obtain ⟨r, hr⟩ := exists_reads hψ hor hp _ hc2
  have hrc : (r : ℂ ≃ₜ ℂ) '' circleSet = circleSet := by
    refine (hr.image_eq_iff hψ).1 ?_
    show ((σ : M ≃ₜ M).symm ∘ (T : M ≃ₜ M) ∘ (σ : M ≃ₜ M)) '' (ψ '' circleSet) = _
    rw [image_comp, image_comp, hσc, hTc]
    conv_lhs => rw [← hσc]
    rw [← image_comp, Homeomorph.symm_comp_self, image_id]
  have hfix : (((f * σ)⁻¹ * T * (f * σ) : markedDiffeomorphismGroup o (P : Set M)) :
      M ≃ₜ M) q' = q' := by
    show ((f * σ : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M).symm
      ((T : M ≃ₜ M) (((f * σ : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) q')) = q'
    rw [hf2, hTp, Homeomorph.symm_apply_eq, hf2]
  have hclass : MappingClassGroup.mk o _ (σ⁻¹ * T * σ) =
      MappingClassGroup.mk o _ ((f * σ)⁻¹ * T * (f * σ)) := by
    simp only [map_mul, map_inv, hT]
    group
  have hrclass : MappingClassGroup.mk _ _ r =
      turnClass (u⁻¹ * .of false ^ (2 * k) * u) := by
    rw [(mk_eq_mk_iff_of_reads hψ hp hc2 hfix hr ((hh.inv.mul hTr).mul hh)).1 hclass]
    simp only [map_mul, map_inv, map_zpow, hu]
    rfl
  obtain ⟨j, hj⟩ := exists_eq_zpow_of_conj_keeps (mul_ne_zero two_ne_zero hk) hrclass hrc
  have hEj : ((E ^ j : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) q' = q' := by
    have := image_zpow_eq (S := {q'}) (f := (E : M ≃ₜ M)) (by rw [image_singleton, hEp]) j
    rw [← Subgroup.coe_zpow, image_singleton] at this
    exact singleton_injective this
  have hfE : MappingClassGroup.mk o _ (f * σ) = MappingClassGroup.mk o _ (E ^ j) := by
    refine (mk_eq_mk_iff_of_reads hψ hp hf2 hEj hh (hE.zpow j)).2 ?_
    rw [← hu, hj, map_zpow]
    rfl
  refine ⟨E ^ j * σ⁻¹, ?_, ?_⟩
  · rw [map_mul, ← hfE, ← map_mul, mul_inv_cancel_right]
  · have hσi : (σ : M ≃ₜ M).symm '' (ψ '' circleSet) = ψ '' circleSet := by
      conv_lhs => rw [← hσc]
      rw [← image_comp, Homeomorph.symm_comp_self, image_id]
    refine (image_comp ((E ^ j : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M)
      (σ : M ≃ₜ M).symm _).trans ?_
    rw [hσi, Subgroup.coe_zpow, image_zpow_eq hEc]

/-- **The trichotomy.** A class of the sphere with four marked points has a power that reads in
some chart as a twist word that is not parabolic, or it has finite order, or it has a
representative that keeps the circle round two of the points of some chart. -/
theorem exists_word_or_keeps (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) (f : markedDiffeomorphismGroup o (P : Set M)) :
    (∃ (ψ : ℂ → M) (hψ : IsPlaneChart ψ P)
        (hor : IsOrientationPreserving Canon.Manifold.planeOrientation o ψ) (N : ℕ)
        (g : markedDiffeomorphismGroup o (P : Set M)) (hg : ∀ p ∈ P, (g : M ≃ₜ M) p = p)
        (w : FreeGroup Bool),
        MappingClassGroup.mk o _ g = MappingClassGroup.mk o _ f ^ N ∧
        twistHom Canon.Manifold.planeOrientation w =
          MappingClassGroup.mk _ _ (hψ.readMarked hor g hg) ∧
        ¬ TwistMonodromy.IsParabolic w) ∨
      IsOfFinOrder (MappingClassGroup.mk o _ f) ∨
      ∃ (ψ : ℂ → M) (f' : markedDiffeomorphismGroup o (P : Set M)), IsPlaneChart ψ P ∧
        MappingClassGroup.mk o _ f' = MappingClassGroup.mk o _ f ∧
        (f' : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet := by
  obtain ⟨ψ, p, s, hψ, hor, hp, hsp, hsm, hsc⟩ := exists_symmetric_chart o hM hP
  set N := orderOf (MappingClassGroup.perm o (P : Set M) (MappingClassGroup.mk o _ f)) with hN
  have hN0 : 0 < N := orderOf_pos _
  obtain ⟨g, hgf⟩ := MappingClassGroup.mk_surjective o (P : Set M)
    (MappingClassGroup.mk o _ f ^ N)
  have hg : ∀ x ∈ P, (g : M ≃ₜ M) x = x := fun x hx => by
    have h := MappingClassGroup.coe_perm_mk_apply o (P : Set M) g ⟨x, hx⟩
    rw [hgf, map_pow, hN, pow_orderOf_eq_one] at h
    exact h.symm
  set g' := hψ.readMarked hor g hg
  have hfixed : ∀ q ∈ points, (g' : ℂ ≃ₜ ℂ) q = q := fun q hq => hψ.read_apply_point _ hg hq
  obtain ⟨w, hw⟩ := exists_mk_eq_twistHom g' (hfixed 0 (by simp [points]))
    (hfixed (-1) (by simp [points])) (hfixed 1 (by simp [points]))
  by_cases hpar : TwistMonodromy.IsParabolic w
  swap
  · exact .inl ⟨ψ, hψ, hor, N, g, hg, w, hgf, hw, hpar⟩
  have hpP : p ∈ P := by
    obtain ⟨q, hq, hPq⟩ := hψ.exists_infinity
    have hqp : q = p := singleton_injective (compl_injective (hq.symm.trans hp))
    exact Finset.mem_coe.1 (hPq.symm.subset (hqp ▸ mem_insert _ _))
  have hrg : Reads ψ g g' := hψ.apply_read _ hg
  obtain ⟨v, k, hvk⟩ := exists_conj_eq_of_isParabolic hpar
  rcases eq_or_ne k 0 with rfl | hk
  · refine .inr (.inl (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN0, ?_⟩))
    rw [← hgf]
    refine mk_eq_one_of_reads_one hψ hp (hg p hpP) hrg ?_
    rw [← hw, hvk, mul_zero, _root_.zpow_zero, mul_one, mul_inv_cancel]
  obtain ⟨V, hVp, hV⟩ := exists_reads_turnDiffeo (o := o) hψ hp v
  obtain ⟨E, hEp, hE⟩ := exists_reads_turnDiffeo (o := o) hψ hp (FreeGroup.of false)
  have hg1 : ∀ x ∈ P, ((V⁻¹ * g * V : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) x = x :=
    fun x hx => by
      show (V : M ≃ₜ M).symm ((g : M ≃ₜ M) ((V : M ≃ₜ M) x)) = x
      rw [hg _ (Finset.mem_coe.1 (V.2.2.2.subset ⟨x, Finset.mem_coe.2 hx, rfl⟩)),
        Homeomorph.symm_apply_apply]
  have hT : MappingClassGroup.mk o _ (V⁻¹ * g * V) =
      MappingClassGroup.mk o _ (E ^ (2 * k)) := by
    have hEk : ((E ^ (2 * k) : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) p = p := by
      have := image_zpow_eq (S := {p}) (f := (E : M ≃ₜ M)) (by rw [image_singleton, hEp]) (2 * k)
      rw [← Subgroup.coe_zpow, image_singleton] at this
      exact singleton_injective this
    refine (mk_eq_mk_iff_of_reads hψ hp (hg1 p hpP) hEk ((hV.inv.mul hrg).mul hV) (hE.zpow _)).2 ?_
    rw [map_mul, map_mul, map_inv, map_zpow, ← hw, hvk]
    show (turnClass v)⁻¹ * _ * turnClass v = turnClass (.of false) ^ (2 * k)
    group
  obtain ⟨f', hf', hc⟩ := exists_keeps_of_pow hψ hor hp hsp hsm hsc hEp hE hk
    (f := V⁻¹ * f * V) (N := N) (by
      rw [← hT, map_mul, map_mul, hgf, map_mul, map_mul, map_inv]
      exact (conj_pow (a := (MappingClassGroup.mk o _ V)⁻¹)).symm.trans (by rw [inv_inv]))
    fun x hx => (apply_eq_of_mk_eq hT hx).symm.trans (hg1 x hx)
  refine .inr (.inr ⟨fun z => (V : M ≃ₜ M) (ψ z), V * f' * V⁻¹, isPlaneChart_comp hψ V, ?_, ?_⟩)
  · rw [map_mul, map_mul, hf', map_mul, map_mul, map_inv]
    group
  · show ((V : M ≃ₜ M) ∘ (f' : M ≃ₜ M) ∘ (V : M ≃ₜ M).symm) ''
      ((fun z => (V : M ≃ₜ M) (ψ z)) '' circleSet) = (fun z => (V : M ≃ₜ M) (ψ z)) '' circleSet
    rw [← image_image (V : M ≃ₜ M) ψ, ← image_comp, comp_assoc, comp_assoc,
      Homeomorph.symm_comp_self, comp_id, image_comp, hc]

end Export.SphereFour

end
