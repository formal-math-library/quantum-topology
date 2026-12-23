/-
Isotopy classes of smooth curves on an oriented surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Surface.CurveClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Equivalence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Surface.CutSystem.Action.Proofs.Homotopic

/-!
# Classes of smooth curves

A smooth simple closed curve has an isotopy class.  Curves of one class are freely homotopic up
to direction, and disjoint curves that do not separate are carried by one smooth isotopy onto
disjoint curves to which they are freely homotopic.

## Main results

* `Canon.SimpleClosedCurve.curveClass`: the class of a smooth curve.
* `Canon.SimpleClosedCurve.exists_loopHomotopic_of_curveClass_eq`: one class, one homotopy class.
* `Canon.exists_isCompactlyIsotopicToId_image_iUnion_eq`: homotopic families are isotopic.
* `Canon.exists_isCompactlyIsotopicToId_forall_image_eq`: the same, curve by curve.
-/

noncomputable section

open Set Function Surface FurtherProofs
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace SimpleClosedCurve

/-- The points of a smooth simple closed curve form a simple closed curve. -/
theorem isSimpleClosedCurve_range (γ : SimpleClosedCurve (𝓡 2) F) :
    IsSimpleClosedCurve γ.range := by
  let f : AddCircle (1 : ℝ) → F := γ.periodic.lift
  have hf : ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = γ t := fun t => γ.periodic.lift_coe t
  have hfc : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2
      (γ.contMDiff_toFun.continuous.congr fun t => (hf t).symm)
  have hfi : Injective f := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    obtain ⟨k, hk⟩ := γ.injective_mod a b (by simpa [hf] using hxy)
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
    rw [hk, AddCircle.coe_add, hk0, add_zero]
  refine ⟨f ∘ (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm,
    (hfc.isClosedEmbedding hfi).isEmbedding.comp (Homeomorph.isEmbedding _), ?_⟩
  rw [(Homeomorph.surjective _).range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    exact ⟨a, (hf a).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, hf t⟩

/-- The isotopy class of a smooth simple closed curve. -/
def curveClass (γ : SimpleClosedCurve (𝓡 2) F) : CurveClass F :=
  CurveClass.mk γ.range γ.isSimpleClosedCurve_range

/-- Two curves with the same points have the same class. -/
theorem curveClass_eq_of_range_eq {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.range = δ.range) :
    γ.curveClass = δ.curveClass :=
  CurveClass.mk_eq_mk_iff.2 (h ▸ .refl _)

/-- An isotopy of the surface keeps the class of a curve. -/
theorem curveClass_eq_of_image {γ δ : SimpleClosedCurve (𝓡 2) F} {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (e : h '' γ.range = δ.range) :
    γ.curveClass = δ.curveClass := by
  obtain ⟨Φ, hΦ, -, h0, rfl, K, hK, hfix⟩ := hh
  refine CurveClass.mk_eq_mk_iff.2 ⟨fun t => (Φ t).toHomeomorph,
    hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_,
    ⟨K, hK, fun t => hfix t⟩, ?_⟩
  · exact Homeomorph.ext fun x => by simpa using h0 x
  · simpa using e

/-- Curves of one class are freely homotopic, up to direction. -/
theorem exists_loopHomotopic_of_curveClass_eq {γ δ : SimpleClosedCurve (𝓡 2) F}
    (h : γ.curveClass = δ.curveClass) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ.toFun fun s => δ (ε * s) := by
  obtain ⟨G, hG, h0, -, him⟩ := CurveClass.mk_eq_mk_iff.1 h
  have hγ := γ.contMDiff_toFun.continuous
  have hmid : LoopHomotopic γ.toFun fun t => G 1 (γ t) :=
    ⟨fun p => G (projIcc (0 : ℝ) 1 zero_le_one p.1) (γ p.2),
      hG.comp (f := fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1, γ p.2))
        ((continuous_projIcc.comp continuous_fst).prodMk (hγ.comp continuous_snd)),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 0) (γ t) = γ t
        rw [projIcc_left]
        exact DFunLike.congr_fun h0 (γ t),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 1) (γ t) = G 1 (γ t)
        rw [projIcc_right]
        rfl,
      fun u t => congrArg _ (γ.periodic t)⟩
  obtain ⟨ε, hε, h'⟩ := LoopHomotopic.of_range_subset_range (α := fun t => G 1 (γ t))
    (β := δ.toFun) ((G 1).continuous.comp hγ) (fun t => congrArg _ (γ.periodic t))
    (fun t t' e => γ.injective_mod t t' ((G 1).injective e)) δ.contMDiff_toFun.continuous
    δ.periodic δ.injective_mod
    (range_subset_iff.2 fun t => him.subset (mem_image_of_mem _ ⟨t, rfl⟩))
  exact ⟨ε, hε, hmid.trans h'⟩

end SimpleClosedCurve

variable [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Disjoint smooth curves, run in either direction and carried over by a diffeomorphism to a
surface modelled on the half-plane, form a curve system there. -/
theorem isCurveSystem_comp {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) {n : ℕ}
    {z : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hz : Pairwise fun i j => Disjoint (z i).range (z j).range) {δ : Fin n → ℝ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) : Surface.IsCurveSystem fun i s => Φ ((z i) (δ i * s)) := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s => (z i).toFun (δ i * s) := fun i =>
    (z i).contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun i => Φ.contMDiff.comp (hsm i), fun i s => congrArg Φ ?_, fun i t h0 => ?_,
    fun i j t t' he => ?_, fun i t => BoundarylessManifold.isInteriorPoint⟩
  · rcases hδ i with h1 | h1 <;> rw [h1]
    · simpa using (z i).periodic s
    · rw [show (-1 : ℝ) * (s + 1) = -1 * s - 1 by ring]
      exact (z i).periodic.sub_eq _
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (z i).toFun (δ i * s)) t :=
      (hsm i).mdifferentiableAt (by simp)
    rw [show (fun s => Φ ((z i).toFun (δ i * s))) = Φ ∘ fun s => (z i).toFun (δ i * s) from rfl,
      mfderiv_comp t (Φ.mdifferentiable (by simp) _) hd] at h0
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (z i).toFun (δ i * s)) t (1 : ℝ) = 0 :=
      (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
        ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
    rw [show (fun s => (z i).toFun (δ i * s)) = fun s => (z i).toFun (δ i * s + 0) from
      funext fun s => by rw [add_zero]] at h2
    rcases smul_eq_zero.1 (((z i).mfderiv_affine_comp (δ i) 0 t).symm.trans h2) with h5 | h5
    · rcases hδ i with h6 | h6 <;> simp [h6] at h5
    · exact (z i).immersion _ h5
  · have he' := Φ.injective he
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hz hij) (mem_range_self _) ⟨_, he'.symm⟩
    obtain ⟨k, hk⟩ := (z i).injective_mod _ _ he'
    refine ⟨rfl, ?_⟩
    rcases hδ i with h1 | h1 <;> rw [h1] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

/-- A boundaryless surface is diffeomorphic to one modelled on the half-plane. -/
theorem exists_overHalfSpace_two (o : ManifoldOrientation (𝓡 2) F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanHalfSpace 2) M) (_ : IsManifold (𝓡∂ 2) ∞ M)
      (_ : BoundarylessManifold (𝓡∂ 2) M) (_ : Manifold.Orientation (𝓡∂ 2) M),
      Nonempty (F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) := by
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin
    (Manifold.Orientation.ofOther o)
  refine ⟨M, _, Φ.toHomeomorph.t2Space, _, inferInstance, ?_, o', ⟨Φ⟩⟩
  exact ⟨fun p => ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A single curve that does not separate, seen on the half-plane model, bounds no disc. -/
theorem not_boundsSmoothDisk_image {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M)
    (γ : SimpleClosedCurve (𝓡 2) F) (hγ : IsPreconnected γ.rangeᶜ) :
    ¬ BoundsSmoothDisk (Φ '' γ.range) := by
  have hs := isCurveSystem_comp Φ (z := fun _ : Fin 1 => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => 1) fun _ => .inl rfl
  have hr : ∀ _i : Fin 1, range (fun s => Φ (γ (1 * s))) = Φ '' γ.range := fun _ => by
    simp [SimpleClosedCurve.range, ← range_comp, Function.comp_def]
  have := not_boundsSmoothDisk_of_isPreconnected_compl hs (by
    rw [iUnion_congr hr, iUnion_const]
    exact Φ.toHomeomorph.image_compl _ ▸
      hγ.image _ Φ.contMDiff.continuous.continuousOn) 0
  rwa [hr 0] at this

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The points of a curve run in either direction. -/
theorem SimpleClosedCurve.range_comp_mul {X : Type*} (γ : SimpleClosedCurve (𝓡 2) F) (f : F → X)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) : Set.range (fun s => f (γ (δ * s))) = f '' γ.range := by
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, Set.mem_range_self _, rfl⟩) ?_
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨δ * u, ?_⟩
  rcases hδ with h1 | h1 <;> simp [h1]

/-- A curve that does not separate is not freely homotopic to a constant. -/
theorem SimpleClosedCurve.not_loopHomotopic_const (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) (hγ : IsPreconnected γ.rangeᶜ) (x : F) :
    ¬ LoopHomotopic γ.toFun fun _ => x := by
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := exists_overHalfSpace_two o
  intro hnull
  have hs := isCurveSystem_comp Φ (z := fun _ : Fin 1 => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => 1) fun _ => .inl rfl
  have hmulti : IsSmoothMulticurve (⋃ _i : Fin 1, Set.range fun s => Φ (γ (1 * s))) :=
    ⟨1, _, fun i => ⟨CurveIsotopy.isSmoothSimpleClosedCurve hs i, by
      rw [γ.range_comp_mul _ (.inl rfl)]
      exact not_boundsSmoothDisk_image Φ γ hγ⟩, CurveIsotopy.pairwise_disjoint_range hs, rfl⟩
  refine CurveIsotopy.not_nullHomotopic o' hs hmulti 0 (Φ x) ?_
  have := hnull.comp Φ.contMDiff.continuous
  simpa [Function.comp_def] using this

/-- Disjoint curves, none null-homotopic, are carried by one smooth isotopy onto disjoint curves to
which they are freely homotopic up to direction. -/
theorem exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic [CompactSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {n : ℕ} {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hne : ∀ i z, ¬ LoopHomotopic (x i).toFun fun _ => z)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (h : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (x i).toFun fun s => (y i) (ε * s)) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ h '' (⋃ i, (x i).range) = ⋃ i, (y i).range := by
  choose ε hε hH using h
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := exists_overHalfSpace_two o
  have hγ := isCurveSystem_comp Φ hx (δ := fun _ => 1) fun _ => .inl rfl
  have hγ' := isCurveSystem_comp Φ hy hε
  obtain ⟨-, Ψ, h1, h0, him⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ'
    (fun i z hz => hne i (Φ.symm z) (by
      simpa [Function.comp_def] using hz.comp Φ.symm.continuous)) fun i => by
      have := (hH i).comp Φ.contMDiff.continuous
      simpa [Function.comp_def] using this
  simp only [fun i => (x i).range_comp_mul Φ (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1),
    fun i => (y i).range_comp_mul Φ (hε i), ← image_iUnion] at him
  have hinv : ∀ q, (Ψ.symm q).1 = q.1 := fun q => by
    have := h1 (Ψ.symm q)
    rw [Ψ.apply_symm_apply] at this
    exact this.symm
  let G : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) := fun t =>
    { toFun := fun p => Φ.symm (Ψ (t, Φ p)).2
      invFun := fun p => Φ.symm (Ψ.symm (t, Φ p)).2
      left_inv := fun p => by
        have e : Ψ (t, Φ p) = (t, (Ψ (t, Φ p)).2) := Prod.ext (h1 _) rfl
        simp only [Φ.apply_symm_apply]
        rw [← e, Ψ.symm_apply_apply, Φ.symm_apply_apply]
      right_inv := fun p => by
        have e : Ψ.symm (t, Φ p) = (t, (Ψ.symm (t, Φ p)).2) := Prod.ext (hinv _) rfl
        simp only [Φ.apply_symm_apply]
        rw [← e, Ψ.apply_symm_apply, Φ.symm_apply_apply]
      contMDiff_toFun := Φ.symm.contMDiff.comp (contMDiff_snd.comp
        (Ψ.contMDiff.comp (contMDiff_const.prodMk Φ.contMDiff)))
      contMDiff_invFun := Φ.symm.contMDiff.comp (contMDiff_snd.comp
        (Ψ.symm.contMDiff.comp (contMDiff_const.prodMk Φ.contMDiff))) }
  refine ⟨G 1, ⟨G, Φ.symm.contMDiff.comp (contMDiff_snd.comp (Ψ.contMDiff.comp
      (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)))),
    Φ.symm.contMDiff.comp (contMDiff_snd.comp (Ψ.symm.contMDiff.comp
      (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)))), fun p => ?_, rfl, univ,
    isCompact_univ, fun t p hp => absurd (mem_univ p) hp⟩, ?_⟩
  · show Φ.symm (Ψ ((0 : ℝ), Φ p)).2 = p
    rw [h0, Φ.symm_apply_apply]
  · rw [show ⇑(G 1) = Φ.symm ∘ (fun p => (Ψ (1, p)).2) ∘ Φ from rfl, image_comp, image_comp, him,
      ← image_comp]
    simp

/-- Disjoint curves, none separating, are carried by one smooth isotopy onto disjoint curves to
which they are freely homotopic up to direction. -/
theorem exists_isCompactlyIsotopicToId_image_iUnion_eq [CompactSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {n : ℕ} {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hne : ∀ i, IsPreconnected (x i).rangeᶜ)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (h : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (x i).toFun fun s => (y i) (ε * s)) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ h '' (⋃ i, (x i).range) = ⋃ i, (y i).range :=
  exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic o hx
    (fun i => (x i).not_loopHomotopic_const o (hne i)) hy h

/-- A curve that does not separate has the class of each curve to which it is freely homotopic up
to direction. -/
theorem SimpleClosedCurve.curveClass_eq_of_loopHomotopic [CompactSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {γ δ : SimpleClosedCurve (𝓡 2) F}
    (hγ : IsPreconnected γ.rangeᶜ)
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ.toFun fun s => δ (ε * s)) :
    γ.curveClass = δ.curveClass := by
  obtain ⟨f, hf, him⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq o
    (x := fun _ : Fin 1 => γ) (y := fun _ => δ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hγ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => h
  exact SimpleClosedCurve.curveClass_eq_of_image hf (by simpa [iUnion_const] using him)

/-- Disjoint curves, none separating, are carried by one isotopy onto disjoint curves of the same
classes, each onto its own when the classes differ. -/
theorem exists_isCompactlyIsotopicToId_forall_image_eq [CompactSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {n : ℕ} {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hne : ∀ i, IsPreconnected (x i).rangeᶜ)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (hd : Injective fun i => (y i).curveClass) (h : ∀ i, (x i).curveClass = (y i).curveClass) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ ∀ i, h '' (x i).range = (y i).range := by
  obtain ⟨f, hf, him⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq o hx hne hy fun i =>
    SimpleClosedCurve.exists_loopHomotopic_of_curveClass_eq (h i)
  obtain ⟨Φ, -, -, -, rfl, -⟩ := id hf
  refine ⟨_, hf, fun i => ?_⟩
  -- the image is one of the curves
  obtain ⟨x', hx', -⟩ := (x i).exists_map (IsTwistGenerated.of_isotopy hf)
  have hr : x'.range = Φ 1 '' (x i).range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hx', range_comp]
  obtain ⟨j, hj⟩ : ∃ j, x'.range ⊆ (y j).range := by
    have hsub : x'.range ⊆ ⋃ j, (y j).range :=
      him ▸ hr ▸ image_mono (subset_iUnion (fun i => (x i).range) i)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub ⟨0, rfl⟩)
    refine ⟨j, fun p hp => by_contra fun hpj => ?_⟩
    have hcl : IsClosed (⋃ k : {k // k ≠ j}, (y k).range) :=
      isClosed_iUnion_of_finite fun k => (y k).isCompact_range.isClosed
    have hcov : x'.range ⊆ (y j).range ∪ ⋃ k : {k // k ≠ j}, (y k).range := fun q hq => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hq)
      by_cases hkj : k = j
      · exact .inl (hkj ▸ hk)
      · exact .inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩)
    obtain ⟨q, -, hq, hq'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range x'.contMDiff_toFun.continuous) _ _ (y j).isCompact_range.isClosed hcl
      hcov ⟨_, ⟨0, rfl⟩, hj⟩ ⟨p, hp, (hcov hp).resolve_left hpj⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq'
    exact disjoint_left.1 (hy k.2) hk hq
  have heq : x'.range = (y j).range :=
    range_eq_of_range_subset_range x'.contMDiff_toFun.continuous x'.periodic x'.injective_mod
      (y j).contMDiff_toFun.continuous (y j).periodic (y j).injective_mod hj
  obtain rfl : i = j := hd <| by
    show (y i).curveClass = (y j).curveClass
    rw [← h i, SimpleClosedCurve.curveClass_eq_of_image hf hr.symm,
      SimpleClosedCurve.curveClass_eq_of_range_eq heq]
  rw [← hr, heq]

end Canon
