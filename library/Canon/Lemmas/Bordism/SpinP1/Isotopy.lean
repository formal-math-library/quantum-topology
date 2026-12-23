/-
Mapping cylinders along an isotopy that carries both structures.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Bordism.SpinP1.MappingCylinder
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Isotopies that carry both structures

Let `F` be an isotopy of surfaces with a spin structure and a `p₁`-structure.  If every stage
carries the `p₁`-structure, and the frames move without a sign, then the mapping cylinders of the
first and the last stage represent the same morphism.

## Main results

* `BordismB.SpinP1Bordism.IsMappingCylinder.equiv_of_isotopy`
-/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

variable {N : ClosedOrientedManifold 2}

/-- The tracks of an isotopy that starts at the identity, slowed down and scaled, form a family of
diffeomorphisms of the cylinder. -/
theorem exists_cylinderFamily (H : ℝ → N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × N.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) :
    ∃ Ψ : ℝ → (cylinder N).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (cylinder N).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × (cylinder N).carrier => Ψ p.1 p.2) ∧
      (∀ s w, cylinderDiffeomorph N (Ψ s w) = ((cylinderDiffeomorph N w).1,
        H (s * CGP.isotopyTime (cylinderDiffeomorph N w).1) (cylinderDiffeomorph N w).2)) ∧
      ∀ s, (cylinder N).orientation.Preserves (cylinder N).orientation (Ψ s) := by
  have h := fun s : ℝ => CGP.exists_cylinderTrack N (fun t => H (s * t))
    (hH.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)) (by simpa using h0)
  choose Φ hΦ _ hΦo using h
  have ho := preserves_cylinderDiffeomorph_symm N
  have hΨ : ∀ s w, cylinderDiffeomorph N ((cylinderDiffeomorph N).trans ((Φ s).trans
      (cylinderDiffeomorph N).symm) w) = ((cylinderDiffeomorph N w).1,
        H (s * CGP.isotopyTime (cylinderDiffeomorph N w).1) (cylinderDiffeomorph N w).2) :=
    fun s w => ((cylinderDiffeomorph N).apply_symm_apply _).trans (hΦ s _)
  refine ⟨fun s => (cylinderDiffeomorph N).trans ((Φ s).trans (cylinderDiffeomorph N).symm), ?_, hΨ,
    fun s => ?_⟩
  · refine ((cylinderDiffeomorph N).symm.contMDiff.comp (contMDiff_fst.comp ((cylinderDiffeomorph
      N).contMDiff.comp contMDiff_snd) |>.prodMk (hH.comp (ContMDiff.prodMk (contMDiff_fst.mul
        (CGP.contDiff_isotopyTime.contMDiff.comp ((P1Cylinder.contMDiff_height N).comp
          contMDiff_snd))) ((P1Cylinder.contMDiff_proj N).comp contMDiff_snd))))).congr fun p => ?_
    exact (cylinderDiffeomorph N).injective ((hΨ p.1 p.2).trans
      ((cylinderDiffeomorph N).apply_symm_apply _).symm)
  · exact ho.diffeomorph_symm.diffeomorph_trans ((hΦo s).diffeomorph_trans ho)

/-- The tangent vectors of a cylinder under a self-map that keeps the heights and, near their
foot, acts on all slices alike. -/
theorem tangentMap_of_slices {ψ : (cylinder N).carrier → (cylinder N).carrier}
    {K : N.carrier → N.carrier} {v : TangentBundle (𝓡∂ 3) (cylinder N).carrier}
    (hψ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ψ v.proj) (hK : MDifferentiable (𝓡 2) (𝓡 2) K)
    (h : ∀ᶠ w in 𝓝 v.proj, cylinderDiffeomorph N (ψ w) =
      ((cylinderDiffeomorph N w).1, K (cylinderDiffeomorph N w).2)) :
    tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (P1Cylinder.height N) (tangentMap (𝓡∂ 3) (𝓡∂ 3) ψ v) =
        tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (P1Cylinder.height N) v ∧
      tangentMap (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj N) (tangentMap (𝓡∂ 3) (𝓡∂ 3) ψ v) =
        tangentMap (𝓡 2) (𝓡 2) K (tangentMap (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj N) v) := by
  have hh : P1Cylinder.height N ∘ ψ =ᶠ[𝓝 v.proj] P1Cylinder.height N :=
    h.mono fun w hw => congrArg (fun z => (z.1 : ℝ)) hw
  have hp : P1Cylinder.proj N ∘ ψ =ᶠ[𝓝 v.proj] K ∘ P1Cylinder.proj N :=
    h.mono fun w hw => congrArg Prod.snd hw
  constructor
  · rw [← tangentMap_comp_at v ((P1Cylinder.contMDiff_height N).mdifferentiable (by simp) _) hψ]
    exact Bundle.TotalSpace.ext hh.self_of_nhds (heq_of_eq (DFunLike.congr_fun hh.mfderiv_eq v.2))
  · rw [← tangentMap_comp_at v ((P1Cylinder.contMDiff_proj N).mdifferentiable (by simp) _) hψ,
      ← tangentMap_comp_at v (hK _) ((P1Cylinder.contMDiff_proj N).mdifferentiable (by simp) _)]
    exact Bundle.TotalSpace.ext hp.self_of_nhds (heq_of_eq (DFunLike.congr_fun hp.mfderiv_eq v.2))

section Track

variable {H : ℝ → N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
  {Ψ : ℝ → (cylinder N).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (cylinder N).carrier}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × (cylinder N).carrier => Ψ p.1 p.2)
  (hH : ∀ s w, cylinderDiffeomorph N (Ψ s w) = ((cylinderDiffeomorph N w).1,
    H (s * CGP.isotopyTime (cylinderDiffeomorph N w).1) (cylinderDiffeomorph N w).2))
  (hΨo : ∀ s, (cylinder N).orientation.Preserves (cylinder N).orientation (Ψ s))

include hH in
/-- Near the lower end the track acts by one stage of the isotopy. -/
theorem eventually_track_of_lt (s : ℝ) {w : (cylinder N).carrier}
    (hw : P1Cylinder.height N w < 1 / 3) :
    ∀ᶠ w in 𝓝 w, cylinderDiffeomorph N (Ψ s w) =
      ((cylinderDiffeomorph N w).1, H s (cylinderDiffeomorph N w).2) := by
  filter_upwards [(P1Cylinder.contMDiff_height N).continuous.continuousAt.eventually_lt_const hw]
    with w (hw : ((cylinderDiffeomorph N w).1 : ℝ) < 1 / 3)
  rw [hH, CGP.isotopyTime_of_le hw.le, mul_one]

include hH in
/-- Near the upper end the track acts by the first stage of the isotopy. -/
theorem eventually_track_of_gt (s : ℝ) {w : (cylinder N).carrier}
    (hw : 2 / 3 < P1Cylinder.height N w) :
    ∀ᶠ w in 𝓝 w, cylinderDiffeomorph N (Ψ s w) =
      ((cylinderDiffeomorph N w).1, H 0 (cylinderDiffeomorph N w).2) := by
  filter_upwards [(P1Cylinder.contMDiff_height N).continuous.continuousAt.eventually_const_lt hw]
    with w (hw : 2 / 3 < ((cylinderDiffeomorph N w).1 : ℝ))
  rw [hH, CGP.isotopyTime_of_ge hw.le, mul_zero]

include hΨ hH in
/-- **The product `p₁`-structure along the track** of an isotopy that preserves the `p₁`-structure
of the surface. -/
theorem IsProductP1.homotopic_comap {α : P1Lift N.orientation 1}
    {β : P1Lift (cylinder N).orientation 0} (hβ : IsProductP1 α β) (h0 : ∀ x, H 0 x = x)
    (hα : ∀ t, α.IsPullback (H t) α) :
    β.Homotopic (β.comap (hΨo 1) ((Ψ 1).contMDiff.of_le (by simp)) β.add_finrank) := by
  let A : TangentBundle 𝓘(ℝ, ℝ) ℝ → TangentBundle (𝓡 2) N.carrier → Fin 3 → ℂ := fun a v =>
    α.toFun v.proj (fun _ => a.2, v.2)
  let B : (Fin 0 → ℝ) → TangentBundle (𝓡∂ 3) (cylinder N).carrier → Fin 3 → ℂ := fun a v =>
    β.toFun v.proj (a, v.2)
  have hB : ∀ a v, B a v = A (tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (P1Cylinder.height N) v)
      (tangentMap (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj N) v) := fun a v => hβ v.proj (a, v.2)
  have hK : ∀ s r (x : (cylinder N).carrier), (∀ᶠ w in 𝓝 x, cylinderDiffeomorph N (Ψ s w) =
      ((cylinderDiffeomorph N w).1, H r (cylinderDiffeomorph N w).2)) → ∀ a v,
      B a (tangentMap (𝓡∂ 3) (𝓡∂ 3) (Ψ s) ⟨x, v⟩) = B a ⟨x, v⟩ := fun s r x h a v => by
    obtain ⟨h₁, h₂⟩ := tangentMap_of_slices (v := ⟨x, v⟩) ((Ψ s).mdifferentiable (by simp) _)
      ((H r).mdifferentiable (by simp)) h
    rw [hB, hB, h₁, h₂]
    exact (hα r _ (_, _)).symm
  have h1 : ∀ v, tangentMap (𝓡∂ 3) (𝓡∂ 3) (Ψ 0) v = v := fun v => by
    rw [show ⇑(Ψ 0) = id from funext fun w => (cylinderDiffeomorph N).injective ((hH 0 w).trans
      (Prod.ext rfl (by rw [zero_mul]; exact h0 _))), tangentMap_id]
    rfl
  refine ⟨fun s => β.comap (hΨo s) ((Ψ s).contMDiff.of_le (by simp)) β.add_finrank, ?_, rfl, ?_,
    fun s x hx => LinearMap.ext fun u => ?_⟩
  · exact P1Lift.ext_toFun (funext fun x => LinearMap.ext fun u =>
      congrArg (B u.1) (h1 ⟨x, u.2⟩))
  · exact β.continuous_toFun.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_tangentMap_family (θ := fun s => Ψ s) hΨ).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
  · rw [(cylinder N).boundary_eq] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have h : P1Cylinder.height N ((cylinder N).inCollar p) = 0 :=
        (cylinderInCollar_fst_eq_zero_iff p).2 hp
      exact hK s s _ (eventually_track_of_lt hH s (h.trans_lt (by norm_num))) u.1 u.2
    · have h : P1Cylinder.height N ((cylinder N).outCollar p) = 1 :=
        (cylinderOutCollar_fst_eq_one_iff p).2 hp
      exact hK s 0 _ (eventually_track_of_gt hH s (lt_of_lt_of_eq (by norm_num) h.symm)) u.1 u.2

/-- A track that acts on the slices near the foot of an adapted frame by one stage of the isotopy
carries it to an adapted frame. -/
theorem IsAdapted.push_track {s r : ℝ} {a : OrientedFrameBundle (cylinder N).orientation}
    {p : OrientedFrameBundle N.orientation} (ha : IsAdapted a p)
    (hr : N.orientation.Preserves N.orientation (H r))
    (h : ∀ᶠ w in 𝓝 a.1.1, cylinderDiffeomorph N (Ψ s w) =
      ((cylinderDiffeomorph N w).1, H r (cylinderDiffeomorph N w).2)) :
    IsAdapted (OrientedFrameBundle.push (hΨo s) ((Ψ s).contMDiff.of_le (by simp)) a)
      (OrientedFrameBundle.push hr ((H r).contMDiff.of_le (by simp)) p) := by
  have key := fun k => tangentMap_of_slices (v := a.1.2 k) ((Ψ s).mdifferentiable (by simp) _)
    ((H r).mdifferentiable (by simp)) (by
      have e := congrArg Bundle.TotalSpace.proj (OrientedFrameBundle.totalSpaceMk_vec a k)
      exact e ▸ h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ha
  refine ⟨(congrArg Prod.snd h.self_of_nhds).trans (congrArg (H r) h₁),
    (congrArg (fun v => v.2) (key _).1).trans h₂, ?_, fun i =>
      ⟨(congrArg (fun v => v.2) (key _).1).trans (h₄ i).1, (key _).2.trans
        (congrArg (tangentMap (𝓡 2) (𝓡 2) (H r)) (h₄ i).2)⟩⟩
  exact (congrArg (fun v : TangentBundle (𝓡 2) N.carrier => (v.2 : EuclideanSpace ℝ (Fin 2)))
    (key _).2).trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) (H r) _) h₃).trans (map_zero _))

/-- The frames along a smooth family of diffeomorphisms. -/
theorem continuous_push_family {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [IsManifold I 1 X] {o : Orientation I X} {θ : ℝ → X → X}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => θ q.1 q.2)
    (ho : ∀ t, o.Preserves o (θ t)) (hc : ∀ t, ContMDiff I I 1 (θ t)) :
    Continuous fun z : ℝ × OrientedFrameBundle o =>
      OrientedFrameBundle.push (ho z.1) (hc z.1) z.2 :=
  Continuous.subtype_mk ((hθ.continuous.comp (f := fun z : ℝ × OrientedFrameBundle o =>
    (z.1, z.2.1.1)) (by fun_prop)).prodMk (continuous_pi fun i =>
      (continuous_tangentMap_family hθ).comp (f := fun z : ℝ × OrientedFrameBundle o =>
        (z.1, z.2.1.2 i)) (by fun_prop))) _

include hΨ hH hΨo in
/-- **The product spin structure along the track** of an isotopy along which the frames of the
surface move without a sign. -/
theorem IsProductSpin.isPullback_track {σ : RigidSpinStructure N.orientation}
    {q : RigidSpinStructure (cylinder N).orientation} (hq : IsProductSpin σ q)
    (h0 : ∀ x, H 0 x = x)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × N.carrier => H p.1 p.2)
    (hHo : ∀ t, N.orientation.Preserves N.orientation (H t))
    (hσ : ∀ p {a b : OrientedFrameBundle N.orientation} (γ : Path a b), (∀ t : unitInterval, γ t =
      OrientedFrameBundle.push (hHo t) ((H t).contMDiff.of_le (by simp)) p) → σ.toFun γ = 1) :
    q.IsPullback (Ψ 1) q (cylinder N).endFrames := by
  have h1 : ⇑(Ψ 0) = id := funext fun w => (cylinderDiffeomorph N).injective ((hH 0 w).trans
    (Prod.ext rfl (by rw [zero_mul]; exact h0 _)))
  have hc := fun s => (Ψ s).contMDiff.of_le (m := 1) (by simp)
  have hc' := fun s => (H s).contMDiff.of_le (m := 1) (by simp)
  let Φ : (ContinuousMap.id (OrientedFrameBundle (cylinder N).orientation)).Homotopy
      (OrientedFrameBundle.push (hΨo 1) (hc 1)) :=
    ⟨⟨fun z => OrientedFrameBundle.push (hΨo z.1) (hc z.1) z.2,
      (continuous_push_family (θ := fun s => Ψ s) hΨ hΨo hc).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, fun a =>
      Subtype.ext (Prod.ext (congrFun h1 _) (funext fun i => by
        show tangentMap (𝓡∂ 3) (𝓡∂ 3) (Ψ 0) _ = _
        rw [h1, tangentMap_id]
        rfl)), fun _ => rfl⟩
  refine (RigidSpinStructure.isPullback_iff (hΨo 1) (hc 1)).2
    ⟨fun a => q.transport.toFun (Φ.evalAt a), ?_, ?_⟩
  · have hh : ∀ t p, P1Cylinder.height N (cylinderFrame N (t, p)).1.1 = t := fun t p =>
      congrArg (fun z => (z.1 : ℝ)) (proj_cylinderFrame (t, p))
    rintro a (⟨p, ha⟩ | ⟨p, ha⟩)
    · obtain rfl := ha.eq (isEndFrame_cylinderFrame_zero p)
      let γ : Path (OrientedFrameBundle.push (hHo 0) (hc' 0) p)
          (OrientedFrameBundle.push (hHo 1) (hc' 1) p) :=
        ⟨⟨fun t => OrientedFrameBundle.push (hHo t) (hc' t) p,
          (continuous_push_family (θ := fun s => H s) hHs hHo hc').comp
            (continuous_subtype_val.prodMk continuous_const)⟩, rfl, rfl⟩
      exact (hq _ _ (Φ.evalAt _) _ _ γ fun t => (isAdapted_cylinderFrame _ p).push_track hΨo (hHo t)
        (eventually_track_of_lt hH t ((hh _ p).trans_lt (by norm_num)))).trans (hσ p _ fun _ => rfl)
    · obtain rfl := ha.eq (isEndFrame_cylinderFrame_one p)
      exact (hq _ _ (Φ.evalAt _) _ _ (Path.refl (OrientedFrameBundle.push (hHo 0) (hc' 0) p))
        fun t => (isAdapted_cylinderFrame _ p).push_track hΨo (hHo 0) (eventually_track_of_gt hH t
          (lt_of_lt_of_eq (by norm_num) (hh _ p).symm))).trans (σ.transport.map_refl _)
  · rw [PathTransport.comap_eq_gauge_of_homotopy q.transport Φ, PathTransport.gauge_gauge]
    simp only [Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm

end Track

namespace SpinP1Bordism

/-- **Mapping cylinders of isotopic diffeomorphisms represent the same morphism**, if every stage of
the isotopy carries the `p₁`-structure, and the frames move without a sign. -/
theorem IsMappingCylinder.equiv_of_isotopy {S T : SpinP1Surface}
    {F : ℝ → ClosedOrientedManifold.OrientedDiffeo S.manifold T.manifold}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.manifold.carrier => (F p.1).1 p.2)
    (hα : ∀ t, S.p1Structure.IsPullback (F t).1 T.p1Structure)
    (hσ : ∀ p {a b : OrientedFrameBundle T.manifold.orientation} (γ : Path a b),
      (∀ t : unitInterval, γ t = OrientedFrameBundle.push (F t).2
        ((F t).1.contMDiff.of_le (by simp)) p) → T.spin.toFun γ = 1)
    {W W' : SpinP1Bordism S T} (h : W.IsMappingCylinder (F 0).1 (F 0).2)
    (h' : W'.IsMappingCylinder (F 1).1 (F 1).2) : W.Equiv W' := by
  have hP : ∀ t, S.toP1Surface.Preserves T.toP1Surface (F t).1 := fun t =>
    ⟨(F t).2, fun y u => (hα t y u).symm⟩
  let H : ℝ → T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier := fun t =>
    (F 0).1.symm.trans (F t).1
  have h0 : ∀ x, H 0 x = x := (F 0).1.apply_symm_apply
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.manifold.carrier => H p.1 p.2 :=
    hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd))
  have hHP := fun t => (hP 0).symm.trans (hP t)
  obtain ⟨Ψ, hΨ, hΨH, hΨo⟩ := exists_cylinderFamily H hH h0
  have hp' : ∀ t : EuclideanHalfSpace 1, t.1 0 < 1 / 3 → collarProfile (halfLineCoord t) < 1 / 3 :=
    fun t ht => (div_le_self (halfLineCoord_nonneg t)
      (by linarith [halfLineCoord_nonneg t])).trans_lt ht
  refine (h.equiv (isMappingCylinder_relabelIn_cylinder (F 0).2 h.isPullback)).trans (.trans ?_
    ((isMappingCylinder_relabelIn_cylinder (F 1).2 h'.isPullback).equiv h'))
  refine ⟨Ψ 1, hΨo 1, ⟨1 / 3, by norm_num, fun p hp => ?_⟩, ⟨1 / 3, by norm_num, fun p hp => ?_⟩,
    ((exists_isProductSpin T.spin).choose_spec.isPullback_track hΨ hΨH hΨo h0 hH
      (fun t => (hHP t).orientation) fun p a b γ hγ => ?_).mono
        (endFrames_relabelIn_subset (F 0).2),
    _, IsProductP1.homotopic_comap hΨ hΨH hΨo (fun _ _ => rfl) h0 fun t y u =>
      ((hHP t).p1Structure y u).symm, fun _ _ => rfl⟩
  · have hw : P1Cylinder.height T.manifold ((BordismB.cylinder T.manifold).inCollar
        (p.1, (F 0).1 p.2)) < 1 / 3 :=
      (cylinderInCollar_fst (p.1, (F 0).1 p.2)).trans_lt (hp' p.1 hp)
    exact (cylinderDiffeomorph T.manifold).injective
      ((eventually_track_of_lt hΨH 1 hw).self_of_nhds.trans
        (Prod.ext rfl (congrArg (F 1).1 ((F 0).1.symm_apply_apply p.2))))
  · have hw : 2 / 3 < P1Cylinder.height T.manifold ((BordismB.cylinder T.manifold).outCollar p) :=
      lt_of_lt_of_eq (by linarith [hp' p.1 hp]) (cylinderOutCollar_fst p).symm
    exact (cylinderDiffeomorph T.manifold).injective
      ((eventually_track_of_gt hΨH 1 hw).self_of_nhds.trans (Prod.ext rfl (h0 _)))
  · exact hσ (OrientedFrameBundle.push (hP 0).symm.orientation
      ((F 0).1.symm.contMDiff.of_le (by simp)) p) γ fun t => (hγ t).trans
        (OrientedFrameBundle.push_push (hP 0).symm.orientation (F t).2 (hHP t).orientation
          ((F 0).1.symm.contMDiff.of_le (by simp)) ((F t).1.contMDiff.of_le (by simp)) p).symm

end SpinP1Bordism

end BordismB
