/-
The field of the exterior with the charge of a transverse field.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorAngle
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorBase
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFill
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorKnot
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorSign
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorTwist
import Canon.Lemmas.EulerStructure.Locus.Straighten
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeScale

/-!
# The field of the exterior with a given charge

Let a field of the exterior of tubes in space run along their meridians near them, and let a
transverse field, radial there, vanish on a link with positive index.  The field, turned to the
inward normal near the tubes, represents the Euler structure whose charge is the linking of the
link with the cores: the zeros are moved to a knot with the same linking numbers by the angle
function, the field is straightened along the knot, and the transverse field becomes radial there.

## Main results

* `CGP.ExteriorCharge.exists_field`
-/

open Set Filter Topology Metric Manifold3.IsChargeStructure SmoothEulerStructure.Locus
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Scaling the discs by a real number multiplies the frame by its square. -/
theorem coreFrameDet_scale (T : Tube L) (c : ℝ) (hc : c ≠ 0) (i : Fin n) :
    (T.scale c hc).coreFrameDet i = c ^ 2 * T.coreFrameDet i := by
  have h : ∀ v, fderiv ℝ (T.scale c hc i) (0, 0) v = fderiv ℝ (T i) (0, 0) (discScale c hc v) :=
    fun v => by
    have e : T.scale c hc i = T i ∘ discScale c hc :=
      funext fun q => (congrArg (T i) (discScale_apply c hc q)).symm
    rw [e, fderiv_comp _ ((T.contDiff_apply i).differentiable (by simp) _)
      (discScale c hc).differentiableAt, (discScale c hc).fderiv,
      show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, map_zero]
    rfl
  have h1 : ((0 : ℝ), (c : ℂ) * 1) = c • ((0 : ℝ), (1 : ℂ)) := by simp [Complex.real_smul]
  have h2 : ((0 : ℝ), (c : ℂ) * Complex.I) = c • ((0 : ℝ), Complex.I) := by simp [Complex.real_smul]
  have h0 : ((1 : ℝ), (c : ℂ) * 0) = ((1 : ℝ), (0 : ℂ)) := by simp
  simp only [coreFrameDet, h, discScale_apply, h0, h1, h2, map_smul]
  simp only [GaussLinking.det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end Knot.Tube

namespace CGP.ExteriorCharge

open Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1


/-- The vectors of a scaled tube. -/
theorem tubeVec_scale {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (c : ℝ) (hc : c ≠ 0) (i : Fin n)
    (p d : ℝ × ℂ) :
    tubeVec (T.scale c hc) i p d = tubeVec T i (p.1, (c : ℂ) * p.2) (d.1, (c : ℂ) * d.2) :=
  congrArg (coeff _) (T.mfderiv_scale c hc i p d)

/-- A point of a tube read on the sphere. -/
private theorem mem_closedTube_toSphere {n : ℕ} {L : Link (𝓡 3) E3 n} (T : Tube L) {x : S3}
    (h : x ∈ T.toSphere.closedTube) : ∃ y ∈ T.closedTube, stereoInv y = x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  exact ⟨T i p, mem_iUnion.2 ⟨i, p, hp, rfl⟩, rfl⟩

/-- A map on the exterior of finitely many disjoint open sets and maps on closed sets around them
which agree on the frontiers paste to one map. -/
private theorem exists_paste {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    {A : Set X} (hA : IsClosed A) {O K : ι → Set X} (hO : ∀ i, IsOpen (O i))
    (hK : ∀ i, IsClosed (K i)) (hOK : ∀ i, O i ⊆ K i)
    (hd : ∀ i j, i ≠ j → ∀ x ∈ K i, x ∉ K j) {F : X → Y}
    (hF : ContinuousOn F (A \ ⋃ i, O i)) {G : ι → X → Y} (hG : ∀ i, ContinuousOn (G i) (K i))
    (he : ∀ i, ∀ x ∈ K i, x ∉ O i → G i x = F x) :
    ∃ g : X → Y, ContinuousOn g A ∧ (∀ i, ∀ x ∈ K i, g x = G i x) ∧
      ∀ x, x ∉ ⋃ i, O i → g x = F x := by
  classical
  let g : X → Y := fun x => if h : ∃ i, x ∈ O i then G h.choose x else F x
  have hgK : ∀ i, ∀ x ∈ K i, g x = G i x := fun i x hx => by
    by_cases h : ∃ j, x ∈ O j
    · simp only [g, dif_pos h]
      have e : h.choose = i := by
        by_contra hne
        exact hd i _ (Ne.symm hne) x hx (hOK _ h.choose_spec)
      rw [e]
    · simp only [g, dif_neg h]
      exact (he i x hx fun hxO => h ⟨i, hxO⟩).symm
  have hgF : ∀ x, x ∉ ⋃ i, O i → g x = F x := fun x hx =>
    dif_neg fun h => hx (mem_iUnion.2 h)
  refine ⟨g, ?_, hgK, hgF⟩
  let C : Option ι → Set X
    | none => A \ ⋃ i, O i
    | some i => K i
  have hC : ContinuousOn g (⋃ o, C o) := by
    refine (locallyFinite_of_finite C).continuousOn_iUnion (fun o => ?_) fun o => ?_
    · cases o with
      | none => exact hA.sdiff (isOpen_iUnion hO)
      | some i => exact hK i
    · cases o with
      | none => exact hF.congr fun x hx => hgF x hx.2
      | some i => exact (hG i).congr (hgK i)
  refine hC.mono fun x hx => ?_
  by_cases h : x ∈ ⋃ i, O i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨some i, hOK i hi⟩
  · exact mem_iUnion.2 ⟨none, hx, h⟩

/-- Linking numbers in space are linking numbers on the sphere. -/
private theorem hasLinkingVector_toSphere {n : ℕ} {L : Link (𝓡 3) E3 n} (l : Link (𝓡 3) E3 1)
    (h : ∀ j s t, l 0 s ≠ L j t) {k : Fin n → ℤ}
    (hk : ∀ j, curveLinkingNumber (l 0) (L j) = k j) :
    HasLinkingVector L.toSphere l.toSphere k := by
  intro j
  have hd : ∀ (i : Fin 1) (i' : Fin 1) s t, l i s ≠ L.component j i' t := fun i i' s t e =>
    h j s t (Fin.fin_one_eq_zero i ▸ e)
  refine ⟨(l.append (L.component j) hd).toSphere, fun t => ?_, fun t => ?_, ?_⟩
  · exact congrArg stereoInv (Link.append_castAdd l (L.component j) hd 0 t)
  · exact congrArg stereoInv (Link.append_natAdd l (L.component j) hd 0 t)
  · rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber, if_neg (by decide)]
    refine Eq.trans ?_ (hk j)
    congr 1

/-- **The exterior field.** -/
theorem exists_field {n m : ℕ} {L₃ : Knot.Link (𝓡 3) E3 n} (T₃ : Knot.Tube L₃)
    (C : Knot.Link (𝓡 3) E3 m) (hC : ∀ c t i (p : ℝ × ℂ), ‖p.2‖ < 2 → C c t ≠ T₃ i p)
    {v w : S3 → E3} (hv : ContinuousOn v T₃.toSphere.exterior)
    (hw : ContinuousOn w T₃.toSphere.exterior) (hv0 : ∀ x ∈ T₃.toSphere.exterior, v x ≠ 0)
    {a : ℝ} (ha : a ≠ 0)
    (hvT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      v (T₃.toSphere i p) = tubeVec T₃.toSphere i p (0, (a : ℂ) * Complex.I * p.2))
    (hwT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 → ∃ c : ℝ, 0 < c ∧
      w (T₃.toSphere i p) = tubeVec T₃.toSphere i p (0, (c : ℂ) * p.2))
    (_hC0 : ∀ c t, w (stereoInv (C c t)) = 0)
    (hind : ∀ x ∈ T₃.toSphere.exterior, (∀ c t, stereoInv (C c t) ≠ x) →
      LinearIndependent ℝ ![v x, w x])
    (hidx : ∀ c, ∃ (v₃ : E3) (W₃ : E3 → E3),
      mfderiv (𝓡 3) (𝓡 3) stereoInv (C c 0) v₃ =
        Manifold.quatFrame (stereoInv (C c 0)) (v (stereoInv (C c 0))) ∧
      (∀ᶠ y in 𝓝 (C c 0), mfderiv (𝓡 3) (𝓡 3) stereoInv y (W₃ y) =
        Manifold.quatFrame (stereoInv y) (w (stereoInv y))) ∧
      W₃ (C c 0) = 0 ∧ DifferentiableAt ℝ W₃ (C c 0) ∧
      ∀ x y, 0 < Canon.tripleProduct (deriv (C c) 0) x y →
        0 < Canon.tripleProduct v₃ (fderiv ℝ W₃ (C c 0) x) (fderiv ℝ W₃ (C c 0) y)) :
    ∃ u : S3 → E3,
      IsChargeField T₃.toSphere (fun j => ∑ c, Knot.curveLinkingNumber (C c) (L₃ j))
        (fun x => Manifold.quatFrame x (u x)) ∧
      (∀ x ∈ T₃.toSphere.exterior, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → T₃.toSphere i p ≠ x) →
        u x = v x) ∧
      ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 → u (T₃.toSphere i p) =
        Knot.Tube.turnCut ‖p.2‖ • v (T₃.toSphere i p) + (1 - Knot.Tube.turnCut ‖p.2‖) •
          tubeVec T₃.toSphere i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2) := by
  set T := T₃.toSphere
  set A : Set S3 := T.exterior
  have hTv : ∀ i p, T i p = stereoInv (T₃ i p) := fun _ _ => rfl
  -- the turned field
  obtain ⟨U, W, hUc, hWc, hU0, hUf, hWf, hUW, hUWind⟩ := exists_base T ha hv hw hv0
    (Z := C.toSphere.carrier) hvT hwT fun x hx hxZ => hind x hx fun c t e =>
      hxZ (mem_iUnion.2 ⟨c, t, e⟩)
  -- the knot and the tubes
  set KT : Set E3 := ⋃ i, T₃ i '' (univ ×ˢ closedBall (0 : ℂ) (63 / 32)) with hKTdef
  have hKTc : IsClosed KT := T₃.isClosed_iUnion_image_closedBall _
  have hKT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → T₃ i p ∈ KT := fun i p hp =>
    mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
  obtain ⟨l, hlC, hlT, hlk⟩ := exists_knot_linking (C := C) T₃ (R := 63 / 32) (R' := 127 / 64)
    (by norm_num) (by norm_num) (fun i p c t hp e => hC c t i p (by linarith) e.symm)
    (fun j => ∑ c, curveLinkingNumber (C c) (L₃ j))
  have hlKT : ∀ t, l 0 t ∉ KT := fun t h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hlT i p t (mem_closedBall_zero_iff.1 hp) e
  have hCKT : ∀ c t, C c t ∉ KT := fun c t h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hC c t i p (by linarith [mem_closedBall_zero_iff.1 hp]) e.symm
  obtain ⟨D₀, hD₀⟩ := Tube.exists_closedTube_subset C
    ((hKTc.union l.isCompact_carrier.isClosed).isOpen_compl) (fun x hx => by
      obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hx
      rintro (h | h)
      · exact hCKT c t h
      · obtain ⟨i, s, e⟩ := mem_iUnion.1 h
        refine hlC s ?_
        rw [Fin.fin_one_eq_zero i] at e
        exact mem_iUnion.2 ⟨c, t, e.symm⟩)
  choose D hDsub hD using fun c => Tube.exists_positive_closedTube_subset (C.component c)
    (U := D₀ c '' (univ ×ˢ ball (0 : ℂ) 1))
    (D₀.isOpenMap c _ (isOpen_univ.prod isOpen_ball)) (fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, D₀.core c t⟩)
  have hDball : ∀ c x, x ∈ (D c).closedTube → ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ D₀ c p = x :=
    fun c x hx => by
      obtain ⟨p, ⟨-, hp⟩, e⟩ := hDsub c hx
      exact ⟨p, mem_ball_zero_iff.1 hp, e⟩
  have hDout : ∀ c x, x ∈ (D c).closedTube → x ∉ KT ∧ x ∉ l.carrier := fun c x hx => by
    obtain ⟨p, hp, e⟩ := hDball c x hx
    have := hD₀ (mem_iUnion.2 ⟨c, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.le⟩, e⟩)
    exact ⟨fun h => this (.inl h), fun h => this (.inr h)⟩
  have hDd : ∀ c c', c ≠ c' → Disjoint (D c).closedTube (D c').closedTube := fun c c' hcc =>
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, -, e⟩ := hDball c x hx
      obtain ⟨q, -, e'⟩ := hDball c' x hx'
      exact hcc (D₀.injective (e.trans e'.symm)).1
  have hKD : IsClosed (KT ∪ ⋃ c, (D c).closedTube) :=
    hKTc.union (isClosed_iUnion_of_finite fun c => (D c).isClosed_closedTube)
  obtain ⟨V, hVsub, hV⟩ := Tube.exists_positive_closedTube_subset l hKD.isOpen_compl
    fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rintro (h | h)
      · exact hlKT t (Fin.fin_one_eq_zero i ▸ h)
      · obtain ⟨c, h⟩ := mem_iUnion.1 h
        exact (hDout c _ h).2 (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hext : ∀ y : E3, y ∉ KT → stereoInv y ∈ A := fun y hy h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hy (stereoInv_injective e ▸ hKT i p (by linarith [mem_ball_zero_iff.1 hp]))
  have hVA : V.toSphere.closedTube ⊆ A := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere V hx
    exact hext y fun h => hVsub hy (.inl h)
  have hDA : ∀ c, (D c).toSphere.closedTube ⊆ A := fun c x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere (D c) hx
    exact hext y (hDout c y hy).1
  have hVZ : ∀ x ∈ V.toSphere.closedTube, x ∉ C.toSphere.carrier := fun x hx hxZ => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere V hx
    obtain ⟨c, t, e⟩ := mem_iUnion.1 hxZ
    refine hVsub hy (.inr (mem_iUnion.2 ⟨c, ?_⟩))
    rw [← stereoInv_injective e]
    exact mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (D c).core 0 t⟩
  -- straightening along the knot
  obtain ⟨H, W', hHc, hH0, hH1, hHV, hHout, hW'c, hW'out, hW'ind⟩ :=
    V.toSphere.exists_straighten hVA hUc hWc hU0
      (fun x hx => hUWind x (hVA hx) (hVZ x hx))
      (E := fun p => tubeVec V.toSphere 0 p (1, 0))
      (continuous_tubeVec V.toSphere 0 continuous_id continuous_const)
      (fun t z => tubeVec_periodic V.toSphere 0 t z _)
      fun p _ => tubeVec_ne_zero V.toSphere 0 p (by simp)
  set U₁ : S3 → E3 := fun x => H (1, x)
  have hU₁c : ContinuousOn U₁ A :=
    hHc.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩
  have hU₁0 : ∀ x ∈ A, U₁ x ≠ 0 := fun x hx => hH0 1 ⟨zero_le_one, le_rfl⟩ x hx
  have hind₁ : ∀ x ∈ A, x ∉ C.toSphere.carrier → LinearIndependent ℝ ![U₁ x, W' x] := by
    intro x hx hxZ
    by_cases h : x ∈ V.toSphere.openTube
    · exact hW'ind x (V.toSphere.closedTube_eq ▸ Or.inl h)
    · simp only [U₁, hHout 1 x hx h, hW'out x hx h]
      exact hUWind x hx hxZ
  set V' := V.scale (1 / 2) (by norm_num)
  have hV'sub : V'.closedTube ⊆ V.closedTube := fun x hx =>
    V.closedTube_eq ▸ Or.inl (V.closedTube_scale_subset_openTube _ (by norm_num) hx)
  have hV'det : 0 < V'.coreFrameDet 0 := by
    rw [Tube.coreFrameDet_scale]
    positivity
  have hV'VS : V'.toSphere.closedTube ⊆ V.toSphere.closedTube := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere V' hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hV'sub hy)
    exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
  have hV'U : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 →
      U₁ (V'.toSphere 0 p) = tubeVec V'.toSphere 0 p (1, 0) := fun p hp => by
    have hn : ‖((1 / 2 : ℝ) : ℂ) * p.2‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine (hHV p.1 _ hn).trans ?_
    rw [show V'.toSphere = V.toSphere.scale (1 / 2) (by norm_num) from rfl, tubeVec_scale]
    simp
  -- the angle function
  obtain ⟨f, hfc, hf0, hfT, hfD, hfV⟩ := exists_angle T₃ C l hlk
    (fun c t i p hp => hC c t i p (by linarith)) (fun t i p hp e => hlT i p t hp e.symm) D hD V'
    hV'det
    (fun c => disjoint_left.2 fun x hx => (hDout c x hx).2)
    (fun c c' hcc => disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hx'
      refine disjoint_left.1 (hDd c c' hcc) hx (e ▸ ?_)
      exact mem_iUnion.2
        ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (D c').core i t⟩)
    (fun c i p hp h => (hDout c _ h).1 (hKT i p hp))
    (fun c => disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
      exact hVsub (hV'sub hx) (.inr (mem_iUnion.2 ⟨c, mem_iUnion.2
        ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (D c).core i t⟩⟩)))
    (fun i p hp h => hVsub (hV'sub h) (.inl (hKT i p hp)))
  have hDV : ∀ c, ∀ x ∈ (D c).toSphere.closedTube, x ∉ V.toSphere.closedTube := fun c x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere (D c) hx
    obtain ⟨y', hy', e⟩ := mem_closedTube_toSphere V hx'
    exact hVsub hy' (.inr (mem_iUnion.2 ⟨c, stereoInv_injective e ▸ hy⟩))
  have hDDS : ∀ c c', c ≠ c' → ∀ x ∈ (D c).toSphere.closedTube,
      x ∉ (D c').toSphere.closedTube := fun c c' hcc x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := mem_closedTube_toSphere (D c) hx
    obtain ⟨y', hy', e⟩ := mem_closedTube_toSphere (D c') hx'
    exact disjoint_left.1 (hDd c c' hcc) hy (stereoInv_injective e ▸ hy')
  have hcore : ∀ c t, stereoInv (C c t) ∈ (D c).toSphere.openTube := fun c t =>
    mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩,
      congrArg stereoInv ((D c).core 0 t)⟩
  have hlcore : ∀ t, stereoInv (l 0 t) ∈ V'.toSphere.openTube := fun t =>
    mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩,
      congrArg stereoInv (V'.core 0 t)⟩
  set A₀ : Set S3 := {x | (∀ c t, stereoInv (C c t) ≠ x) ∧ ∀ t, stereoInv (l 0 t) ≠ x}
  -- the fillings
  have hDc : ∀ c, ∃ X : S3 → E3, ContinuousOn X (D c).toSphere.closedTube ∧
      (∀ x ∈ (D c).toSphere.closedTube, x ∉ (D c).toSphere.openTube →
        X x = turn (U₁ x) (f x) (W' x)) ∧
      ∀ x ∈ (D c).toSphere.closedTube, LinearIndependent ℝ ![U₁ x, X x] := by
    intro c
    obtain ⟨M, Φ, hΦ, hΦper, hfe⟩ := hfD c
    have hopen : ∀ x ∈ (D c).toSphere.closedTube, x ∉ V.toSphere.openTube := fun x hx h =>
      hDV c x hx (V.toSphere.closedTube_eq ▸ Or.inl h)
    refine exists_fill_locus (D c) (hD c) (hU₁c.mono (hDA c)) (fun x hx => hU₁0 x (hDA c hx))
      (hW'c.mono (hDA c)) (fun x hx hxK => hind₁ x (hDA c hx) fun hxZ => ?_) ?_
      (hfc.mono fun x hx => ⟨fun c' t e => ?_, fun t e => ?_⟩) hΦ hΦper hfe
    · obtain ⟨c', t, e⟩ := mem_iUnion.1 hxZ
      rcases eq_or_ne c c' with rfl | hne
      · exact hxK (mem_iUnion.2 ⟨0, t, e⟩)
      · exact hDDS c c' hne x hx (e ▸ (D c').toSphere.closedTube_eq ▸ Or.inl (hcore c' t))
    · obtain ⟨v₃, W₃, h1, h2, h3⟩ := hidx c
      have hcK : C c 0 ∉ KT := hCKT c 0
      have hev : ∀ᶠ y in 𝓝 (C c 0), U₁ (stereoInv y) = v (stereoInv y) ∧
          W' (stereoInv y) = w (stereoInv y) := by
        have hnV : C c 0 ∉ V.closedTube := fun h => hVsub h (.inr (mem_iUnion.2 ⟨c, mem_iUnion.2
          ⟨0, (0, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (D c).core 0 0⟩⟩))
        filter_upwards [hKTc.isOpen_compl.mem_nhds hcK,
          V.isClosed_closedTube.isOpen_compl.mem_nhds hnV] with y hy hyV
        have hyo : stereoInv y ∉ V.toSphere.openTube := fun h => by
          obtain ⟨y', hy', e⟩ := mem_closedTube_toSphere V (x := stereoInv y)
            (by rw [V.toSphere.closedTube_eq]; exact .inl h)
          have e' : y' = y := stereoInv_injective e
          exact hyV (e' ▸ hy')
        obtain ⟨hu, hw'⟩ := hUW _ (hext y hy) fun i p hp e =>
          hy (stereoInv_injective e ▸ hKT i p (by linarith))
        exact ⟨(hHout 1 _ (hext y hy) hyo).trans hu, (hW'out _ (hext y hy) hyo).trans hw'⟩
      refine ⟨v₃, W₃, ?_, ?_, h3⟩
      · show _ = Manifold.quatFrame _ (U₁ (stereoInv (C c 0)))
        rw [hev.self_of_nhds.1]
        exact h1
      · exact h2.mp (hev.mono fun y hy h => by rw [hy.2]; exact h)
    · rcases eq_or_ne c c' with rfl | hne
      · exact hx.2 (mem_iUnion.2 ⟨0, t, e⟩)
      · exact hDDS c c' hne x hx.1 (e ▸ (D c').toSphere.closedTube_eq ▸ Or.inl (hcore c' t))
    · exact hDV c x hx.1 (hV'VS (e ▸ V'.toSphere.closedTube_eq ▸ Or.inl (hlcore t)))
  choose X hXc hXout hXind using hDc
  obtain ⟨Ml, Φl, hΦl, hΦlper, hfle⟩ := hfV
  obtain ⟨Xl, N, hXlc, hXlout, hXlind, hXlin⟩ := exists_fill_knot (U := U₁) (W := W') V'
    (im_ratio_tubeVec_pos V' hV'det) hV'U
    (hW'c.mono (hV'VS.trans hVA))
    (fun x hx => hW'ind x (hV'VS hx)) (hU₁c.mono (hV'VS.trans hVA))
    (hfc.mono fun x hx => ⟨fun c t e => hDV c x
      (e ▸ (D c).toSphere.closedTube_eq ▸ Or.inl (hcore c t)) (hV'VS hx.1),
      fun t e => hx.2 (mem_iUnion.2 ⟨0, t, e⟩)⟩) hΦl hΦlper hfle
  -- the glued transverse field
  let O : Option (Fin m) → Set S3
    | none => V'.toSphere.openTube
    | some c => (D c).toSphere.openTube
  have hcl : ∀ c, (D c).toSphere.openTube ⊆ (D c).toSphere.closedTube := fun c x hx =>
    (D c).toSphere.closedTube_eq ▸ Or.inl hx
  have hcl' : V'.toSphere.openTube ⊆ V'.toSphere.closedTube := fun x hx =>
    V'.toSphere.closedTube_eq ▸ Or.inl hx
  have hOA₀ : ∀ x, x ∉ ⋃ o, O o → x ∈ A₀ := fun x hx =>
    ⟨fun c t e => hx (mem_iUnion.2 ⟨some c, e ▸ hcore c t⟩),
      fun t e => hx (mem_iUnion.2 ⟨none, e ▸ hlcore t⟩)⟩
  obtain ⟨Xf, hXfc, hXK, hXO⟩ := exists_paste T.isClosed_exterior (O := O)
    (K := fun o => o.elim V'.toSphere.closedTube fun c => (D c).toSphere.closedTube)
    (G := fun o => o.elim Xl X) (F := fun x => turn (U₁ x) (f x) (W' x))
    (Option.forall.2 ⟨V'.toSphere.isOpen_openTube, fun c => (D c).toSphere.isOpen_openTube⟩)
    (Option.forall.2 ⟨V'.toSphere.isClosed_closedTube, fun c => (D c).toSphere.isClosed_closedTube⟩)
    (Option.forall.2 ⟨hcl', hcl⟩)
    (by
      rintro (_ | c) (_ | c') hne x hx hx'
      · exact hne rfl
      · exact hDV c' x hx' (hV'VS hx)
      · exact hDV c x hx (hV'VS hx')
      · exact hDDS c c' (fun e => hne (congrArg some e)) x hx hx')
    (continuousOn_turn (hU₁c.mono fun x hx => hx.1) (hfc.mono fun x hx => hOA₀ x hx.2)
      (hW'c.mono fun x hx => hx.1) fun x hx => hU₁0 x hx.1)
    (Option.forall.2 ⟨hXlc, hXc⟩) (Option.forall.2 ⟨hXlout, hXout⟩)
  have hXV : ∀ x ∈ V'.toSphere.closedTube, Xf x = Xl x := hXK none
  have hXD : ∀ c, ∀ x ∈ (D c).toSphere.closedTube, Xf x = X c x := fun c => hXK (some c)
  have hXfind : ∀ x ∈ A, (∀ t, stereoInv (l 0 t) ≠ x) → LinearIndependent ℝ ![U₁ x, Xf x] := by
    intro x hx hxl
    by_cases h : x ∈ ⋃ o, O o
    · rcases mem_iUnion.1 h with ⟨_ | c, h⟩
      · rw [hXV x (hcl' h)]
        refine hXlind x (hcl' h) fun hm => ?_
        obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
        exact hxl t (Fin.fin_one_eq_zero i ▸ e)
      · rw [hXD c x (hcl c h)]
        exact hXind c x (hcl c h)
    · have hxZ : x ∉ C.toSphere.carrier := fun hm => by
        obtain ⟨c, t, e⟩ := mem_iUnion.1 hm
        exact (hOA₀ x h).1 c t e
      have hu := hU₁0 x hx
      rw [hXO x h, linearIndependent_iff_planePart hu, planePart_turn hu]
      exact turn_ne_zero hu (inner_planePart hu _)
        ((linearIndependent_iff_planePart hu).1 (hind₁ x hx hxZ)) (hf0 x)
  -- near the tubes
  have hnear : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → T i p ∉ V.toSphere.closedTube :=
      fun i p hp h => by
    obtain ⟨y, hy, e⟩ := mem_closedTube_toSphere V h
    exact hVsub hy (.inl (stereoInv_injective e ▸ hKT i p hp))
  have hWT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 7 / 4 → Xf (T i p) = tubeVec T i p (1, 0) := by
    intro i p h1 h2
    have hA : T i p ∈ A := T.apply_mem_exterior_iff.2 h1
    have hV0 : T i p ∉ V.toSphere.openTube := fun h =>
      hnear i p (by linarith) (V.toSphere.closedTube_eq ▸ Or.inl h)
    have hO : T i p ∉ ⋃ o, O o := by
      intro h
      obtain ⟨_ | c, hc⟩ := mem_iUnion.1 h
      · exact hnear i p (by linarith) (hV'VS (hcl' hc))
      · obtain ⟨y, hy, e⟩ := mem_closedTube_toSphere (D c) (hcl c hc)
        exact (hDout c y hy).1 (stereoInv_injective e ▸ hKT i p (by linarith))
    rw [hXO _ hO, hTv, hfT i p (by linarith), turn_one, ← hTv, hW'out _ hA hV0, hWf i p h1 h2]
  set V'' := V'.scale (1 / 4) (by norm_num)
  have hk : HasLinkingVector L₃.toSphere l.toSphere
      (fun j => ∑ c, curveLinkingNumber (C c) (L₃ j)) :=
    hasLinkingVector_toSphere l (fun j s t e =>
      hlT j (t, 0) s (by rw [norm_zero]; norm_num) ((T₃.core j t).trans e.symm)) hlk
  have hin : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → ‖((1 / 4 : ℝ) : ℂ) * p.2‖ ≤ 1 / 4 := fun p hp => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨U, isChargeField_of_twist T V''.toSphere hk (fun i p hp h => ?_) hXfc (M := N) H hHc hH0
    (fun x hx => ⟨hH1 x hx, rfl⟩) (fun s hs i p h1 h2 => ?_) hWT (fun p hp => ?_) (fun p hp => ?_)
    hXfind, fun x hx h => (hUW x hx fun i p hp => h i p (by linarith)).1, hUf⟩
  · obtain ⟨y, hy, e⟩ := mem_closedTube_toSphere V'' h
    refine hnear i p (by linarith) ?_
    rw [← e]
    have hy' : y ∈ V'.closedTube := V'.closedTube_eq.symm ▸
      Or.inl (V'.closedTube_scale_subset_openTube _ (by norm_num) hy)
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 (hV'sub hy')
    exact mem_iUnion.2 ⟨j, q, hq, rfl⟩
  · rw [hHout s _ (T.apply_mem_exterior_iff.2 h1) fun h =>
      hnear i p (by linarith) (V.toSphere.closedTube_eq ▸ Or.inl h), hUf i p h1 (by linarith),
      Knot.Tube.turnCut_of_le h2, zero_smul, zero_add, sub_zero, one_smul]
  · refine (hV'U (p.1, ((1 / 4 : ℝ) : ℂ) * p.2) (by linarith [hin p hp])).trans ?_
    rw [show V''.toSphere = V'.toSphere.scale (1 / 4) (by norm_num) from rfl, tubeVec_scale]
    simp
  · show Xf (V'.toSphere 0 (p.1, _)) = _
    rw [hXV _ (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_closedBall_zero_iff.2
      (by linarith [hin p hp])⟩, rfl⟩), hXlin _ (hin p hp),
      show V''.toSphere = V'.toSphere.scale (1 / 4) (by norm_num) from rfl, tubeVec_scale]
    simp only
    congr 2
    ring

end CGP.ExteriorCharge
