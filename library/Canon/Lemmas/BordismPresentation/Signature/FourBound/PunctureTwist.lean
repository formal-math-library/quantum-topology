/-
A diffeomorphism of a 3-manifold with support in a ball, seen at a puncture of a filling.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionIso
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Strip
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The twist at a puncture

A filling of `Y` without a point high in its end is a cobordism from the sphere to `Y`, so `Y`
has the filling made of the ball and this cobordism.  The strip above the puncture carries a
diffeomorphism of `Y` with support in a ball to a diffeomorphism of the sphere, so this filling
with its end renamed by the first is the ball with its end renamed by the second, extended by the
same cobordism.

## Main results

* `BordismPresentation.Signature.Filling.exists_iso_extend_ball`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB Strip

/-- The shrinking of four-space onto the unit ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univUnitBall :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (OpenPartialHomeomorph.univUnitBall :
        OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))) := fun _ =>
  ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
     open_source := OpenPartialHomeomorph.univUnitBall.open_source
     open_target := OpenPartialHomeomorph.univUnitBall.open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
     contMDiffOn_invFun :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }, trivial, fun _ _ => rfl⟩

/-- The shrinking of four-space onto the unit ball preserves orientation. -/
theorem preserves_univUnitBall :
    (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      (OpenPartialHomeomorph.univUnitBall :
        OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))) := by
  set o := Manifold.Orientation.euclidean 4
  set g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    ⇑(OpenPartialHomeomorph.univUnitBall :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g := isLocalDiffeomorph_univUnitBall
  have h0 : o.PreservesAt o g 0 := by
    have hg' : g = fun x => (√(1 + ‖x‖ ^ 2))⁻¹ • x :=
      funext fun x => OpenPartialHomeomorph.univUnitBall_apply x
    have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => (√(1 + ‖x‖ ^ 2))⁻¹)
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 :=
      ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
        fun x => by positivity).differentiable (n := ∞) (by simp) 0).hasFDerivAt
    have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 := by
      rw [hg']
      refine (hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4)))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    have hi := Manifold.Orientation.preservesAt_iff_carriesOrientation.1
      (o.preservesAt_id (0 : EuclideanSpace ℝ (Fin 4)))
    refine Manifold.Orientation.preservesAt_iff_carriesOrientation.2 ?_
    rw [mfderiv_eq_fderiv, hd.fderiv, show g 0 = id 0 from
      OpenPartialHomeomorph.univUnitBall_apply_zero]
    rwa [mfderiv_id] at hi
  have hS : IsClopen {z | o.PreservesAt o g z} :=
    ⟨isClosed_of_closure_subset fun z hz =>
        Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
          (hloc z) hz,
      isOpen_iff_mem_nhds.2 fun z hz => hz.eventually ((hloc z).contMDiffAt.of_le (by simp))⟩
  exact fun z => (isPreconnected_univ.subset_isClopen hS ⟨0, trivial, h0⟩) (mem_univ z)

/-- Four-space as the line times three-space, over the product of the two models. -/
def splitDiffeomorph : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓘(ℝ, ℝ).prod (𝓡 3)⟯
    (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toEquiv := split.symm.toEquiv
  contMDiff_toFun := (contDiff_fst.comp split.symm.contDiff).contMDiff.prodMk
    (contDiff_snd.comp split.symm.contDiff).contMDiff
  contMDiff_invFun := split.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

namespace Filling

variable {Y : ClosedOrientedManifold 3} (A : Filling Y)
  (e₀ : EuclideanSpace ℝ (Fin 3) → Y.carrier)

/-- The chart of the end over a ball in `Y`. -/
def endChart (z : EuclideanSpace ℝ (Fin 4)) : A.carrier :=
  A.endMap ((split.symm z).1, e₀ (split.symm z).2)

/-- The chart of the end on a split point. -/
@[simp]
theorem endChart_split (T : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    A.endChart e₀ (split (T, x)) = A.endMap (T, e₀ x) := by
  simp [endChart]

variable {e₀}

/-- The chart of the end is injective. -/
theorem injective_endChart (hei : Injective e₀) : Injective (A.endChart e₀) :=
  A.injective_endMap.comp ((injective_id.prodMap hei).comp split.symm.injective)

/-- The chart of the end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endChart (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (A.endChart e₀) := fun z =>
  (((splitDiffeomorph.isLocalDiffeomorph z).comp _ _
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (split.symm z).1).prodMap
      (he (split.symm z).2))).comp _ _ (A.isLocalDiffeomorph_endMap _) :)

/-- The image in a filling of a closed part of the upper end is closed. -/
theorem isClosed_image_endMap {C : Set (ℝ × Y.carrier)} (hC : IsClosed C) {a : ℝ}
    (hCa : C ⊆ {p | a ≤ p.1}) : IsClosed (A.endMap '' C) := by
  obtain ⟨D, hD, hDC⟩ := A.isOpenEmbedding_endMap.isInducing.isClosed_iff.1 hC
  refine (congrArg IsClosed (Set.ext fun x => ?_)).mpr ((A.isClosed_image_ge a).inter hD)
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem _ (hCa hp), hDC.symm.subset hp⟩
  · rintro ⟨⟨p, -, rfl⟩, hp⟩
    exact ⟨p, hDC.subset hp, rfl⟩

/-- **The twist at a puncture**: a diffeomorphism `f` of `Y` with support in a ball and the
diffeomorphism `D` of the sphere which is the same map in the gnomonic chart are intertwined by a
cobordism from the sphere to `Y`. -/
theorem exists_iso_extend_ball [Nonempty Y.carrier]
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀) (hei : Injective e₀)
    (hκ : (Manifold.Orientation.euclidean 4).Preserves A.orientation (A.endChart e₀))
    (h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : ∀ w, R < ‖w‖ → h w = w) (f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hf : Y.orientation.Preserves Y.orientation f) (hfe : ∀ w, f (e₀ w) = e₀ (h w))
    (hfo : ∀ y ∉ range e₀, f y = y)
    (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hD : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation D)
    (hDe : ∀ w, D (gnomonic w) = gnomonic (h w))
    (hDo : ∀ u : (ClosedOrientedManifold.sphere 3).carrier, u.1.ofLp 0 ≤ 0 → D u = u) :
    ∃ H : EndCobordism (ClosedOrientedManifold.sphere 3) Y,
      Nonempty (Iso ((ball.map D hD).extend H) ((ball.extend H).map f hf)) := by
  classical
  obtain ⟨G, hG, hG0, hGl, hGout, hGcone, hGtop⟩ := exists_punctureMap h hR
  set κ := A.endChart e₀ with hκdef
  have hκi : Injective κ := A.injective_endChart hei
  have hκl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ κ := A.isLocalDiffeomorph_endChart he
  have hκe : IsOpen (range κ) := hκl.isOpenMap.isOpen_range
  -- the support in the filling
  set R' := R * (Real.exp 3 + 1)
  let S : Set A.carrier := A.endMap '' (Ici 0 ×ˢ (e₀ '' closedBall 0 R'))
  have hS : IsClosed S := A.isClosed_image_endMap
    (isClosed_Ici.prod ((isCompact_closedBall _ _).image he.contMDiff.continuous).isClosed)
    fun p hp => hp.1
  have hSκ : ∀ z, κ z ∉ S → G z = z := fun z hz => hGout z (by
    by_contra! hc
    refine hz ⟨((split.symm z).1, e₀ (split.symm z).2),
      ⟨?_, ⟨_, by simpa using hc.2, rfl⟩⟩, rfl⟩
    rw [mem_Ici, split_symm_fst]
    exact hc.1.le)
  let G' : A.carrier → A.carrier := Function.extend κ (κ ∘ G) id
  have hG' : ∀ z, G' (κ z) = κ (G z) := fun z => hκi.extend_apply _ _ z
  have hG'fix : ∀ x ∉ S, G' x = x := fun x hx => by
    by_cases hxr : x ∈ range κ
    · obtain ⟨z, rfl⟩ := hxr
      rw [hG', hSκ z hx]
    · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hxr ⟨z, hz⟩
  have hG'out : ∀ x ∉ range κ, G' x = x := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hx ⟨z, hz⟩
  have hG'0 : G' (κ 0) = κ 0 := by rw [hG', hG0]
  have hG'bij : Bijective G' := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · by_cases ha : a ∈ range κ <;> by_cases hb : b ∈ range κ
      · obtain ⟨z, rfl⟩ := ha
        obtain ⟨z', rfl⟩ := hb
        rw [hG', hG'] at hab
        rw [hG.1 (hκi hab)]
      · obtain ⟨z, rfl⟩ := ha
        rw [hG', hG'out _ hb] at hab
        exact absurd ⟨_, hab⟩ hb
      · obtain ⟨z, rfl⟩ := hb
        rw [hG', hG'out _ ha] at hab
        exact absurd ⟨_, hab.symm⟩ ha
      · rwa [hG'out _ ha,
          hG'out _ hb] at hab
    · by_cases hx : x ∈ range κ
      · obtain ⟨z, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hG.2 z
        exact ⟨κ q, hG' q⟩
      · exact ⟨x, Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hx ⟨z, hz⟩⟩
  have hG'l : ∀ x ≠ κ 0, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G' x ∧
      A.orientation.PreservesAt A.orientation G' x := fun x hx => by
    by_cases hxr : x ∈ range κ
    · obtain ⟨z, rfl⟩ := hxr
      have hz : z ≠ 0 := fun hz => hx (hz ▸ rfl)
      have hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G' (κ z) :=
        Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκl z)
          ((hGl z hz).1.comp _ _ (hκl _)) (Filter.Eventually.of_forall fun q => hG' q)
      refine ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right (hκ z) ?_
        (hl.mdifferentiableAt (by simp)) ((hκl z).mdifferentiableAt (by simp))⟩
      exact ((hκ _).comp (hGl z hz).2 ((hκl _).mdifferentiableAt (by simp))
        ((hGl z hz).1.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => (hG' q).symm)
    · have hxS : x ∉ S := fun ⟨⟨T, y⟩, ⟨_, w, _, hw⟩, hp⟩ =>
        hxr ⟨split (T, w), (A.endChart_split e₀ T w).trans (by rw [hw]; exact hp)⟩
      have hev : ∀ᶠ x' in 𝓝 x, x' = G' x' :=
        Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds hxS) fun x' h' => (hG'fix x' h').symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 4) A.carrier ∞).isLocalDiffeomorph x) hev,
        (A.orientation.preservesAt_id x).congr_of_eventuallyEq hev⟩
  -- the cobordism
  let ν : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    OpenPartialHomeomorph.univUnitBall
  have hνl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ν := isLocalDiffeomorph_univUnitBall
  have hνi : Injective ν := fun a b hab =>
    OpenPartialHomeomorph.univUnitBall.injOn trivial trivial hab
  have hν0 : ν 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hν1 : ∀ z, ‖ν z‖ < 1 := fun z => by
    have hm := OpenPartialHomeomorph.univUnitBall.map_source (x := z) trivial
    rwa [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at hm
  let X : Opens A.carrier := ⟨{κ 0}ᶜ, isOpen_compl_singleton⟩
  let i : ℝ × (ClosedOrientedManifold.sphere 3).carrier → A.carrier :=
    κ ∘ ν ∘ ball.endMap
  have hball0 : ∀ p, @Ne (EuclideanSpace ℝ (Fin 4)) (ball.endMap p) 0 := fun p h0 => by
    have h1 := norm_radial_exp p
    rw [show Manifold.radial (n := 3) (Real.exp p.1 - 1, p.2) = 0 from h0, norm_zero] at h1
    exact (Real.exp_pos p.1).ne h1
  have hiX : ∀ p, i p ∈ X := fun p h' =>
    hball0 p (hνi ((hκi h').trans hν0.symm))
  let L : ℝ → ℝ := fun t => Real.exp 3 + Real.exp t
  have hLX : ∀ p : ℝ × Y.carrier, A.endMap (L p.1, p.2) ∈ X := fun p h' => by
    have h1 := congrArg Prod.fst (A.injective_endMap h')
    simp [L] at h1
    linarith [Real.exp_pos (3 : ℝ), Real.exp_pos p.1]
  have hil : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ i := fun p =>
    ((ball.isLocalDiffeomorph_endMap p).comp _ _ (hνl _)).comp _ _ (hκl _)
  have hLl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y.carrier => A.endMap (L p.1, p.2) := fun p => by
    refine IsLocalDiffeomorphAt.comp (𝓡 4) _
      (f := fun q : ℝ × Y.carrier => (L q.1, q.2)) ?_ (A.isLocalDiffeomorph_endMap _)
    refine IsLocalDiffeomorphAt.prodMap ?_
      ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph _)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y =>
        (contDiff_const.add Real.contDiff_exp).contMDiff y) ?_
    rw [mfderiv_eq_fderiv, ((Real.hasDerivAt_exp p.1).const_add _).hasFDerivAt.fderiv]
    have hb : Bijective fun u : ℝ => u * Real.exp p.1 :=
      ⟨fun _ _ h' => mul_right_cancel₀ (Real.exp_pos p.1).ne' h',
        fun u => ⟨u / _, div_mul_cancel₀ u (Real.exp_pos p.1).ne'⟩⟩
    exact hb
  have hcorX : ∀ {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] (g : M → A.carrier)
      (hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ g) (hgX : ∀ p, g p ∈ X),
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fun p => (⟨g p, hgX p⟩ : X) :=
    fun g hg hgX p => Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val X _) (hg p)
      (hg.contMDiff.continuous.subtype_mk hgX).continuousAt
  have hpX : ∀ {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
      [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 M] (oM : Manifold.Orientation _ M) (g : M → A.carrier)
      (hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ g) (hgX : ∀ p, g p ∈ X),
      oM.Preserves A.orientation g →
        oM.Preserves (A.orientation.restrictOpens X) fun p => (⟨g p, hgX p⟩ : X) :=
    fun oM g hg hgX hgo p => Manifold.Orientation.PreservesAt.of_comp_left
      (A.orientation.restrictOpens_preserves X _) (hgo p)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hcorX g hg hgX p).mdifferentiableAt (by simp))
  have himg : ∀ {M : Type} (g : M → A.carrier) (hgX : ∀ p, g p ∈ X) (C : Set M),
      (fun p => (⟨g p, hgX p⟩ : X)) '' C = Subtype.val ⁻¹' (g '' C) := fun g hgX C => by
    ext x
    exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, congrArg Subtype.val hx⟩,
      fun ⟨p, hp, hx⟩ => ⟨p, hp, Subtype.ext hx⟩⟩
  -- the radius of a level of the incoming end
  have hrad : ∀ C : Set ℝ,
      i '' {p | p.1 ∈ C} = κ '' ((ν '' {z | ∃ t ∈ C, ‖z‖ = Real.exp t})) := fun C => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨_, ⟨p.1, hp, norm_radial_exp p⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, ⟨t, ht, hzt⟩, rfl⟩, rfl⟩
      have hz : z ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hzt
        exact (Real.exp_pos t).ne hzt
      refine ⟨(t, Schoenflies.sphereRetraction 3 z), ht, congrArg κ (congrArg ν ?_)⟩
      show Manifold.radial (Real.exp t - 1, _) = z
      rw [← hzt]
      exact Manifold.radial_sub_one_retraction hz
  have hκν : Topology.IsOpenEmbedding fun z => κ (ν z) :=
    .of_continuous_injective_isOpenMap (hκl.contMDiff.continuous.comp hνl.contMDiff.continuous)
      (hκi.comp hνi) (hκl.isOpenMap.comp hνl.isOpenMap)
  let H : EndCobordism (ClosedOrientedManifold.sphere 3) Y :=
    { carrier := X
      orientation := A.orientation.restrictOpens X
      inMap := fun p => ⟨i p, hiX p⟩
      outMap := fun p => ⟨A.endMap (L p.1, p.2), hLX p⟩
      isLocalDiffeomorph_inMap := hcorX i hil hiX
      isLocalDiffeomorph_outMap := hcorX _ hLl hLX
      injective_inMap := fun p q h' =>
        ball.injective_endMap (hνi (hκi (congrArg Subtype.val h')))
      injective_outMap := fun p q h' => by
        have h1 := Prod.ext_iff.1 (A.injective_endMap (congrArg Subtype.val h'))
        exact Prod.ext (Real.exp_injective (add_left_cancel h1.1)) h1.2
      preserves_inMap := hpX _ i hil hiX fun p =>
        ((hκ _).comp ((preserves_univUnitBall _).comp (ball.preserves_endMap p)
          ((hνl _).mdifferentiableAt (by simp))
          ((ball.isLocalDiffeomorph_endMap p).mdifferentiableAt (by simp)))
          ((hκl _).mdifferentiableAt (by simp))
          (((ball.isLocalDiffeomorph_endMap p).comp _ _ (hνl _)).mdifferentiableAt (by simp)))
      preserves_outMap := hpX _ _ hLl hLX fun p => by
        have hd : HasDerivAt L (Real.exp p.1) p.1 := (Real.hasDerivAt_exp p.1).const_add _
        exact (A.preserves_endMap _).comp
          (Manifold.Orientation.PreservesAt.prodMap
            (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd (Real.exp_pos p.1) _)
            (Y.orientation.preservesAt_id _) hd.differentiableAt.mdifferentiableAt
            mdifferentiableAt_id)
          ((A.isLocalDiffeomorph_endMap _).mdifferentiableAt (by simp))
          (hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id)
      isClosed_image_le := fun a => by
        rw [himg, show {p : ℝ × (ClosedOrientedManifold.sphere 3).carrier | p.1 ≤ a} =
          {p | p.1 ∈ Iic a} from rfl, hrad (Iic a)]
        have hK : IsClosed (κ '' (ν '' closedBall 0 (Real.exp a))) := by
          rw [← image_comp]
          exact ((isCompact_closedBall _ _).image hκν.continuous).isClosed
        refine (congrArg IsClosed (Set.ext fun x => ?_)).mpr (hK.preimage continuous_subtype_val)
        constructor
        · rintro ⟨_, ⟨z, ⟨t, ht, hzt⟩, rfl⟩, hx⟩
          exact ⟨_, ⟨z, by rw [mem_closedBall_zero_iff, hzt]; exact Real.exp_le_exp.2 ht, rfl⟩, hx⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
          have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 =>
            x.2 (hx.symm.trans (congrArg κ (h0 ▸ hν0)))
          exact ⟨_, ⟨z, ⟨Real.log ‖z‖, (Real.log_le_iff_le_exp hz0).2
            (mem_closedBall_zero_iff.1 hz), (Real.exp_log hz0).symm⟩, rfl⟩, hx⟩
      isClosed_image_ge := fun a => by
        rw [himg]
        refine IsClosed.preimage continuous_subtype_val ?_
        rw [show (fun p : ℝ × Y.carrier => A.endMap (L p.1, p.2)) '' {p | a ≤ p.1} =
          A.endMap '' {p | L a ≤ p.1} from ?_]
        · exact A.isClosed_image_ge _
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(L p.1, p.2), add_le_add_right (Real.exp_le_exp.2 hp) _, rfl⟩
        · rintro ⟨⟨T, y⟩, hT, rfl⟩
          have hT0 : 0 < T - Real.exp 3 := by
            linarith [show L a ≤ T from hT, show L a = Real.exp 3 + Real.exp a from rfl,
              Real.exp_pos a]
          refine ⟨(Real.log (T - Real.exp 3), y), (Real.le_log_iff_exp_le hT0).2 ?_, ?_⟩
          · linarith [show L a ≤ T from hT, show L a = Real.exp 3 + Real.exp a from rfl]
          · simp [L, Real.exp_log hT0]
      exists_disjoint := ⟨0, disjoint_left.2 fun x ⟨p, _, hp⟩ ⟨q, _, hq⟩ => by
        have h' : κ (ν (ball.endMap p)) = A.endMap (L q.1, q.2) :=
          congrArg Subtype.val (hp.trans hq.symm)
        have h1 : (ν (ball.endMap p)).ofLp 0 = L q.1 := by
          rw [← split_symm_fst]
          exact congrArg Prod.fst (A.injective_endMap h')
        have h2 := (le_abs_self _).trans ((PiLp.norm_apply_le (ν (ball.endMap p)) 0).trans
          (hν1 _).le)
        rw [h1] at h2
        linarith [show L q.1 = Real.exp 3 + Real.exp q.1 from rfl, Real.exp_pos q.1,
          Real.one_lt_exp_iff.2 (show (0 : ℝ) < 3 by norm_num)]⟩
      isCompact_compl := fun a b => by
        rw [himg, himg, ← preimage_union, ← preimage_compl, Subtype.isCompact_iff,
          image_preimage_eq_inter_range]
        set O : Set A.carrier := κ '' (ν '' Metric.ball 0 (Real.exp a)) ∪
          A.endMap '' {p | L b < p.1}
        have hO : IsOpen O := (by
          simp only [O, ← image_comp]
          exact (hκν.isOpenMap _ isOpen_ball).union
            (A.isOpenEmbedding_endMap.isOpenMap _ (isOpen_lt continuous_const continuous_fst)))
        have hK : IsCompact Oᶜ := (A.isCompact_compl (L b)).of_isClosed_subset hO.isClosed_compl
          (compl_subset_compl.2 subset_union_right)
        refine (congrArg IsCompact (Set.ext fun x => ?_)).mpr hK
        constructor
        · rintro ⟨hx, ⟨⟨x', hx'⟩, rfl⟩⟩ (⟨_, ⟨z, hz, rfl⟩, hzx⟩ | ⟨⟨T, y⟩, hT, hTx⟩)
          · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 =>
              hx' (hzx.symm.trans (congrArg κ (h0 ▸ hν0)))
            refine hx (.inl ?_)
            rw [show {p : ℝ × (ClosedOrientedManifold.sphere 3).carrier | p.1 < a} =
              {p | p.1 ∈ Iio a} from rfl, hrad (Iio a)]
            exact ⟨_, ⟨z, ⟨Real.log ‖z‖, (Real.log_lt_iff_lt_exp hz0).2
              (mem_ball_zero_iff.1 hz), (Real.exp_log hz0).symm⟩, rfl⟩, hzx⟩
          · have hT0 : 0 < T - Real.exp 3 := by
              linarith [show L b < T from hT, show L b = Real.exp 3 + Real.exp b from rfl,
                Real.exp_pos b]
            refine hx (.inr ⟨(Real.log (T - Real.exp 3), y),
              (Real.lt_log_iff_exp_lt hT0).2 ?_, ?_⟩)
            · linarith [show L b < T from hT, show L b = Real.exp 3 + Real.exp b from rfl]
            · simpa [L, Real.exp_log hT0] using hTx
        · intro hx
          refine ⟨fun hx' => hx ?_, ⟨⟨x, fun h0 => hx (.inl ⟨0, ⟨0, mem_ball_self (Real.exp_pos a),
            hν0⟩, h0.symm⟩)⟩, rfl⟩⟩
          rcases hx' with hx' | ⟨p, hp, hpx⟩
          · rw [show {p : ℝ × (ClosedOrientedManifold.sphere 3).carrier | p.1 < a} =
              {p | p.1 ∈ Iio a} from rfl, hrad (Iio a)] at hx'
            obtain ⟨_, ⟨z, ⟨t, ht, hzt⟩, rfl⟩, hzx⟩ := hx'
            exact .inl ⟨_, ⟨z, mem_ball_zero_iff.2 (hzt ▸ Real.exp_lt_exp.2 ht), rfl⟩, hzx⟩
          · exact .inr ⟨(L p.1, p.2), show L b < L p.1 by
              simp only [L]; linarith [Real.exp_lt_exp.2 (show b < p.1 from hp)], hpx⟩ }
  let gX : X → X := fun x => ⟨G' x, fun h' => x.2 (hG'bij.1 (h'.trans hG'0.symm))⟩
  have hgX : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ gX := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val X _)
      ((Manifold.isLocalDiffeomorph_subtype_val X x).comp _ _ (hG'l x.1 x.2).1)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (((hG'l x.1 x.2).1.contMDiffAt).continuousAt.comp continuous_subtype_val.continuousAt))
  refine ⟨H, ball.nonempty_iso_extend_of_map H H D hD f hf gX hgX ?_ (fun x : X => ?_)
    (fun t u => ?_) ⟨0, 0, fun t y _ => ?_⟩⟩
  · refine ⟨fun a b hab => Subtype.ext (hG'bij.1 (congrArg Subtype.val hab)), fun x => ?_⟩
    obtain ⟨a, ha⟩ := hG'bij.2 x.1
    exact ⟨⟨a, fun h' => x.2 (mem_singleton_iff.2 (by
      rw [← ha, show a = κ 0 from h', hG'0]))⟩, Subtype.ext ha⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (A.orientation.restrictOpens_preserves X _)
      ((hG'l x.1 x.2).2.comp (A.orientation.restrictOpens_preserves X x)
        ((hG'l x.1 x.2).1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hgX x).mdifferentiableAt (by simp))
  · -- the puncture
    refine Subtype.ext ?_
    show G' (κ (ν (ball.endMap (t, u)))) = κ (ν (ball.endMap (t, D u)))
    rw [hG']
    refine congrArg κ ?_
    set r := (√(1 + Real.exp t ^ 2))⁻¹ * Real.exp t
    have hνu : ∀ v : (ClosedOrientedManifold.sphere 3).carrier,
        ν (ball.endMap (t, v)) = r • v.1 := fun v => by
      refine (congrArg ν (ball_endMap t v)).trans ?_
      show OpenPartialHomeomorph.univUnitBall (Real.exp t • v.1) = _
      rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
        mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le,
        smul_smul]
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      have := hν1 (ball.endMap (t, u))
      rw [hνu, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr0.le]
        at this
      exact this.le
    rw [hνu, hνu, ← Real.exp_log hr0]
    rcases le_or_gt (u.1.ofLp 0) 0 with hu | hu
    · rw [hDo u hu]
      refine hGout _ (.inl ?_)
      simpa using mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (Real.log r)).le hu
    · obtain ⟨w, rfl⟩ := exists_gnomonic hu
      rw [hGcone _ (Real.log_nonpos hr0.le hr1), hDe]
  · -- the top
    refine Subtype.ext ?_
    show G' (A.endMap (L t, y)) = A.endMap (L (t + 0), f y)
    rw [add_zero]
    by_cases hy : y ∈ range e₀
    · obtain ⟨w, rfl⟩ := hy
      rw [← A.endChart_split e₀, ← hκdef, hG', hGtop _ _ (by simp [L, (Real.exp_pos t).le]), hfe]
      exact A.endChart_split e₀ _ _
    · rw [hfo y hy]
      refine Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hy ?_
      exact ⟨_, congrArg Prod.snd (A.injective_endMap hz)⟩

end Filling

end BordismPresentation.Signature

end
