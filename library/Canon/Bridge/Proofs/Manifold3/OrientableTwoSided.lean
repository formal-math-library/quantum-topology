/-
An orientable surface in an orientable 3-manifold is two-sided.
-/
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sides
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PositiveChart
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.LinearSphereClass
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# Orientable surfaces in orientable 3-manifolds

Let `S` be a compact surface that is locally a coordinate plane of an orientable 3-manifold
without boundary, and let `S` be orientable.  Among the flat charts at a point those that are
positive on the surface fall into two classes in the oriented atlas of the manifold, exchanged by
the reflection of the height; keeping one class, the positive heights form one side of `S`, so
`S` is two-sided.

## Main results

* `Canon.isTwoSided_of_isOrientableManifold`
* `TopManifold.IsProperSubmanifold.isTwoSided_of_isOrientableManifold`
-/

noncomputable section

open Filter Topology Metric Set Function

namespace Canon

/-- The reflection of space in the plane `w₂ = 0`. -/
private def heightFlip : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))ᗮ).toContinuousLinearEquiv

private theorem heightFlip_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    heightFlip v i = if i = 2 then -v i else v i := by
  simp only [heightFlip, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  split_ifs with h
  · subst h; simp [EuclideanSpace.inner_single_left]; ring
  · simp [EuclideanSpace.inner_single_left, h]

private theorem det_heightFlip :
    (heightFlip : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))).det < 0 := by
  change LinearMap.det (Submodule.reflection _).toLinearMap < 0
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

/-- The plane as the coordinate plane `w₂ = 0` of space. -/
private def levelIncl (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[z 0, z 1, 0]

/-- The first two coordinates. -/
private def levelProj (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[w 0, w 1]

private theorem continuous_levelIncl : Continuous levelIncl :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

private theorem continuous_levelProj : Continuous levelProj :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

private theorem levelProj_levelIncl (z : EuclideanSpace ℝ (Fin 2)) : levelProj (levelIncl z) = z :=
    by
  ext i; fin_cases i <;> simp [levelProj, levelIncl]

private theorem levelIncl_levelProj {w : EuclideanSpace ℝ (Fin 3)} (h : w 2 = 0) : levelIncl
    (levelProj w) = w := by
  ext i; fin_cases i <;> simp [levelProj, levelIncl, h]

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A chart of space in which `S` is the plane `w₂ = 0`. -/
private def IsFlat (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0

variable {Φ Φ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

open Classical in
/-- The chart of the surface given by a flat chart, with `x₀` a value for points elsewhere. -/
private def levelChart (hΦ : IsFlat S Φ) (x₀ : S) : OpenPartialHomeomorph S
    (EuclideanSpace ℝ (Fin 2)) where
  toFun y := levelProj (Φ y)
  invFun z := if h : levelIncl z ∈ Φ.target then
    ⟨Φ.symm (levelIncl z), (hΦ _ (Φ.map_target h)).2 (by rw [Φ.right_inv h]; simp [levelIncl])⟩
    else x₀
  source := Subtype.val ⁻¹' Φ.source
  target := levelIncl ⁻¹' Φ.target
  map_source' y hy := by
    show levelIncl (levelProj (Φ y)) ∈ Φ.target
    rw [levelIncl_levelProj ((hΦ _ hy).1 y.2)]
    exact Φ.map_source hy
  map_target' z (hz : levelIncl z ∈ Φ.target) := by
    simpa [dif_pos hz] using Φ.map_target hz
  left_inv' y hy := by
    have h : levelIncl (levelProj (Φ y)) = Φ y := levelIncl_levelProj ((hΦ _ hy).1 y.2)
    refine Subtype.ext ?_
    simp only [h, dif_pos (Φ.map_source hy)]
    exact Φ.left_inv hy
  right_inv' z (hz : levelIncl z ∈ Φ.target) := by
    simp only [dif_pos hz, Φ.right_inv hz, levelProj_levelIncl]
  open_source := Φ.open_source.preimage continuous_subtype_val
  open_target := Φ.open_target.preimage continuous_levelIncl
  continuousOn_toFun := continuous_levelProj.comp_continuousOn
    (Φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
    refine (Φ.continuousOn_symm.comp continuous_levelIncl.continuousOn fun _ h => h).congr
      fun z hz => ?_
    simp [dif_pos (show levelIncl z ∈ Φ.target from hz)]

private theorem levelChart_symm_val (hΦ : IsFlat S Φ) (x₀ : S) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : levelIncl z ∈ Φ.target) :
    ((levelChart hΦ x₀).symm z : M) = Φ.symm (levelIncl z) := by
  simp [levelChart, dif_pos hz]

variable (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))))
    (B : Set (OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))))

/-- The oriented atlases of the manifold and of the surface. -/
private structure IsOrientedPair : Prop where
  cover : ∀ x : M, ∃ e ∈ A, x ∈ e.source
  compatible : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
    IsOrientationPreservingAt (e' ∘ e.symm) (e x)
  cover_surface : ∀ x : S, ∃ b ∈ B, x ∈ b.source
  compatible_surface : ∀ b ∈ B, IsPositiveFor B b

private abbrev Cls := C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    {v : (EuclideanSpace ℝ (Fin 3)) // v ≠ 0})

/-- The class of a chart at a point, read in the oriented atlas of the manifold. -/
private def HasSense (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (x : M) (G : Cls) :
    Prop :=
  ∃ e ∈ A, x ∈ e.source ∧ HasLocalClass (e ∘ Φ.symm) (Φ x) G

/-- Two classes are the same or differ by the reflection of the height. -/
private def Alike (F G : Cls) : Prop :=
  F.Homotopic G ∨ F.Homotopic (sphereClassComp G (linearSphereClass heightFlip))

private theorem flip_flip (G : Cls) :
    (sphereClassComp (sphereClassComp G (linearSphereClass heightFlip))
      (linearSphereClass heightFlip)).Homotopic G := by
  rw [sphereClassComp_assoc]
  have h := sphereClassComp_homotopic (ContinuousMap.Homotopic.refl G)
    (sphereClassComp_linearSphereClass_self heightFlip)
  rwa [sphereClassComp_sphereToPunctured] at h

/-- The chosen one of a class and its reflection. -/
private def preferred (G : Cls) : Cls := @Classical.epsilon Cls ⟨G⟩ fun F => Alike F G

private theorem alike_preferred (G : Cls) : Alike (preferred G) G :=
  Classical.epsilon_spec (p := fun F => Alike F G) ⟨G, Or.inl (.refl G)⟩

private theorem preferred_eq {G G' : Cls} (h : Alike G' G) : preferred G' = preferred G := by
  refine congrArg (@Classical.epsilon Cls ⟨G⟩) (funext fun F => propext ?_)
  rcases h with h | h
  · exact or_congr ⟨fun e => e.trans h, fun e => e.trans h.symm⟩
      ⟨fun e => e.trans (sphereClassComp_homotopic h (.refl _)),
        fun e => e.trans (sphereClassComp_homotopic h.symm (.refl _))⟩
  · have h' := (sphereClassComp_homotopic h (.refl _)).trans (flip_flip G)
    refine or_comm.trans ?_
    exact or_congr ⟨fun e => e.trans h', fun e => e.trans h'.symm⟩
      ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

variable {A B}

/-- The class of a chart is the same in every chart of the atlas. -/
private theorem HasSense.hasLocalClass (hAB : IsOrientedPair A B) {x : M} (hx : x ∈ Φ.source)
    {G : Cls} (h : HasSense A Φ x G) {e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he' : e' ∈ A)
    (hxe' : x ∈ e'.source) : HasLocalClass (e' ∘ Φ.symm) (Φ x) G := by
  obtain ⟨e, he, hxe, hG⟩ := h
  have hp : Φ x ∈ ((Φ.symm.trans e).trans (e.symm.trans e')).source := by
    simp [Φ.map_source hx, Φ.left_inv hx, hxe, hxe', e.map_source hxe]
  have hcl : HasLocalClass (e.symm.trans e') ((Φ.symm.trans e) (Φ x)) (sphereToPunctured 3) := by
    rw [show (Φ.symm.trans e) (Φ x) = e x by simp [Φ.left_inv hx]]
    exact hAB.compatible e he e' he' x ⟨hxe, hxe'⟩
  refine ((hasLocalClass_trans _ _ hp hG hcl).of_homotopic
    (sphereClassComp_left_homotopic G)).congr ?_
  filter_upwards [(Φ.symm.trans e).open_source.mem_nhds hp.1] with y hy
  simp [e.left_inv (show Φ.symm y ∈ e.source from hy.2)]

/-- A chart that is positive on the surface and of the chosen class at a point. -/
private structure IsGood (hΦ : IsFlat S Φ) (x : S)
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))))
    (B : Set (OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))) : Prop where
  mem : (x : M) ∈ Φ.source
  surface : ∀ b ∈ B, x ∈ b.source →
    IsOrientationPreservingAt (b ∘ (levelChart hΦ x).symm) (levelChart hΦ x x)
  sense : ∃ G, HasSense A Φ x G ∧ (preferred G).Homotopic G

/-- The change of two level charts does not see the value given to points elsewhere. -/
private theorem levelChart_change_congr (hΦ : IsFlat S Φ) {x x₀ x₁ : S}
    (hx : (x : M) ∈ Φ.source) {b : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} :
    (fun z => b ((levelChart hΦ x₀).symm z)) =ᶠ[𝓝 (levelProj (Φ x))]
      fun z => b ((levelChart hΦ x₁).symm z) := by
  filter_upwards [(Φ.open_target.preimage continuous_levelIncl).mem_nhds
    (show levelIncl (levelProj (Φ x)) ∈ Φ.target by
      rw [levelIncl_levelProj ((hΦ _ hx).1 x.2)]; exact Φ.map_source hx)] with z hz
  refine congrArg b (Subtype.ext ?_)
  rw [levelChart_symm_val hΦ x₀ hz, levelChart_symm_val hΦ x₁ hz]

/-- Two good charts at a point have positive heights on the same side there. -/
private theorem IsGood.eventually_iff (hAB : IsOrientedPair A B) {x : S} {hΦ : IsFlat S Φ}
    {hΦ' : IsFlat S Φ'} (h : IsGood hΦ x A B) (h' : IsGood hΦ' x A B) :
    ∀ᶠ y in 𝓝 (x : M), 0 < Φ y 2 ↔ 0 < Φ' y 2 := by
  set ψ := Φ.symm.trans Φ' with hψ
  set P := Φ x with hP
  have hPψ : P ∈ ψ.source := by simp [hψ, hP, Φ.map_source h.mem, Φ.left_inv h.mem, h'.mem]
  have hP0 : P 2 = 0 := (hΦ _ h.mem).1 x.2
  have hlevel : ∀ w ∈ ψ.source, ψ w 2 = 0 ↔ w 2 = 0 := fun w hw => by
    show Φ' (Φ.symm w) 2 = 0 ↔ _
    rw [← hΦ' _ (show Φ.symm w ∈ Φ'.source from hw.2), hΦ _ (Φ.map_target hw.1), Φ.right_inv hw.1]
  obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_ball.mem_iff.1 (ψ.open_source.mem_nhds hPψ)
  set U := ball P R ∩ {w : (EuclideanSpace ℝ (Fin 3)) | 0 < w 2} with hU
  set D := ball P R ∩ {w : (EuclideanSpace ℝ (Fin 3)) | w 2 < 0} with hD
  have hproj : Continuous fun w : (EuclideanSpace ℝ (Fin 3)) => w 2 := by fun_prop
  have hUc : IsPreconnected U := ((convex_ball P R).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear 0)
    ).isPreconnected
  have hDc : IsPreconnected D := ((convex_ball P R).inter
    (convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear 0)
    ).isPreconnected
  have hc : ContinuousOn (fun w => ψ w 2) (ball P R) :=
    hproj.comp_continuousOn (ψ.continuousOn.mono hRs)
  have hsign : ∀ T, IsPreconnected T → T ⊆ ball P R → (∀ w ∈ T, w 2 ≠ 0) →
      (∀ w ∈ T, 0 < ψ w 2) ∨ ∀ w ∈ T, ψ w 2 < 0 := by
    intro T hT hTs hne
    by_contra hh
    push Not at hh
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hh
    obtain ⟨c, hc', h0⟩ := hT.intermediate_value ha hb (hc.mono hTs) ⟨ha', hb'⟩
    exact hne c hc' ((hlevel c (hRs (hTs hc'))).1 h0)
  have hopen : IsOpen (ψ '' ball P R) := ψ.isOpen_image_of_subset_source isOpen_ball hRs
  have hψP : ψ P 2 = 0 := (hlevel P hPψ).2 hP0
  -- the height takes both signs
  have hboth : ∀ s : ℝ, s ≠ 0 → ∃ w ∈ ball P R, 0 < ψ w 2 * s := by
    intro s hs
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen (ψ P) ⟨P, mem_ball_self hR, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hδs (show ψ P + (δ / 2 / |s| * s) • EuclideanSpace.single (2 : Fin 3)
        (1 : ℝ) ∈ ball (ψ P) δ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_div, abs_abs, div_mul_cancel₀ _ (abs_pos.2 hs).ne', PiLp.norm_single]
      rw [norm_one, mul_one, abs_of_pos (by positivity)]
      linarith)
    refine ⟨w, hw, ?_⟩
    rw [hw']
    simp [hψP]
    have : 0 < δ / 2 / |s| * (s * s) := mul_pos (by positivity) (mul_self_pos.2 hs)
    linarith
  rcases hsign U hUc inter_subset_left fun w hw => (ne_of_gt hw.2) with hu | hu <;>
    rcases hsign D hDc inter_subset_left fun w hw => (ne_of_lt hw.2) with hd | hd
  · obtain ⟨w, hw, hw'⟩ := hboth (-1) (by norm_num)
    rcases lt_trichotomy (w 2) 0 with hlt | heq | hgt
    · nlinarith [hd w ⟨hw, hlt⟩]
    · nlinarith [(hlevel w (hRs hw)).2 heq]
    · nlinarith [hu w ⟨hw, hgt⟩]
  · -- the good case
    filter_upwards [(Φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      (show (x : M) ∈ Φ.source ∩ Φ ⁻¹' ball P R from ⟨h.mem, mem_ball_self hR⟩)] with y hy
    have hyψ : ψ (Φ y) = Φ' y := by simp [hψ, Φ.left_inv hy.1]
    rw [← hyψ]
    rcases lt_trichotomy (Φ y 2) 0 with hlt | heq | hgt
    · exact iff_of_false hlt.not_gt (hd _ ⟨hy.2, hlt⟩).not_gt
    · rw [heq, (hlevel _ (hRs hy.2)).2 heq]
    · exact iff_of_true hgt (hu _ ⟨hy.2, hgt⟩)
  · -- the heights are exchanged: then the reflection would keep the class
    exfalso
    obtain ⟨G, hG, hGp⟩ := h.sense
    obtain ⟨G', hG', hGp'⟩ := h'.sense
    obtain ⟨e, he, hxe⟩ := hAB.cover x
    have hGe := hG.hasLocalClass hAB h.mem he hxe
    have hGe' := hG'.hasLocalClass hAB h'.mem he hxe
    -- the change of surface charts
    set σ := levelChart hΦ x
    set σ' := levelChart hΦ' x
    set g := σ.symm.trans σ' with hgdef
    set p := σ x with hp
    have hxσ : x ∈ σ.source := h.mem
    have hxσ' : x ∈ σ'.source := h'.mem
    have hpg : p ∈ g.source := ⟨σ.map_source hxσ, by simpa [σ.left_inv hxσ, hp] using hxσ'⟩
    obtain ⟨b, hb, hxb⟩ := hAB.cover_surface x
    have hgor : IsOrientationPreservingAt g p :=
      isOrientationPreservingAt_change (e := σ) (a := b) (a' := σ') hxσ hxb hxσ'
        (h.surface b hb hxb) (isOrientationPreservingAt_change_symm hxσ' hxb (h'.surface b hb hxb))
    set K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
        !₂[g !₂[w 0, w 1] 0, g !₂[w 0, w 1] 1, -(w 2)] with hK
    have hPp : P = !₂[p 0, p 1, 0] :=
      (levelIncl_levelProj hP0).symm.trans rfl
    have hkey : HasLocalClass
        (fun w : (EuclideanSpace ℝ (Fin 3)) => !₂[g !₂[w 0, w 1] 0, g !₂[w 0, w 1] 1, w 2]) P
        (sphereToPunctured 3) := by
      rw [hPp]; exact (isOrientationPreservingAt_prod_height_iff hpg).2 hgor
    have hcont : ContinuousAt
        (fun w : (EuclideanSpace ℝ (Fin 3)) => !₂[g !₂[w 0, w 1] 0, g !₂[w 0, w 1] 1, w 2]) P := by
      have hg2 : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin 3)) => g !₂[w 0, w 1]) P :=
        ContinuousAt.comp (g := g) (g.continuousAt (show (levelProj P) ∈ g.source from hpg))
          continuous_levelProj.continuousAt
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      · exact ((by fun_prop : Continuous fun z : (EuclideanSpace ℝ (Fin 2)) => z
            0).continuousAt).comp hg2
      · exact ((by fun_prop : Continuous fun z : (EuclideanSpace ℝ (Fin 2)) => z
            1).continuousAt).comp hg2
      · exact hproj.continuousAt
    have hKcls : HasLocalClass K P (linearSphereClass heightFlip) := by
      have h1 := HasLocalClass.comp (hasLocalClass_linear heightFlip _) hkey hcont
        (Eventually.of_forall fun _ => heightFlip.continuous.continuousAt)
        (eventually_nhdsWithin_of_forall fun _ hy h => hy (heightFlip.injective h))
      rw [sphereClassComp_sphereToPunctured] at h1
      refine h1.congr (Eventually.of_forall fun w => ?_)
      ext i
      fin_cases i <;> simp [hK, Function.comp, heightFlip_apply]
    -- on the plane the change of flat charts is the change of level charts
    have hplane : ∀ w ∈ ψ.source, w 2 = 0 → ψ w = K w := by
      intro w hw hw2
      have hz : levelIncl (levelProj w) = w := levelIncl_levelProj hw2
      have hσ : ((σ.symm (levelProj w) : S) : M) = Φ.symm w := by
        rw [levelChart_symm_val hΦ x (by rw [hz]; exact hw.1), hz]
      have hg : g (levelProj w) = levelProj (ψ w) := by
        show levelProj (Φ' (σ.symm (levelProj w) : S)) = _
        rw [hσ]; rfl
      have h0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 2)) => z 0) hg
      have h1 := congrArg (fun z : (EuclideanSpace ℝ (Fin 2)) => z 1) hg
      ext i
      fin_cases i
      · simpa [hK, levelProj] using h0.symm
      · simpa [hK, levelProj] using h1.symm
      · simpa [hK, hw2] using (hlevel w hw).2 hw2
    obtain ⟨R', hR', hR's⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ball_mem_nhds P hR)
    have hψcls : HasLocalClass ψ P (linearSphereClass heightFlip) := by
      filter_upwards [hKcls, Ioc_mem_nhdsGT hR'] with r ⟨G₁, hG₁, hG₁'⟩ hr
      obtain ⟨G₂, hG₂⟩ := exists_sphereMap (f := ψ) (ψ.continuousOn.mono (hR's.trans hRs))
        (ψ.injOn.mono (hR's.trans hRs)) hr
      refine ⟨G₂, hG₂, ContinuousMap.Homotopic.trans ?_ hG₁'⟩
      refine homotopic_of_family
          (fun t u => (1 - t) • (G₂ u : EuclideanSpace ℝ (Fin 3)) + t •
          (G₁ u : EuclideanSpace ℝ (Fin 3))) (by fun_prop)
        (fun t u h0 => ?_) (fun u => by simp) (fun u => by simp)
      have hmem : P + r • (u : EuclideanSpace ℝ (Fin 3)) ∈ ball P R := hR's
          (add_smul_mem_closedBall u hr.1.le hr.2)
      have hKP : K P 2 = 0 := by simp [hK, hP0]
      have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h0
      rcases lt_trichotomy ((P + r • (u : EuclideanSpace ℝ (Fin 3))) 2) 0 with hlt | heq | hgt
      · have a1 := hd _ ⟨hmem, hlt⟩
        have a2 : 0 < K (P + r • (u : EuclideanSpace ℝ (Fin 3))) 2 := by
          simp [hK] at hlt ⊢; linarith
        simp only [hG₁ u, hG₂ u] at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
          hψP, hKP, sub_zero] at h2
        rcases eq_or_lt_of_le t.2.1 with ht | ht
        · rw [← ht] at h2; linarith
        · nlinarith [mul_pos ht a2, mul_nonneg (sub_nonneg.2 t.2.2) a1.le]
      · have heq' : (G₂ u : EuclideanSpace ℝ (Fin 3)) = G₁ u := by
          rw [hG₁ u, hG₂ u, hplane _ (hRs hmem) heq, hplane P hPψ hP0]
        rw [heq', ← add_smul, sub_add_cancel, one_smul] at h0
        exact (G₁ u).2 h0
      · have a1 := hu _ ⟨hmem, hgt⟩
        have a2 : K (P + r • (u : EuclideanSpace ℝ (Fin 3))) 2 < 0 := by
          simp [hK] at hgt ⊢; linarith
        simp only [hG₁ u, hG₂ u] at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
          hψP, hKP, sub_zero] at h2
        rcases eq_or_lt_of_le t.2.1 with ht | ht
        · rw [← ht] at h2; linarith
        · nlinarith [mul_neg_of_pos_of_neg ht a2,
            mul_nonneg (sub_nonneg.2 t.2.2) (neg_nonneg.2 a1.le)]
    have hq : ψ P ∈ (Φ'.symm.trans e).source := by
      have : ψ P = Φ' x := by simp [hψ, hP, Φ.left_inv h.mem]
      simp [this, Φ'.map_source h'.mem, Φ'.left_inv h'.mem, hxe]
    have hψP' : ψ P = Φ' x := by simp [hψ, hP, Φ.left_inv h.mem]
    have hcomp := hasLocalClass_trans ψ (Φ'.symm.trans e) ⟨hPψ, hq⟩ hψcls
      (G := G') (by rw [hψP']; exact hGe')
    have hGeq : G.Homotopic (sphereClassComp G' (linearSphereClass heightFlip)) := by
      refine HasLocalClass.homotopic hGe (hcomp.congr ?_)
      filter_upwards [ψ.open_source.mem_nhds hPψ] with w hw
      simp [hψ, Φ'.left_inv (show Φ.symm w ∈ Φ'.source from hw.2)]
    have hp' : preferred G = preferred G' := preferred_eq (Or.inr hGeq)
    have hfix : (sphereClassComp G' (linearSphereClass heightFlip)).Homotopic G' :=
      hGeq.symm.trans ((hGp.symm.trans (hp' ▸ ContinuousMap.Homotopic.refl _)).trans hGp')
    obtain ⟨L, hL⟩ := exists_left_inverse_class (Φ'.symm.trans e) (p := Φ' x) (hψP' ▸ hq) hGe'
    exact det_heightFlip.not_gt (det_pos_of_sphereClassComp_homotopic hL hfix)
  · obtain ⟨w, hw, hw'⟩ := hboth 1 one_ne_zero
    rcases lt_trichotomy (w 2) 0 with hlt | heq | hgt
    · nlinarith [hd w ⟨hw, hlt⟩]
    · nlinarith [(hlevel w (hRs hw)).2 heq]
    · nlinarith [hu w ⟨hw, hgt⟩]

/-- A chart followed by a linear automorphism of space that keeps the plane. -/
private theorem IsFlat.transHomeomorph (hΦ : IsFlat S Φ)
    (L : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (hL : ∀ v, L v 2 = 0 ↔ v 2 = 0) : IsFlat S (Φ.transHomeomorph L.toHomeomorph) :=
  fun y hy => (hΦ y (by simpa using hy)).trans (hL _).symm

/-- About each point of the surface some flat chart is good at all surface points near it. -/
private theorem exists_good (hAB : IsOrientedPair A B) {x : S} (hΦ : IsFlat S Φ)
    (hx : (x : M) ∈ Φ.source) :
    ∃ (Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hΨ : IsFlat S Ψ) (W : Set M),
        IsOpen W ∧ (x : M) ∈ W ∧
      W ⊆ Ψ.source ∧ ∀ y : S, (y : M) ∈ W → IsGood hΨ y A B := by
  obtain ⟨b, hb, hxb⟩ := hAB.cover_surface x
  obtain ⟨e, he, hxe⟩ := hAB.cover x
  -- first make the surface chart positive
  obtain ⟨Φ₁, hΦ₁, hx₁, hpos⟩ : ∃ (Φ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (hΦ₁ : IsFlat S Φ₁),
      (x : M) ∈ Φ₁.source ∧
        IsOrientationPreservingAt (b ∘ (levelChart hΦ₁ x).symm) (levelChart hΦ₁ x x) := by
    by_cases h : IsOrientationPreservingAt (b ∘ (levelChart hΦ x).symm) (levelChart hΦ x x)
    · exact ⟨Φ, hΦ, hx, h⟩
    have hR : ∀ v : EuclideanSpace ℝ (Fin 3), coordReflection 3 v 2 = 0 ↔ v 2 = 0 := fun v => by
      simp [coordReflection_apply]
    refine ⟨_, hΦ.transHomeomorph (coordReflection 3) hR, by simpa using hx, ?_⟩
    have key := isOrientationPreservingAt_of_not (show x ∈ (levelChart hΦ x).source from hx) hxb h
    have hcomm : ∀ w : EuclideanSpace ℝ (Fin 3), levelProj (coordReflection 3 w) = coordReflection
        2 (levelProj w) :=
      fun w => by ext i; fin_cases i <;> simp [levelProj, coordReflection_apply]
    have hat : levelChart (hΦ.transHomeomorph (coordReflection 3) hR) x x =
        reflectedChart (levelChart hΦ x) x := hcomm _
    rw [hat]
    refine HasLocalClass.congr key ?_
    filter_upwards [(reflectedChart (levelChart hΦ x)).open_target.mem_nhds
      ((reflectedChart (levelChart hΦ x)).map_source
        (show x ∈ (reflectedChart (levelChart hΦ x)).source by
          rw [reflectedChart_source]; exact hx))] with z hz
    refine congrArg b ?_
    set y := (reflectedChart (levelChart hΦ x)).symm z with hy
    have hys := (reflectedChart (levelChart hΦ x)).map_target hz
    rw [reflectedChart_source] at hys
    set T := levelChart (hΦ.transHomeomorph (coordReflection 3) hR) x with hT
    have hys' : (y : M) ∈ Φ.source := hys
    have hyT : y ∈ T.source :=
      show (y : M) ∈ (Φ.transHomeomorph (coordReflection 3).toHomeomorph).source by simpa using hys'
    have hzy : T y = z := by
      show levelProj (coordReflection 3 (Φ y)) = z
      rw [hcomm]
      exact (reflectedChart (levelChart hΦ x)).right_inv hz
    rw [← hzy, T.left_inv hyT]
  -- then choose the height
  have hsrc : Φ₁ x ∈ (Φ₁.symm.trans e).source := by
    simp [Φ₁.map_source hx₁, Φ₁.left_inv hx₁, hxe]
  obtain ⟨G, hG⟩ := exists_hasLocalClass (Φ₁.symm.trans e).continuousOn (Φ₁.symm.trans e).injOn
    ((Φ₁.symm.trans e).open_source.mem_nhds hsrc)
  obtain ⟨Ψ, hΨ, hxΨ, hσ, G₂, hG₂, hG₂p⟩ : ∃
      (Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hΨ : IsFlat S Ψ),
      (x : M) ∈ Ψ.source ∧
        IsOrientationPreservingAt (b ∘ (levelChart hΨ x).symm) (levelChart hΨ x x) ∧
        ∃ G₂, HasLocalClass (e ∘ Ψ.symm) (Ψ x) G₂ ∧ (preferred G₂).Homotopic G₂ := by
    rcases alike_preferred G with h | h
    · exact ⟨Φ₁, hΦ₁, hx₁, hpos, G, hG, h⟩
    have hH : ∀ v : EuclideanSpace ℝ (Fin 3), heightFlip v 2 = 0 ↔ v 2 = 0 := fun v => by simp
        [heightFlip_apply]
    refine ⟨_, hΦ₁.transHomeomorph heightFlip hH, by simpa using hx₁, ?_,
      sphereClassComp G (linearSphereClass heightFlip), ?_, ?_⟩
    · have hp : ∀ w : EuclideanSpace ℝ (Fin 3), levelProj (heightFlip w) = levelProj w := fun w =>
          by
        ext i; fin_cases i <;> simp [levelProj, heightFlip_apply]
      rw [show levelChart (hΦ₁.transHomeomorph heightFlip hH) x x = levelChart hΦ₁ x x from hp _]
      refine HasLocalClass.congr hpos ?_
      filter_upwards [(levelChart hΦ₁ x).open_target.mem_nhds
        ((levelChart hΦ₁ x).map_source hx₁)] with z hz
      refine congrArg b ?_
      set y := (levelChart hΦ₁ x).symm z
      set T := levelChart (hΦ₁.transHomeomorph heightFlip hH) x
      have hys : (y : M) ∈ Φ₁.source := (levelChart hΦ₁ x).map_target hz
      have hyT : y ∈ T.source :=
        show (y : M) ∈ (Φ₁.transHomeomorph heightFlip.toHomeomorph).source by simpa using hys
      have hzy : T y = z := (hp _).trans ((levelChart hΦ₁ x).right_inv hz)
      rw [← hzy, T.left_inv hyT]
    · have hinv : heightFlip.symm = heightFlip := by
        refine ContinuousLinearEquiv.ext (funext fun v => ?_)
        refine heightFlip.symm_apply_eq.2 ?_
        ext i; fin_cases i <;> simp [heightFlip_apply]
      have hone : heightFlip (heightFlip (Φ₁ x)) = Φ₁ x := by
        ext i; fin_cases i <;> simp [heightFlip_apply]
      have h1 := HasLocalClass.comp (f := heightFlip) (g := Φ₁.symm.trans e)
        (p := heightFlip (Φ₁ x)) (hone.symm ▸ hG) (hasLocalClass_linear heightFlip _)
        heightFlip.continuous.continuousAt ?_ ?_
      · refine (show HasLocalClass _ _ _ from h1).congr (Eventually.of_forall fun w => ?_)
        show e (Φ₁.symm (heightFlip w)) = e (Φ₁.symm (heightFlip.symm w))
        rw [hinv]
      · rw [hone]; exact OpenPartialHomeomorph.eventually_continuousAt _ hsrc
      · rw [hone]
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((Φ₁.symm.trans e).open_source.mem_nhds hsrc), self_mem_nhdsWithin] with y hy hne h0
        exact hne ((Φ₁.symm.trans e).injOn hy hsrc h0)
    · rw [preferred_eq (G := G) (Or.inr (.refl _))]
      exact h
  -- both conditions persist on a ball
  set σ := levelChart hΨ x with hσdef
  have hxσ : σ x ∈ (σ.symm.trans b).source :=
    ⟨σ.map_source hxΨ, by simpa [σ.left_inv (show x ∈ σ.source from hxΨ)] using hxb⟩
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((σ.symm.trans b).open_source.mem_nhds hxσ)
  obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_ball.mem_iff.1 ((Ψ.symm.trans e).open_source.mem_nhds
    (show Ψ x ∈ (Ψ.symm.trans e).source by simp [Ψ.map_source hxΨ, Ψ.left_inv hxΨ, hxe]))
  refine ⟨Ψ, hΨ, Ψ.source ∩ Ψ ⁻¹' (ball (Ψ x) R ∩ levelProj ⁻¹' ball (σ x) ρ),
    Ψ.isOpen_inter_preimage (isOpen_ball.inter (isOpen_ball.preimage continuous_levelProj)),
    ⟨hxΨ, mem_ball_self hR, mem_ball_self hρ⟩, inter_subset_left, fun y ⟨hyΨ, hyR, hyρ⟩ => ?_⟩
  have hye : (y : M) ∈ e.source := by simpa [Ψ.left_inv hyΨ] using (hRs hyR).2
  have hyσ : y ∈ σ.source := hyΨ
  have hyb : y ∈ b.source := by
    have hy' : σ.symm (σ y) ∈ b.source := (hρs (show σ y ∈ ball (σ x) ρ from hyρ)).2
    rwa [σ.left_inv hyσ] at hy'
  refine ⟨hyΨ, fun b' hb' hyb' => ?_, G₂, ⟨e, he, hye,
    (hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball _ R).isPreconnected
      ((Ψ.symm.trans e).continuousOn.mono hRs) ((Ψ.symm.trans e).injOn.mono hRs)
      (mem_ball_self hR) hyR).1 hG₂⟩, hG₂p⟩
  have hyb₀ : IsOrientationPreservingAt (b ∘ σ.symm) (σ y) :=
    (isOrientationPreservingAt_iff_of_isPreconnected (g := σ.symm.trans b)
      (convex_ball (σ x) ρ).isPreconnected hρs (mem_ball_self hρ) hyρ).1 hσ
  have h' : IsOrientationPreservingAt (b' ∘ σ.symm) (σ y) :=
    isOrientationPreservingAt_change (e := σ) hyσ hyb hyb' hyb₀
      (hAB.compatible_surface b hb b' hb' y ⟨hyb, hyb'⟩)
  exact HasLocalClass.congr h' (levelChart_change_congr hΨ hyΨ)

/-- A compact orientable surface that is locally a coordinate plane of an orientable 3-manifold
without boundary is two-sided. -/
theorem isTwoSided_of_isOrientableManifold (hMo : IsOrientableManifold 3 M)
    (hM : manifoldInterior 3 M = univ) (hS : IsCompact S)
    (hflat : ∀ x ∈ S, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0)
    (hSo : IsOrientableManifold 2 S) : IsTwoSided S := by
  classical
  obtain ⟨hMm, A, hA, hA'⟩ := hMo
  obtain ⟨-, B, hB, hB'⟩ := hSo
  have := hMm.t2Space
  have := hMm.secondCountable
  choose Φ₀ hx₀ hΦ₀ using fun x : S => hflat x x.2
  have hAB : IsOrientedPair A B := ⟨fun x => hA x (hM ▸ mem_univ x), hA',
    fun x => hB x ⟨levelChart (hΦ₀ x) x, hx₀ x⟩, hB'⟩
  choose Φ hΦ W hW hxW hWs hgood using fun x : S => exists_good hAB (hΦ₀ x) (hx₀ x)
  have hball : ∀ x : S, ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧ closure V ⊆ W x := by
    intro x
    have hxs := hWs x (hxW x)
    have hmem : (Φ x).target ∩ (Φ x).symm ⁻¹' W x ∈ 𝓝 (Φ x x) :=
      ((Φ x).isOpen_inter_preimage_symm (hW x)).mem_nhds
        ⟨(Φ x).map_source hxs, by rw [mem_preimage, (Φ x).left_inv hxs]; exact hxW x⟩
    obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem
    have hcl : IsClosed ((Φ x).symm '' closedBall (Φ x x) R) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((Φ x).continuousOn_symm.mono (hRs.trans inter_subset_left))).isClosed
    refine ⟨(Φ x).source ∩ Φ x ⁻¹' ball (Φ x x) R, (Φ x).isOpen_inter_preimage isOpen_ball,
      ⟨hxs, mem_ball_self hR⟩, (closure_minimal ?_ hcl).trans ?_⟩
    · exact fun y hy => ⟨Φ x y, ball_subset_closedBall hy.2, (Φ x).left_inv hy.1⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hRs hz).2
  choose V hV hxV hVW using hball
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover V hV fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxV _⟩
  set O := interior {y : M | ∀ i ∈ t, ∀ j ∈ t, y ∈ V i → y ∈ V j →
    (0 < Φ i y 2 ↔ 0 < Φ j y 2)} with hO
  have hSO : S ⊆ O := fun s hs => by
    rw [hO, mem_interior_iff_mem_nhds]
    refine (t.eventually_all.2 fun i _ => t.eventually_all.2 fun j _ => ?_)
    by_cases hi : s ∈ closure (V i)
    · by_cases hj : s ∈ closure (V j)
      · filter_upwards [(hgood i ⟨s, hs⟩ (hVW i hi)).eventually_iff hAB
          (hgood j ⟨s, hs⟩ (hVW j hj))] with y hy _ _ using hy
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy _ h
        exact absurd (subset_closure h) hy
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with y hy h _
      exact absurd (subset_closure h) hy
  have hcoord : Continuous fun w : (EuclideanSpace ℝ (Fin 3)) => w 2 := by fun_prop
  have hVs : ∀ i, V i ⊆ (Φ i).source := fun i =>
    subset_closure.trans ((hVW i).trans (hWs i))
  have hside : ∀ T : Set ℝ, IsOpen T → IsOpen (O ∩ ⋃ i ∈ t, V i ∩ (fun y => Φ i y 2) ⁻¹' T) :=
    fun T hT => isOpen_interior.inter <| isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      ((hcoord.comp_continuousOn (Φ i).continuousOn).mono (hVs i)).isOpen_inter_preimage (hV i) hT
  set P := O ∩ ⋃ i ∈ t, V i ∩ (fun y => Φ i y 2) ⁻¹' Ioi 0 with hP
  set N := O ∩ ⋃ i ∈ t, V i ∩ (fun y => Φ i y 2) ⁻¹' Iio 0 with hN
  have hcl : ∀ s ∈ S, ∀ c : ℝ, c ≠ 0 → ∀ T : Set M,
      (∀ i ∈ t, ∀ y ∈ V i, y ∈ O → 0 < Φ i y 2 * c → y ∈ T) → s ∈ closure T := by
    intro s hs c hc T hT
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (ht hs)
    let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε => Φ i s + (ε * c) • EuclideanSpace.single
        (2 : Fin 3) (1 : ℝ)
    have hw : Continuous w := by fun_prop
    have hw0 : w 0 = Φ i s := by simp [w]
    have hs' := hVs i hsi
    have htend : Tendsto (fun ε => (Φ i).symm (w ε)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
      have h1 : ContinuousAt (fun ε => (Φ i).symm (w ε)) 0 :=
        ((Φ i).continuousAt_symm (by rw [hw0]; exact (Φ i).map_source hs')).comp hw.continuousAt
      simpa [ContinuousAt, hw0, (Φ i).left_inv hs'] using h1.tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    have hin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ∈ (Φ i).target :=
      mem_nhdsWithin_of_mem_nhds (hw.continuousAt.preimage_mem_nhds
        ((Φ i).open_target.mem_nhds (hw0.symm ▸ (Φ i).map_source hs')))
    filter_upwards [hin, htend.eventually ((isOpen_interior.inter (hV i)).mem_nhds
      ⟨hSO hs, hsi⟩), self_mem_nhdsWithin] with ε hε hεm hεpos
    refine hT i hi _ hεm.2 hεm.1 ?_
    rw [(Φ i).right_inv hε]
    simp only [w, PiLp.add_apply, PiLp.smul_apply, (hΦ i _ hs').1 hs, smul_eq_mul]
    simp only [PiLp.single_apply, if_pos, mul_one, zero_add]
    exact mul_assoc ε c c ▸ mul_pos hεpos (mul_self_pos.2 hc)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range fun x => levelChart (hΦ₀ x) x
      chartAt := fun x => levelChart (hΦ₀ x) x
      mem_chart_source := hx₀
      chart_mem_atlas := fun x => mem_range_self x }
  have hbi : IsLocallyBicollared S := by
    refine (isProperlyEmbeddedSurface_of_charts hS.isClosed fun p hp => ?_).isLocallyBicollared
    refine ⟨((Φ₀ ⟨p, hp⟩).transHomeomorph TopManifold.planeProdLine).trans
      ((euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)),
      by simpa using hx₀ ⟨p, hp⟩, fun y hy => ?_⟩
    exact hΦ₀ ⟨p, hp⟩ y (by simpa using hy.1)
  refine isTwoSided_of_sides (A := P) (B := N) hM hS hbi (hside _ isOpen_Ioi) (hside _ isOpen_Iio)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine Set.disjoint_left.2 fun y hyP hyN => ?_
    obtain ⟨i, hi, hyi, hpos⟩ := mem_iUnion₂.1 hyP.2
    obtain ⟨j, hj, hyj, hneg⟩ := mem_iUnion₂.1 hyN.2
    exact lt_asymm ((interior_subset hyP.1 i hi j hj hyi hyj).1 hpos) hneg
  · refine Set.disjoint_left.2 fun y hyP hyS => ?_
    obtain ⟨i, hi, hyi, hpos⟩ := mem_iUnion₂.1 hyP.2
    exact (ne_of_gt (show 0 < Φ i y 2 from hpos)) ((hΦ i y (hVs i hyi)).1 hyS)
  · refine Set.disjoint_left.2 fun y hyN hyS => ?_
    obtain ⟨i, hi, hyi, hneg⟩ := mem_iUnion₂.1 hyN.2
    exact (ne_of_lt (show Φ i y 2 < 0 from hneg)) ((hΦ i y (hVs i hyi)).1 hyS)
  · have heq : P ∪ S ∪ N = O ∩ ⋃ i ∈ t, V i := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · refine union_subset (union_subset ?_ fun y hy => ⟨hSO hy, ht hy⟩) ?_ <;>
          exact inter_subset_inter_right _ (iUnion₂_mono fun i _ => inter_subset_left)
      · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy.2
        rcases lt_trichotomy (Φ i y 2) 0 with h | h | h
        · exact Or.inr ⟨hy.1, mem_iUnion₂.2 ⟨i, hi, hyi, h⟩⟩
        · exact Or.inl (Or.inr ((hΦ i y (hVs i hyi)).2 h))
        · exact Or.inl (Or.inl ⟨hy.1, mem_iUnion₂.2 ⟨i, hi, hyi, h⟩⟩)
    exact heq ▸ isOpen_interior.inter (isOpen_biUnion fun i _ => hV i)
  · exact fun s hs => hcl s hs 1 one_ne_zero P fun i hi y hy hyO h =>
      ⟨hyO, mem_iUnion₂.2 ⟨i, hi, hy, by simpa using h⟩⟩
  · exact fun s hs => hcl s hs (-1) (by norm_num) N fun i hi y hy hyO h =>
      ⟨hyO, mem_iUnion₂.2 ⟨i, hi, hy, by simpa using h⟩⟩

end Canon

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A compact proper surface in a closed orientable 3-manifold is two-sided when it is
orientable. -/
theorem IsProperSubmanifold.isTwoSided_of_isOrientableManifold
    (h : IsProperSubmanifold 3 2 S) (hM : Canon.IsClosedTopologicalManifold 3 M)
    (hMo : Canon.IsOrientableManifold 3 M) (hSo : Canon.IsOrientableManifold 2 S) :
    Canon.IsTwoSided S := by
  have := hM.compactSpace
  refine Canon.isTwoSided_of_isOrientableManifold hMo hM.interior_eq_univ h.2.1.isCompact
    (fun x hx => ?_) hSo
  rcases h.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, h0, -⟩
  · exact ⟨Φ, hxΦ, fun y hy => by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ hy, mem_coordPlane_three_two_iff]⟩
  · exact absurd (hM.interior_eq_univ ▸ mem_univ x) (show x ∈ Canon.manifoldBoundary 3 M by
      rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff Φ hxΦ,
        Canon.mem_manifoldBoundary_halfSpace_iff]
      exact h0)

end TopManifold
