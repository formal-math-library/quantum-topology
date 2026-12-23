/-
Two planar sets glued along a disc of their boundary spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.Planar
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComplementaryDisc
import Canon.Other.Proofs.Lemmas.Topology.DiscReplacement

/-!
# Planar sets glued along a disc

Two planar sets, each with a bicollared sphere, meet in a disc of both spheres.  By Brown's
theorem and the extension of discs in the sphere each of them goes into a half ball with the disc
on the flat face; the rest of the two spheres then forms the unit sphere, and a collar of it on
the far side is laid out along the rays.  So the union is planar.

* `KneserMilnor.exists_homeomorph_sphere_of_disc`: discs of the sphere are alike.
* `KneserMilnor.face`, `KneserMilnor.halfBall`.
* `KneserMilnor.isPlanar_union_of_disc`.
-/

open Set Metric Filter Topology

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- The place of a point of two discs in the sphere got by gluing them along their rims. -/
def rimKey : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → ℂ × ℝ :=
  Sum.elim (fun w ↦ ((w : ℂ), 1 - ‖(w : ℂ)‖)) fun w ↦ ((w : ℂ), ‖(w : ℂ)‖ - 1)

/-- The sphere is two copies of the disc glued along their rims, the first one given. -/
theorem exists_hemispheres {d : ℂ → S2} (hd : Canon.IsDiscMap d) :
    ∃ q : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → S2, Continuous q ∧ Function.Surjective q ∧
      (∀ w, q (.inl w) = d w) ∧
      ∀ a b, q a = q b ↔ rimKey a = rimKey b := by
  obtain ⟨G₀, hG₀, hrim, hball⟩ := hd.exists_compl
  obtain ⟨G, hG, hGim, hGd⟩ := hd.exists_eqOn_sphere hG₀ hrim
  have hcross : ∀ w v : closedBall (0 : ℂ) 1, d w = G v → ‖(w : ℂ)‖ = 1 ∧ (v : ℂ) = w := by
    intro w v e
    obtain ⟨u, hu, hue⟩ := hGim.subset (e ▸ mem_image_of_mem G v.2)
    rw [← ball_union_sphere] at hu
    rcases hu with hu | hu
    · exact absurd (mem_image_of_mem d w.2) (hball.subset ⟨u, hu, hue⟩)
    · obtain ⟨z, hz, hzu⟩ := hrim.subset (mem_image_of_mem G₀ hu)
      have hwz : (w : ℂ) = z := hd.injOn w.2 (sphere_subset_closedBall hz)
        (hue.symm.trans hzu.symm)
      refine ⟨hwz ▸ mem_sphere_zero_iff_norm.1 hz, ?_⟩
      refine (hG.injOn w.2 v.2 ?_).symm
      rw [hGd (hwz ▸ hz), e]
  refine ⟨Sum.elim (fun w ↦ d w) fun v ↦ G v,
    hd.continuousOn.domRestrict.sumElim hG.continuousOn.domRestrict, fun y ↦ ?_, fun w ↦ rfl, ?_⟩
  · by_cases hy : y ∈ d '' closedBall 0 1
    · obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨.inl ⟨w, hw⟩, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hGim.symm.subset
        (image_mono ball_subset_closedBall (hball.symm.subset hy))
      exact ⟨.inr ⟨v, hv⟩, rfl⟩
  · rintro (w | w) (v | v) <;> simp only [rimKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
    · exact ⟨fun e ↦ by simp [hd.injOn w.2 v.2 e], fun e ↦ by rw [e.1]⟩
    · refine ⟨fun e ↦ ?_, fun ⟨e1, e2⟩ ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hcross w v e
        exact ⟨h2.symm, by rw [h2, h1]⟩
      · rw [← e1] at e2 ⊢
        exact (hGd (mem_sphere_zero_iff_norm.2 (show ‖(w : ℂ)‖ = 1 by linarith))).symm
    · refine ⟨fun e ↦ ?_, fun ⟨e1, e2⟩ ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hcross v w e.symm
        exact ⟨h2, by rw [h2, h1]⟩
      · rw [e1] at e2 ⊢
        exact hGd (mem_sphere_zero_iff_norm.2 (show ‖(v : ℂ)‖ = 1 by linarith))
    · exact ⟨fun e ↦ by simp [hG.injOn w.2 v.2 e], fun e ↦ by rw [e.1]⟩

/-- Any two closed discs in the sphere correspond under a homeomorphism of the sphere. -/
theorem exists_homeomorph_sphere_of_disc {d d' : ℂ → S2} (hd : Canon.IsDiscMap d)
    (hd' : Canon.IsDiscMap d') : ∃ θ : S2 ≃ₜ S2, ∀ w ∈ closedBall (0 : ℂ) 1, θ (d w) = d' w := by
  obtain ⟨q, hq, hqs, hqd, hqe⟩ := exists_hemispheres hd
  obtain ⟨q', hq', hqs', hqd', hqe'⟩ := exists_hemispheres hd'
  let θ : S2 → S2 := q' ∘ Function.surjInv hqs
  have hθq : θ ∘ q = q' := funext fun a ↦
    (hqe' _ _).2 ((hqe _ _).1 (Function.surjInv_eq hqs (q a)))
  have hθ : Continuous θ :=
    (hq.isClosedMap.isQuotientMap hq hqs).continuous_iff.2 (hθq ▸ hq')
  have hbij : Function.Bijective θ := by
    refine ⟨fun x y e ↦ ?_, fun y ↦ ?_⟩
    · rw [← Function.surjInv_eq hqs x, ← Function.surjInv_eq hqs y]
      exact (hqe _ _).2 ((hqe' _ _).1 e)
    · obtain ⟨a, rfl⟩ := hqs' y
      exact ⟨q a, congrFun hθq a⟩
  refine ⟨hθ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hbij), fun w hw ↦ ?_⟩
  show θ (d w) = d' w
  rw [← hqd ⟨w, hw⟩, ← hqd' ⟨w, hw⟩]
  exact congrFun hθq _

/-- The point of the horizontal plane over `w`. -/
def face (w : ℂ) : E3 :=
  !₂[w.re, w.im, 0]

/-- The closed upper half of the unit ball. -/
def halfBall : Set E3 :=
  closedBall 0 1 ∩ {x | 0 ≤ x 2}

theorem norm_face (w : ℂ) : ‖face w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_three]
  simp [face, sq]

theorem face_two (w : ℂ) : face w 2 = 0 := by simp [face]

theorem face_neg (w : ℂ) : face (-w) = -face w := by
  ext i
  fin_cases i <;> simp [face]

theorem continuous_face : Continuous face := by
  unfold face
  fun_prop

theorem injective_face : Function.Injective face := fun w v h ↦ by
  have h0 := congrFun (congrArg (fun x : E3 ↦ (x : Fin 3 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun x : E3 ↦ (x : Fin 3 → ℝ)) h) 1
  exact Complex.ext (by simpa [face] using h0) (by simpa [face] using h1)

/-- A point of the flat plane in the ball is the point over some point of the disc. -/
theorem exists_eq_face {x : E3} (hx : x 2 = 0) : ∃ w : ℂ, face w = x :=
  ⟨⟨x 0, x 1⟩, by ext i; fin_cases i <;> simp [face, hx]⟩

theorem interior_halfBall : interior halfBall = ball 0 1 ∩ {x : E3 | 0 < x 2} := by
  rw [halfBall, interior_inter, interior_closedBall _ one_ne_zero]
  congr 1
  have h : IsOpenMap fun x : E3 ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isOpenMap
      fun r ↦ ⟨EuclideanSpace.single 2 r, by simp⟩
  show interior ((fun x : E3 ↦ x 2) ⁻¹' Ici 0) = _
  rw [← h.preimage_interior_eq_interior_preimage (by fun_prop), interior_Ici]
  rfl

theorem isClosed_halfBall : IsClosed halfBall :=
  isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))

theorem frontier_halfBall :
    frontier halfBall = {x : E3 | ‖x‖ ≤ 1 ∧ 0 ≤ x 2 ∧ (‖x‖ = 1 ∨ x 2 = 0)} := by
  rw [isClosed_halfBall.frontier_eq, interior_halfBall]
  ext x
  simp only [halfBall, Set.mem_sdiff, mem_inter_iff, mem_closedBall_zero_iff, mem_ball_zero_iff,
    mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    exacts [⟨h1, h2, .inl (le_antisymm h1 h3)⟩, ⟨h1, h2, .inr (le_antisymm h3 h2)⟩]
  · rintro ⟨h1, h2, h3 | h3⟩
    exacts [⟨⟨h1, h2⟩, .inl h3.ge⟩, ⟨⟨h1, h2⟩, .inr h3.le⟩]

variable {X : Type*} [TopologicalSpace X]

/-- A planar set with a bicollared sphere which does not separate it goes into the half ball, with
a given disc of the sphere on the flat face. -/
theorem exists_halfBall_chart {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c) {A : Set X}
    (hA : IsPlanar A) (hmid : middle c ⊆ A) (hconn : IsPreconnected (A \ middle c)) {δ : ℂ → X}
    (hδ : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hδm : MapsTo δ (closedBall 0 1) (middle c)) :
    ∃ (W : Set X) (H : X → E3), IsOpen W ∧ A \ middle c ⊆ W ∧ Disjoint W (middle c) ∧
      ContinuousOn H (W ∪ middle c) ∧ InjOn H (W ∪ middle c) ∧
      MapsTo H W (interior halfBall) ∧ MapsTo H (middle c) (frontier halfBall) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, H (δ w) = face w := by
  classical
  obtain ⟨W, G, hW, hAW, hd, hGc, hGi, hGm, hGS, -⟩ := exists_ball_chart hc hA hmid hconn
  obtain ⟨φ, hφ⟩ := Canon.exists_homeomorph_closedBall_of_convex (C := halfBall)
    ((convex_closedBall _ _).inter (convex_halfSpace_ge (EuclideanSpace.proj (2 : Fin 3)).isLinear 0))
    isClosed_halfBall
    ⟨EuclideanSpace.single 2 (1 / 2 : ℝ), by
      rw [interior_halfBall]
      constructor <;> simp; norm_num⟩
    (isBounded_closedBall.subset inter_subset_left)
  have hface : ∀ w ∈ closedBall (0 : ℂ) 1, face w ∈ frontier halfBall := fun w hw ↦ by
    rw [frontier_halfBall]
    exact ⟨(norm_face w).trans_le (mem_closedBall_zero_iff.1 hw), (face_two w).ge,
      .inr (face_two w)⟩
  have : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let d : ℂ → S2 := fun w ↦
    if h : w ∈ closedBall (0 : ℂ) 1 then ⟨G (δ w), hGS.subset ⟨_, hδm h, rfl⟩⟩
    else Classical.arbitrary _
  let d' : ℂ → S2 := fun w ↦
    if h : w ∈ closedBall (0 : ℂ) 1 then
      ⟨φ ⟨face w, isClosed_halfBall.frontier_subset (hface w h)⟩,
        mem_sphere_zero_iff_norm.2 ((hφ _).2 (hface w h))⟩
    else Classical.arbitrary _
  have hd1 : ∀ w (h : w ∈ closedBall (0 : ℂ) 1), (d w : E3) = G (δ w) := fun w h ↦ by
    simp only [d, dif_pos h]
  have hd2 : ∀ w (h : w ∈ closedBall (0 : ℂ) 1),
      (d' w : E3) = φ ⟨face w, isClosed_halfBall.frontier_subset (hface w h)⟩ := fun w h ↦ by
    simp only [d', dif_pos h]
  have hdd : Canon.IsDiscMap d := by
    refine ⟨IsEmbedding.subtypeVal.continuousOn_iff.2 ?_, fun w hw v hv e ↦ ?_⟩
    · exact ((hGc.mono subset_union_right).comp hδ hδm).congr hd1
    · have h := congrArg Subtype.val e
      rw [hd1 w hw, hd1 v hv] at h
      exact hδi hw hv (hGi (Or.inr (hδm hw)) (Or.inr (hδm hv)) h)
  have hdd' : Canon.IsDiscMap d' := by
    refine ⟨IsEmbedding.subtypeVal.continuousOn_iff.2
      (continuousOn_iff_continuous_domRestrict.2 ?_), fun w hw v hv e ↦ ?_⟩
    · refine (continuous_subtype_val.comp (φ.continuous.comp ((continuous_face.comp
        continuous_subtype_val).subtype_mk fun w : closedBall (0 : ℂ) 1 ↦
          isClosed_halfBall.frontier_subset (hface w w.2)))).congr fun w ↦ (hd2 w w.2).symm
    · have h := congrArg Subtype.val e
      rw [hd2 w hw, hd2 v hv] at h
      exact injective_face (congrArg Subtype.val (φ.injective (Subtype.ext h)))
  obtain ⟨θ, hθ⟩ := exists_homeomorph_sphere_of_disc hdd hdd'
  let ψ : E3 → E3 := fun x ↦ if h : x ∈ closedBall (0 : E3) 1 then φ.symm ⟨x, h⟩ else 0
  have hψ : ∀ x (h : x ∈ closedBall (0 : E3) 1), ψ x = φ.symm ⟨x, h⟩ := fun x h ↦ dif_pos h
  have hψc : ContinuousOn ψ (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp φ.symm.continuous).congr fun x ↦ (hψ x x.2).symm)
  have hψi : InjOn ψ (closedBall 0 1) := fun x hx y hy e ↦ by
    rw [hψ x hx, hψ y hy] at e
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext e))
  have hψf : ∀ x (h : x ∈ closedBall (0 : E3) 1),
      ψ x ∈ halfBall ∧ (ψ x ∈ frontier halfBall ↔ ‖x‖ = 1) := fun x h ↦ by
    rw [hψ x h]
    refine ⟨(φ.symm _).2, (hφ _).symm.trans ?_⟩
    rw [φ.apply_symm_apply]
  let T := Canon.radialHomeomorph θ
  have hTG : MapsTo (T ∘ G) (W ∪ middle c) (closedBall 0 1) := fun x hx ↦ by
    rw [Function.comp_apply, mem_closedBall_zero_iff, Canon.norm_radialHomeomorph]
    rcases hx with hx | hx
    · exact (mem_ball_zero_iff.1 (hGm hx)).le
    · exact (mem_sphere_zero_iff_norm.1 (hGS.subset ⟨x, hx, rfl⟩)).le
  refine ⟨W, ψ ∘ T ∘ G, hW, hAW, hd, hψc.comp (T.continuous.comp_continuousOn hGc) hTG,
    hψi.comp (T.injective.comp_injOn hGi) hTG, fun x hx ↦ ?_, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hψf _ (hTG (Or.inl hx))
    have hne : ¬‖(T ∘ G) x‖ = 1 := by
      rw [Function.comp_apply, Canon.norm_radialHomeomorph]
      exact (mem_ball_zero_iff.1 (hGm hx)).ne
    exact by_contra fun hi ↦ hne (h2.1 ⟨subset_closure h1, hi⟩)
  · refine (hψf _ (hTG (Or.inr hx))).2.2 ?_
    rw [Function.comp_apply, Canon.norm_radialHomeomorph]
    exact mem_sphere_zero_iff_norm.1 (hGS.subset ⟨x, hx, rfl⟩)
  · show ψ (T (G (δ w))) = face w
    rw [← hd1 w hw, Canon.radialHomeomorph_coe, hθ w hw, hψ _ (sphere_subset_closedBall (d' w).2)]
    have h : (⟨(d' w : E3), sphere_subset_closedBall (d' w).2⟩ : closedBall (0 : E3) 1) =
        φ ⟨face w, isClosed_halfBall.frontier_subset (hface w hw)⟩ := Subtype.ext (hd2 w hw)
    rw [h, φ.symm_apply_apply]

/-- In a space with charts a continuous injective map of an open set into space is open. -/
theorem isOpen_image_of_chartedSpace [ChartedSpace E3 X] {U : Set X} (hU : IsOpen U) {F : X → E3}
    (hF : ContinuousOn F U) (hi : InjOn F U) : IsOpen (F '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set e := chartAt E3 x
  refine ⟨(F ∘ e.symm) '' (e '' (U ∩ e.source)), ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy.1, by rw [Function.comp_apply, e.left_inv hy.2]⟩
  · refine Canon.isOpen_image_of_continuousOn_injOn
      (e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right) ?_ ?_
    · refine hF.comp (e.continuousOn_symm.mono ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact e.map_source hy.2
      · rintro _ ⟨y, hy, rfl⟩
        rw [e.left_inv hy.2]
        exact hy.1
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
      simp only [Function.comp_apply, e.left_inv hy.2, e.left_inv hz.2] at h
      rw [hi hy.1 hz.1 h]
  · exact ⟨e x, ⟨x, ⟨hx, mem_chart_source E3 x⟩, rfl⟩,
      by rw [Function.comp_apply, e.left_inv (mem_chart_source E3 x)]⟩

/-- Two planar sets which meet in a disc of bicollared spheres of both, the rest of the spheres
having a collar outside them, have planar union. -/
theorem isPlanar_union_of_disc [T2Space X] [CompletelyNormalSpace X] [ChartedSpace E3 X]
    {cA cB c : S2 × Ioo (-1 : ℝ) 1 → X} (hcA : IsOpenEmbedding cA) (hcB : IsOpenEmbedding cB)
    (hc : IsOpenEmbedding c) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAp : IsPlanar A) (hBp : IsPlanar B) (hmA : middle cA ⊆ A) (hmB : middle cB ⊆ B)
    (hAc : IsPreconnected (A \ middle cA)) (hBc : IsPreconnected (B \ middle cB))
    {δ : ℂ → X} (hδ : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hAB : A ∩ B ⊆ δ '' closedBall 0 1)
    (hδA : MapsTo δ (closedBall 0 1) (middle cA)) (hδB : MapsTo δ (closedBall 0 1) (middle cB))
    (hmid : middle c = (middle cA ∪ middle cB) \ δ '' ball 0 1)
    (hin : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → c (v, s) ∈ A ∪ B)
    (hout : ∀ v (s : Ioo (-1 : ℝ) 1), 0 < (s : ℝ) → c (v, s) ∉ A ∪ B)
    {O : Set X} (hO : IsOpen O) (hδO : δ '' ball 0 1 ⊆ O) (hOAB : O ⊆ A ∪ B) :
    IsPlanar (A ∪ B) := by
  classical
  obtain ⟨W₁, H₁, hW₁, hAW, -, hc₁, hi₁, hm₁, hf₁, hδ₁⟩ :=
    exists_halfBall_chart hcA hAp hmA hAc hδ hδi hδA
  obtain ⟨W₂, H₂, hW₂, hBW, -, hc₂, hi₂, hm₂, hf₂, hδ₂⟩ :=
    exists_halfBall_chart hcB hBp hmB hBc (δ := fun w ↦ δ (-w))
      (hδ.comp continuous_neg.continuousOn fun w hw ↦ by simpa using hw)
      (hδi.comp neg_injective.injOn fun w hw ↦ by simpa using hw)
      fun w hw ↦ hδB (by simpa using hw)
  have hδ₂' : ∀ w ∈ closedBall (0 : ℂ) 1, -H₂ (δ w) = face w := fun w hw ↦ by
    have h := hδ₂ (-w) (by simpa using hw)
    rw [neg_neg, face_neg] at h
    rw [h, neg_neg]
  set D := δ '' closedBall 0 1
  set R₁ := middle cA
  set R₂ := middle cB
  have hD₁ : D ⊆ R₁ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hδA hw
  have hD₂ : D ⊆ R₂ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hδB hw
  have hmR : middle c ⊆ R₁ ∪ R₂ := fun x hx ↦ (hmid.subset hx).1
  have hR₁ : R₁ ⊆ D ∪ middle c := fun x hx ↦ by
    by_cases hxD : x ∈ δ '' ball 0 1
    · exact Or.inl (image_mono ball_subset_closedBall hxD)
    · exact Or.inr (hmid.symm.subset ⟨Or.inl hx, hxD⟩)
  have hR₂ : R₂ ⊆ D ∪ middle c := fun x hx ↦ by
    by_cases hxD : x ∈ δ '' ball 0 1
    · exact Or.inl (image_mono ball_subset_closedBall hxD)
    · exact Or.inr (hmid.symm.subset ⟨Or.inr hx, hxD⟩)
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO, hBO, hOd⟩ : SeparatedNhds (A \ R₁) (B \ R₂) := by
    refine separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal ?_ ?_)
    · exact disjoint_left.2 fun x hx hx' ↦
        hx'.2 (hD₂ (hAB ⟨closure_minimal sdiff_subset hA hx, hx'.1⟩))
    · exact disjoint_left.2 fun x hx hx' ↦
        hx.2 (hD₁ (hAB ⟨hx.1, closure_minimal sdiff_subset hB hx'⟩))
  -- the far half of a thin collar
  let C : Set X := c '' {p | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2}
  have hCc : IsClosed C := by
    have h : {p : S2 × Ioo (-1 : ℝ) 1 | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2} =
        univ ×ˢ (Subtype.val ⁻¹' Icc (0 : ℝ) (1 / 2)) := by
      ext p
      simp
    refine (IsCompact.image ?_ hc.continuous).isClosed
    rw [h]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2
      (show Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 from
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    exact isCompact_Icc
  have hmC : middle c ⊆ C := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hCA : ∀ x ∈ C, x ∈ A ∪ B → x ∈ middle c := by
    rintro _ ⟨⟨v, s⟩, hs, rfl⟩ hx
    rcases hs.1.lt_or_eq with h | h
    · exact absurd hx (hout v s h)
    · exact ⟨v, by rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = s from Subtype.ext h]⟩
  let P₁ := (W₁ ∩ O₁) \ (C ∪ R₂)
  let P₂ := (W₂ ∩ O₂) \ (C ∪ R₁)
  have hclR₁ : IsClosed R₁ := (isCompact_middle hcA.continuous).isClosed
  have hclR₂ : IsClosed R₂ := (isCompact_middle hcB.continuous).isClosed
  have hP₁ : IsOpen P₁ := (hW₁.inter hO₁).sdiff (hCc.union hclR₂)
  have hP₂ : IsOpen P₂ := (hW₂.inter hO₂).sdiff (hCc.union hclR₁)
  have hAP : A ⊆ P₁ ∪ R₁ := fun x hx ↦ by
    by_cases hxR : x ∈ R₁
    · exact Or.inr hxR
    refine Or.inl ⟨⟨hAW ⟨hx, hxR⟩, hAO ⟨hx, hxR⟩⟩, ?_⟩
    rintro (hxC | hx2)
    · rcases hmR (hCA x hxC (Or.inl hx)) with h | h
      · exact hxR h
      · exact hxR (hD₁ (hAB ⟨hx, hmB h⟩))
    · exact hxR (hD₁ (hAB ⟨hx, hmB hx2⟩))
  have hBP : B ⊆ P₂ ∪ R₂ := fun x hx ↦ by
    by_cases hxR : x ∈ R₂
    · exact Or.inr hxR
    refine Or.inl ⟨⟨hBW ⟨hx, hxR⟩, hBO ⟨hx, hxR⟩⟩, ?_⟩
    rintro (hxC | hx1)
    · rcases hmR (hCA x hxC (Or.inr hx)) with h | h
      · exact hxR (hD₂ (hAB ⟨hmA h, hx⟩))
      · exact hxR h
    · exact hxR (hD₂ (hAB ⟨hmA hx1, hx⟩))
  -- the three pieces
  let Q : Set X := c '' {p | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 / 2}
  have hQC : Q ⊆ C := image_mono fun p hp ↦ ⟨hp.1, hp.2.le⟩
  have : Nonempty (S2 × Ioo (-1 : ℝ) 1) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)⟩
  let e := hc.toOpenPartialHomeomorph c
  have hec : ∀ p, e.symm (c p) = p := fun p ↦ hc.toOpenPartialHomeomorph_left_inv
  let F₀ : X → E3 := (P₁ ∪ R₁).piecewise H₁ fun x ↦ -H₂ x
  have hF₁ : EqOn F₀ H₁ (P₁ ∪ R₁) := fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  have hover : (P₂ ∪ R₂) ∩ (P₁ ∪ R₁) ⊆ D := by
    rintro x ⟨hx2, hx1⟩
    rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
    · exact absurd hx2.1.2 (disjoint_left.1 hOd hx1.1.2)
    · exact absurd (Or.inr hx2) hx1.2
    · exact absurd (Or.inr hx1) hx2.2
    · exact hAB ⟨hmA hx1, hmB hx2⟩
  have hF₂ : EqOn F₀ (fun x ↦ -H₂ x) (P₂ ∪ R₂) := fun x hx ↦ by
    by_cases h1 : x ∈ P₁ ∪ R₁
    · obtain ⟨w, hw, rfl⟩ := hover ⟨hx, h1⟩
      simp only [hF₁ h1, hδ₁ w hw, hδ₂' w hw]
    · exact piecewise_eq_of_notMem _ _ _ h1
  -- where the middle of the collar goes
  have hn₀ : ∀ x ∈ middle c, ‖F₀ x‖ = 1 := fun x hx ↦ by
    have hcase : ∀ (H : X → E3) (R : Set X), InjOn H R → D ⊆ R → x ∈ R →
        H x ∈ frontier halfBall → (∀ w ∈ closedBall (0 : ℂ) 1, ∃ z ∈ closedBall (0 : ℂ) 1,
          ‖z‖ = ‖w‖ ∧ H (δ z) = face w) → ‖H x‖ = 1 := by
      intro H R hH hDR hxR hfx hz
      rw [frontier_halfBall] at hfx
      obtain ⟨h1, -, h | h⟩ := hfx
      · exact h
      obtain ⟨w, hw⟩ := exists_eq_face h
      have hw1 : ‖w‖ ≤ 1 := by rwa [← norm_face, hw]
      obtain ⟨z, hz1, hzn, hHz⟩ := hz w (mem_closedBall_zero_iff.2 hw1)
      have hxz : δ z = x := hH (hDR (mem_image_of_mem δ hz1)) hxR (hHz.trans hw)
      rw [← hw, norm_face, ← hzn]
      refine le_antisymm (mem_closedBall_zero_iff.1 hz1) (not_lt.1 fun hlt ↦ ?_)
      exact (hmid.subset hx).2 ⟨z, mem_ball_zero_iff.2 hlt, hxz⟩
    rcases hmR hx with h | h
    · rw [hF₁ (Or.inr h)]
      exact hcase H₁ R₁ (hi₁.mono subset_union_right) hD₁ h (hf₁ h)
        fun w hw ↦ ⟨w, hw, rfl, hδ₁ w hw⟩
    · rw [hF₂ (Or.inr h), norm_neg]
      exact hcase H₂ R₂ (hi₂.mono subset_union_right) hD₂ h (hf₂ h)
        fun w hw ↦ ⟨-w, by simpa using hw, norm_neg w, hδ₂ w hw⟩
  let out : X → E3 := fun x ↦
    (1 + ((e.symm x).2 : ℝ)) • F₀ (c ((e.symm x).1, ⟨0, by simp⟩))
  let F : X → E3 := (P₁ ∪ R₁ ∪ (P₂ ∪ R₂)).piecewise F₀ out
  have hG₁ : EqOn F H₁ (P₁ ∪ R₁) := fun x hx ↦
    (piecewise_eq_of_mem _ _ _ (mem_union_left _ hx)).trans (hF₁ hx)
  have hG₂ : EqOn F (fun x ↦ -H₂ x) (P₂ ∪ R₂) := fun x hx ↦
    (piecewise_eq_of_mem _ _ _ (mem_union_right _ hx)).trans (hF₂ hx)
  have hQR : ∀ x ∈ Q, x ∈ P₁ ∪ R₁ ∪ (P₂ ∪ R₂) → x ∈ middle c := fun x hxQ hx ↦ by
    have h : x ∈ R₁ ∪ R₂ := by
      rcases hx with (h | h) | (h | h)
      exacts [absurd (Or.inl (hQC hxQ)) h.2, Or.inl h, absurd (Or.inl (hQC hxQ)) h.2, Or.inr h]
    exact hCA x (hQC hxQ) (h.imp (fun h ↦ hmA h) fun h ↦ hmB h)
  have hG₃ : EqOn F out Q := fun x hx ↦ by
    by_cases h : x ∈ P₁ ∪ R₁ ∪ (P₂ ∪ R₂)
    · obtain ⟨v, rfl⟩ := hQR x hx h
      simp [F, piecewise_eq_of_mem _ _ _ h, out, hec]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hn₃ : ∀ p : S2 × Ioo (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) → ‖out (c p)‖ = 1 + p.2 := fun p hp ↦ by
    simp only [out, hec]
    rw [norm_smul, hn₀ _ (mem_range_self p.1), mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hcont₁ : ContinuousOn F (P₁ ∪ R₁) :=
    (hc₁.mono (union_subset_union_left _ fun x hx ↦ hx.1.1)).congr hG₁
  have hcont₂ : ContinuousOn F (P₂ ∪ R₂) :=
    (hc₂.mono (union_subset_union_left _ fun x hx ↦ hx.1.1)).neg.congr hG₂
  have hcont₀ : ContinuousOn F₀ (middle c) := by
    have h1 : ContinuousOn F₀ R₁ :=
      (hc₁.mono subset_union_right).congr (hF₁.mono subset_union_right)
    have h2 : ContinuousOn F₀ R₂ :=
      (hc₂.mono subset_union_right).neg.congr (hF₂.mono subset_union_right)
    exact (h1.union_of_isClosed h2 hclR₁ hclR₂).mono hmR
  have hcont₃ : ContinuousOn F Q := by
    have he : ContinuousOn e.symm (range c) := by
      have := e.continuousOn_symm
      rwa [show e.target = range c by simp [e]] at this
    refine ContinuousOn.congr ?_ hG₃
    refine ((continuousOn_const.add (continuous_subtype_val.comp_continuousOn
      (continuous_snd.comp_continuousOn he))).smul ?_).mono (image_subset_range _ _)
    refine hcont₀.comp (hc.continuous.comp_continuousOn
      ((continuous_fst.comp_continuousOn he).prodMk continuousOn_const)) fun x hx ↦ ?_
    exact mem_range_self (e.symm x).1
  -- the domain
  let V : Set X := c '' {p | |(p.2 : ℝ)| < 1 / 2}
  have hV : IsOpen V := hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  set U := P₁ ∪ P₂ ∪ V ∪ O
  have hUo : IsOpen U := ((hP₁.union hP₂).union hV).union hO
  have hUAB : U ⊆ (P₁ ∪ R₁) ∪ (P₂ ∪ R₂) ∪ Q := by
    have hAB' : A ∪ B ⊆ (P₁ ∪ R₁) ∪ (P₂ ∪ R₂) ∪ Q :=
      union_subset (fun x hx ↦ Or.inl (Or.inl (hAP hx))) fun x hx ↦ Or.inl (Or.inr (hBP hx))
    rintro x (((hx | hx) | hx) | hx)
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inr (Or.inl hx))
    · obtain ⟨⟨v, s⟩, hs, rfl⟩ := hx
      rcases le_or_gt (s : ℝ) 0 with h | h
      · exact hAB' (hin v s h)
      · exact Or.inr ⟨(v, s), ⟨h.le, (abs_lt.1 hs).2⟩, rfl⟩
    · exact hAB' (hOAB hx)
  have hABU : A ∪ B ⊆ U := by
    have hR : ∀ x ∈ R₁ ∪ R₂, x ∈ U := fun x hx ↦ by
      by_cases hxD : x ∈ δ '' ball 0 1
      · exact Or.inr (hδO hxD)
      · obtain ⟨v, rfl⟩ := hmid.symm.subset ⟨hx, hxD⟩
        exact Or.inl (Or.inr ⟨_, by simp, rfl⟩)
    rintro x (hx | hx)
    · exact (hAP hx).elim (fun h ↦ Or.inl (Or.inl (Or.inl h))) fun h ↦ hR x (Or.inl h)
    · exact (hBP hx).elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) fun h ↦ hR x (Or.inr h)
  have hVp : IsOpen (c '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 / 2}) := by
    have hp : Continuous fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ) := by fun_prop
    exact hc.isOpenMap _ ((isOpen_lt continuous_const hp).inter (isOpen_lt hp continuous_const))
  -- each piece is closed in the domain
  have hclQ : ∀ x ∈ U, x ∈ closure Q → x ∈ Q := fun x hx hxQ ↦ by
    obtain ⟨p, hp, rfl⟩ := closure_minimal hQC hCc hxQ
    refine ⟨p, ⟨hp.1, hp.2.lt_of_ne fun h ↦ ?_⟩, rfl⟩
    rcases hx with ((hx | hx) | hx) | hx
    · exact hx.2 (Or.inl ⟨p, hp, rfl⟩)
    · exact hx.2 (Or.inl ⟨p, hp, rfl⟩)
    · obtain ⟨q, hq, hqp⟩ := hx
      rw [hc.injective hqp] at hq
      linarith [(abs_lt.1 (show |(p.2 : ℝ)| < 1 / 2 from hq)).2]
    · exact hout p.1 p.2 (by linarith) (hOAB hx)
  have hcl : ∀ R R' P P' A' : Set X, IsClosed R → IsClosed A' → IsOpen P' → Disjoint P P' →
      Disjoint P (C ∪ R') → (∀ x ∈ R', x ∈ A' → x ∈ R) → R' ⊆ R ∪ middle c → middle c ⊆ R ∪ R' →
      (∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → c (v, s) ∉ A' → c (v, s) ∈ P' ∪ R') →
      U ⊆ P ∪ R ∪ (P' ∪ R') ∪ Q → ∀ x ∈ U, x ∈ closure (P ∪ R) → x ∈ P ∪ R := by
    intro R R' P P' A' hR hA' hP' hPP hPC hRA hR'm hmc hneg hcov x hx hxc
    by_contra hnot
    rw [mem_union, not_or] at hnot
    -- near such a point there is nothing of the piece
    have key : ∀ M : Set X, IsOpen M → x ∈ M → Disjoint M P → False := fun M hM hxM hMP ↦ by
      obtain ⟨y, ⟨hyM, hyR⟩, hy⟩ := mem_closure_iff.1 hxc _ (hM.sdiff hR) ⟨hxM, hnot.2⟩
      exact hy.elim (disjoint_left.1 hMP hyM) hyR
    have hside : x ∈ middle c → x ∈ R' → False := fun hm hxR' ↦ by
      refine key (V ∩ A'ᶜ) (hV.inter hA'.isOpen_compl) ⟨?_, fun h ↦ hnot.2 (hRA x hxR' h)⟩ ?_
      · obtain ⟨v, rfl⟩ := hm
        exact ⟨_, by simp, rfl⟩
      · rw [disjoint_left]
        rintro _ ⟨⟨⟨v', s⟩, hs, rfl⟩, hyA⟩ hy
        rcases le_or_gt 0 (s : ℝ) with hs0 | hs0
        · exact disjoint_left.1 hPC hy (Or.inl ⟨(v', s), ⟨hs0, (abs_lt.1 hs).2.le⟩, rfl⟩)
        · exact (hneg v' s hs0.le hyA).elim (disjoint_left.1 hPP hy)
            fun h ↦ disjoint_left.1 hPC hy (Or.inr h)
    rcases hcov hx with (h | h) | h
    · exact h.elim hnot.1 hnot.2
    · rcases h with h | h
      · exact key P' hP' h hPP.symm
      · exact hside ((hR'm h).resolve_left hnot.2) h
    · obtain ⟨⟨v, s⟩, hs, rfl⟩ := h
      rcases hs.1.lt_or_eq with h0 | h0
      · refine key (c '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 / 2}) hVp
          ⟨(v, s), ⟨h0, hs.2⟩, rfl⟩ (hPC.symm.mono_left ?_)
        refine Subset.trans (image_mono ?_) subset_union_left
        exact fun p hp ↦ ⟨hp.1.le, hp.2.le⟩
      · have hm : c (v, s) ∈ middle c :=
          ⟨v, by rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = s from Subtype.ext h0]⟩
        exact hside hm ((hmc hm).resolve_left hnot.2)
  have hd₁ : Disjoint P₁ P₂ := hOd.mono (fun y hy ↦ hy.1.2) fun y hy ↦ hy.1.2
  have hclP₁ : ∀ x ∈ U, x ∈ closure (P₁ ∪ R₁) → x ∈ P₁ ∪ R₁ :=
    hcl R₁ R₂ P₁ P₂ A hclR₁ hA hP₂ hd₁ disjoint_sdiff_left
      (fun x hx hxA ↦ hD₁ (hAB ⟨hxA, hmB hx⟩)) (hR₂.trans (union_subset_union_left _ hD₁)) hmR
      (fun v s hs hn ↦ hBP ((hin v s hs).resolve_left hn)) hUAB
  have hclP₂ : ∀ x ∈ U, x ∈ closure (P₂ ∪ R₂) → x ∈ P₂ ∪ R₂ :=
    hcl R₂ R₁ P₂ P₁ B hclR₂ hB hP₁ hd₁.symm disjoint_sdiff_left
      (fun x hx hxB ↦ hD₂ (hAB ⟨hmA hx, hxB⟩)) (hR₁.trans (union_subset_union_left _ hD₂))
      (hmR.trans_eq (union_comm _ _)) (fun v s hs hn ↦ hAP ((hin v s hs).resolve_right hn))
      (hUAB.trans_eq (by rw [union_comm (P₁ ∪ R₁) (P₂ ∪ R₂)]))
  have hpiece : ∀ T : Set X, ContinuousOn F T → (∀ x ∈ U, x ∈ closure T → x ∈ T) →
      ∀ x ∈ U, ContinuousWithinAt F T x := fun T hT hcl x hx ↦ by
    by_cases hxT : x ∈ closure T
    · exact hT x (hcl x hx hxT)
    · exact continuousWithinAt_of_notMem_closure hxT
  have hFc : ContinuousOn F U := fun x hx ↦
    (((hpiece _ hcont₁ hclP₁ x hx).union (hpiece _ hcont₂ hclP₂ x hx)).union
      (hpiece _ hcont₃ hclQ x hx)).mono hUAB
  -- where the pieces go
  have hv₁ : ∀ x ∈ P₁, ‖F x‖ < 1 ∧ 0 < F x 2 := fun x hx ↦ by
    rw [hG₁ (Or.inl hx)]
    have h := hm₁ hx.1.1
    rw [interior_halfBall] at h
    exact ⟨mem_ball_zero_iff.1 h.1, h.2⟩
  have hv₂ : ∀ x ∈ P₂, ‖F x‖ < 1 ∧ F x 2 < 0 := fun x hx ↦ by
    rw [hG₂ (Or.inl hx)]
    have h := hm₂ hx.1.1
    rw [interior_halfBall] at h
    exact ⟨by simpa using mem_ball_zero_iff.1 h.1, by simpa using h.2⟩
  have hw₁ : ∀ x ∈ R₁, ‖F x‖ ≤ 1 ∧ 0 ≤ F x 2 ∧ (‖F x‖ = 1 ∨ F x 2 = 0) := fun x hx ↦ by
    rw [hG₁ (Or.inr hx)]
    exact frontier_halfBall.subset (hf₁ hx)
  have hw₂ : ∀ x ∈ R₂, ‖F x‖ ≤ 1 ∧ F x 2 ≤ 0 ∧ (‖F x‖ = 1 ∨ F x 2 = 0) := fun x hx ↦ by
    rw [hG₂ (Or.inr hx)]
    obtain ⟨h1, h2, h3⟩ := frontier_halfBall.subset (hf₂ hx)
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  have hinj₁ : InjOn F (P₁ ∪ R₁) :=
    (hi₁.mono (union_subset_union_left _ fun x hx ↦ hx.1.1)).congr hG₁.symm
  have hinj₂ : InjOn F (P₂ ∪ R₂) :=
    ((neg_injective.comp_injOn hi₂).mono (union_subset_union_left _ fun x hx ↦ hx.1.1)).congr
      hG₂.symm
  have h12 : ∀ x ∈ P₁ ∪ R₁, ∀ y ∈ P₂ ∪ R₂, F x = F y → x = y := by
    intro x hx y hy hxy
    have hz : F x 2 = 0 := by
      have h1 : 0 ≤ F x 2 := hx.elim (fun h ↦ (hv₁ x h).2.le) fun h ↦ (hw₁ x h).2.1
      have h2 : F y 2 ≤ 0 := hy.elim (fun h ↦ (hv₂ y h).2.le) fun h ↦ (hw₂ y h).2.1
      rw [← hxy] at h2
      exact le_antisymm h2 h1
    have hxR : x ∈ R₁ := hx.resolve_left fun h ↦ (hv₁ x h).2.ne' hz
    obtain ⟨w, hw⟩ := exists_eq_face hz
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← norm_face, hw]
      exact (hw₁ x hxR).1
    have hDw : δ w ∈ D := mem_image_of_mem δ hw1
    have hA' : x = δ w := hinj₁ hx (Or.inr (hD₁ hDw)) (by
      rw [hG₁ (Or.inr (hD₁ hDw)), hδ₁ w hw1, hw])
    have hB' : y = δ w := hinj₂ hy (Or.inr (hD₂ hDw)) (by
      rw [hG₂ (Or.inr (hD₂ hDw)), ← hxy]
      exact ((hδ₂' w hw1).trans hw).symm)
    rw [hA', hB']
  have hinj₀ : InjOn F (P₁ ∪ R₁ ∪ (P₂ ∪ R₂)) := by
    rintro x (hx | hx) y (hy | hy) hxy
    exacts [hinj₁ hx hy hxy, h12 x hx y hy hxy, (h12 y hy x hx hxy.symm).symm, hinj₂ hx hy hxy]
  have h03 : ∀ x ∈ P₁ ∪ R₁ ∪ (P₂ ∪ R₂), ∀ y ∈ Q, F x = F y → x = y := by
    intro x hx y hy hxy
    have hle : ‖F x‖ ≤ 1 := by
      rcases hx with (h | h) | (h | h)
      exacts [(hv₁ x h).1.le, (hw₁ x h).1, (hv₂ x h).1.le, (hw₂ x h).1]
    obtain ⟨⟨v, s⟩, hs, rfl⟩ := hy
    have hn := hn₃ (v, s) hs.1
    rw [← hG₃ ⟨(v, s), hs, rfl⟩, ← hxy] at hn
    have hs0 : (s : ℝ) = 0 := by linarith [hs.1]
    have hm : c (v, s) ∈ middle c :=
      ⟨v, by rw [show s = ⟨0, by simp⟩ from Subtype.ext hs0]⟩
    exact hinj₀ hx ((hmR hm).elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr (Or.inr h)) hxy
  have hinj₃ : InjOn F Q := by
    rintro _ ⟨⟨v, s⟩, hs, rfl⟩ _ ⟨⟨v', s'⟩, hs', rfl⟩ hxy
    rw [hG₃ ⟨(v, s), hs, rfl⟩, hG₃ ⟨(v', s'), hs', rfl⟩] at hxy
    have hn := hn₃ (v, s) hs.1
    rw [hxy, hn₃ (v', s') hs'.1] at hn
    obtain rfl : s' = s := Subtype.ext (by linarith)
    simp only [out, hec] at hxy
    have h0 := smul_right_injective E3 (show (1 + (s' : ℝ)) ≠ 0 by linarith [hs'.1]) hxy
    have hR : ∀ w, c (w, ⟨0, by simp⟩) ∈ P₁ ∪ R₁ ∪ (P₂ ∪ R₂) := fun w ↦
      (hmR (mem_range_self w)).elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr (Or.inr h)
    have h2 := hinj₀ (hR v) (hR v') (by
      simpa only [F, piecewise_eq_of_mem _ _ _ (hR v), piecewise_eq_of_mem _ _ _ (hR v')] using h0)
    rw [(Prod.mk.inj (hc.injective h2)).1]
  have hFi : InjOn F U := by
    intro x hx y hy hxy
    rcases hUAB hx with h | h <;> rcases hUAB hy with h' | h'
    exacts [hinj₀ h h' hxy, h03 x h y h' hxy, (h03 y h' x h hxy.symm).symm, hinj₃ h h' hxy]
  exact ⟨U, hUo, hABU, F, isOpenEmbedding_domRestrict hUo hFc hFi fun V' hV' hVo ↦
    isOpen_image_of_chartedSpace hVo (hFc.mono hV') (hFi.mono hV')⟩

end KneserMilnor

end
