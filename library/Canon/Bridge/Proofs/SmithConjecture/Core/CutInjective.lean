/-
The level of a collar of an exposed component is injective off the axis.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutRetract
import Canon.Bridge.Proofs.SmithConjecture.Core.LoopKernel
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior

/-!
# A cut keeps injectivity off the axis

A closed curve on the collar level of an exposed component, null-homotopic off the axis, is pushed
off the band of the disc into the band of the surface.  There it becomes a curve of the surface,
so it is null-homotopic on the surface.  The retraction onto the component carries that homotopy
to one of the curve pushed down the collar, and pushing that homotopy off the boundary brings it
back to the level.

## Main results

* `Canon.IsBoundaryPart.nullhomotopic_level`: curves of a collar level and of the boundary.
* `SmithConjecture.IsCutData.exists_widths_isInjectiveOffAxis`: injectivity after a cut.
-/

open Set Function Topology Geometry
open scoped Classical unitInterval

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A moving curve in a set gives a homotopy of its ends in that set. -/
theorem homotopic_of_track {X : Type*} [TopologicalSpace X] {A : Set E} {f f' : C(X, A)}
    (F : I × X → E) (hF : Continuous F) (hA : ∀ p, F p ∈ A) (h0 : ∀ x, F (0, x) = f x)
    (h1 : ∀ x, F (1, x) = f' x) : f.Homotopic f' :=
  ⟨{ toFun := fun p ↦ ⟨F p, hA p⟩
     continuous_toFun := hF.subtype_mk _
     map_zero_left := fun x ↦ Subtype.ext (h0 x)
     map_one_left := fun x ↦ Subtype.ext (h1 x) }⟩

/-- The space of a polyhedral manifold is a topological manifold with boundary. -/
theorem IsPLManifoldSet.isTopologicalManifoldWithBoundary [FiniteDimensional ℝ E] {n : ℕ}
    [NeZero n] {X : Set E} (hX : IsPLManifoldSet n X) : IsTopologicalManifoldWithBoundary n X where
  t2Space := inferInstance
  secondCountable :=
    haveI := FiniteDimensional.proper_real E
    inferInstance
  exists_chart x := by
    obtain ⟨U, f, hf, hxU⟩ := hX x.1 x.2
    obtain ⟨e, hes, -⟩ := hf.exists_halfSpace_chart x
    exact ⟨e, hes ▸ hxU⟩

namespace IsBoundaryPart

variable [FiniteDimensional ℝ E] {L : SimplicialComplex ℝ E} {B : Set E} (h : IsBoundaryPart L B)
include h

/-- Along a connected set below one half the mean stays in one component. -/
theorem towardPart_mem_component {A : Set E} (hA : IsPreconnected A)
    (hsub : ∀ y ∈ A, y ∈ L.space ∧ vertexMap L (offPartValue B) y < 1 / 2) {x b : E} (hx : x ∈ A)
    (hxb : towardPart L B x ∈ connectedComponentIn B b) {y : E} (hy : y ∈ A) :
    towardPart L B y ∈ connectedComponentIn B b := by
  rw [connectedComponentIn_eq hxb]
  exact (hA.image _ (h.continuousOn_towardPart.mono hsub)).subset_connectedComponentIn
    (mem_image_of_mem _ hx)
    (image_subset_iff.2 fun z hz ↦ (h.towardPart_spec (hsub z hz).1 (hsub z hz).2).1)
    (mem_image_of_mem _ hy)

/-- A closed curve of the collar level over a component is null-homotopic there as soon as its
projection is null-homotopic in the component. -/
theorem nullhomotopic_level {b : E} (hbo : ∃ U, IsOpen U ∧ connectedComponentIn B b = U ∩ B)
    {γ : C(Circle, E)}
    (hγ : ∀ z, γ z ∈ {y | y ∈ L.space ∧ vertexMap L (offPartValue B) y = 0 ∧
      towardPart L B y ∈ connectedComponentIn B b})
    {δ : C(Circle, ↥(connectedComponentIn B b))} (hδ : ∀ z, (δ z : E) = towardPart L B (γ z))
    (hnull : δ.Nullhomotopic) :
    (⟨fun z ↦ ⟨γ z, hγ z⟩, γ.continuous.subtype_mk _⟩ : C(Circle,
      ↥{y | y ∈ L.space ∧ vertexMap L (offPartValue B) y = 0 ∧
        towardPart L B y ∈ connectedComponentIn B b})).Nullhomotopic := by
  set k := vertexMap L (offPartValue B)
  set π := towardPart L B
  set S := {y | y ∈ L.space ∧ k y = 0 ∧ π y ∈ (connectedComponentIn B b)}
  set V := {y | y ∈ L.space ∧ k y < 1 / 2 ∧ π y ∈ (connectedComponentIn B b)}
  set V₀ := {y | y ∈ L.space ∧ |k y| < 1 / 2 ∧ π y ∈ (connectedComponentIn B b)}
  have hk : ContinuousOn k L.space := (isPiecewiseAffineOn_vertexMap h.finite _).1
  have hCB : (connectedComponentIn B b) ⊆ B := connectedComponentIn_subset _ _
  have hkB : ∀ y ∈ B, k y = -(1 / 2) := fun y hy ↦ (h.vertexMap_eq_iff (h.subset hy).1).2 hy
  -- down the collar
  have hγlt : ∀ z, k (γ z) < 1 / 2 := fun z ↦ by rw [(hγ z).2.1]; norm_num
  let γV : C(Circle, ↥V) :=
    ⟨fun z ↦ ⟨γ z, (hγ z).1, hγlt z, (hγ z).2.2⟩, γ.continuous.subtype_mk _⟩
  have hCV : connectedComponentIn B b ⊆ V := fun y hy ↦ ⟨(h.subset (hCB hy)).1,
    by rw [hkB y (hCB hy)]; norm_num, by
    show π y ∈ (connectedComponentIn B b)
    rwa [show π y = y from h.towardPart_eq_self (hCB hy)]⟩
  let i : C(↥(connectedComponentIn B b), ↥V) := ⟨Set.inclusion hCV, continuous_inclusion hCV⟩
  have hdown : γV.Homotopic (i.comp δ) := by
    refine homotopic_of_track (fun p ↦ (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • (δ p.2 : E))
      (by fun_prop) (fun p ↦ ?_) (fun z ↦ by simp [γV]) fun z ↦ by simp [i]
    have hspec := h.towardPart_spec (hγ p.2).1 (hγlt p.2)
    have hseg : ∀ y ∈ segment ℝ (π (γ p.2)) (γ p.2), y ∈ L.space ∧ k y < 1 / 2 := fun y hy ↦
      ⟨(hspec.2 y hy).1, (hspec.2 y hy).2.trans_lt (hγlt p.2)⟩
    have hmem : (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • (δ p.2 : E) ∈
        segment ℝ (π (γ p.2)) (γ p.2) :=
      ⟨p.1, 1 - p.1, p.1.2.1, by linarith [p.1.2.2], by ring, by rw [hδ, add_comm]⟩
    exact ⟨(hseg _ hmem).1, (hseg _ hmem).2, h.towardPart_mem_component
      (convex_segment _ _).isPreconnected hseg (right_mem_segment ℝ _ _) (hγ p.2).2.2 hmem⟩
  obtain ⟨y, hy⟩ := hnull.comp_right i
  obtain ⟨F⟩ := hdown.trans hy
  -- the manifold, and the open set around the level
  have hM := h.manifold.isTopologicalManifoldWithBoundary
  have hVo : IsOpen ((Subtype.val : L.space → E) ⁻¹' V) := by
    obtain ⟨U, hU, hCU⟩ := hbo
    have hlt : IsOpen {x : L.space | k x.1 < 1 / 2} :=
      isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.1 hk)
    have hπc : ContinuousOn (fun x : L.space ↦ π x.1) {x | k x.1 < 1 / 2} :=
      h.continuousOn_towardPart.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨x.2, hx⟩
    convert hπc.isOpen_inter_preimage hlt hU using 1
    ext x
    exact ⟨fun hx ↦ ⟨hx.2.1, (hCU.subset hx.2.2).1⟩, fun hx ↦ ⟨x.2, hx.1,
      hCU.superset ⟨hx.2, (h.towardPart_spec x.2 hx.1).1⟩⟩⟩
  let f : I × Circle → L.space := fun p ↦ ⟨(F p).1, (F p).2.1⟩
  have hf : Continuous f := (continuous_subtype_val.comp F.continuous).subtype_mk _
  obtain ⟨Φ, hΦ0, hΦV, hΦi, hΦ1⟩ := hM.exists_push_into_interior hVo (isCompact_range hf)
    (range_subset_iff.2 fun p ↦ (F p).2)
  have hint : ∀ x : L.space, x.1 ∈ V → x ∈ manifoldInterior 3 L.space → x.1 ∈ V₀ := by
    intro x hxV hxi
    refine ⟨x.2, abs_lt.2 ⟨lt_of_le_of_ne ?_ fun e ↦ ?_, hxV.2.1⟩, hxV.2.2⟩
    · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L x.2
      exact (vertexMap_offPartValue_spec hs hxs).2.2.1
    · exact (mem_plBoundary_iff_mem_manifoldBoundary h.manifold x).1
        (h.subset ((h.vertexMap_eq_iff x.2).1 e.symm)) hxi
  have hγi : ∀ z, (⟨γ z, (hγ z).1⟩ : L.space) ∈ manifoldInterior 3 L.space := fun z ↦ by
    by_contra hn
    have hb := h.mem_of_lt ((mem_plBoundary_iff_mem_manifoldBoundary h.manifold _).2 hn) (hγlt z)
    have := hkB _ hb
    rw [(hγ z).2.1] at this
    norm_num at this
  -- push the homotopy off the boundary
  have hV₀1 : ∀ p, (Φ (1, f p)).1 ∈ V₀ := fun p ↦
    hint _ (hΦV 1 (f p) (F p).2) (hΦ1 _ (mem_range_self p))
  let γ₀ : C(Circle, ↥V₀) := ⟨fun z ↦ ⟨γ z, (hγ z).1, by rw [(hγ z).2.1]; norm_num, (hγ z).2.2⟩,
    γ.continuous.subtype_mk _⟩
  let γ₁ : C(Circle, ↥V₀) := ⟨fun z ↦ ⟨_, hV₀1 (0, z)⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩
  have hstart : γ₀.Homotopic γ₁ := by
    have hf0 : ∀ z, f (0, z) = (⟨γ z, (hγ z).1⟩ : L.space) := fun z ↦
      Subtype.ext (congrArg Subtype.val (F.apply_zero z) :)
    refine homotopic_of_track (fun p ↦ (Φ (p.1, f (0, p.2))).1) (by fun_prop)
      (fun p ↦ hint _ (hΦV p.1 (f (0, p.2)) (F _).2) (hΦi p.1 _ ?_))
      (fun z ↦ by rw [hΦ0, hf0]; rfl) fun z ↦ rfl
    rw [hf0]
    exact hγi p.2
  have hend : γ₁.Homotopic (ContinuousMap.const _ ⟨_, hV₀1 (1, 1)⟩) := by
    refine homotopic_of_track (fun p ↦ (Φ (1, f p)).1) (by fun_prop) hV₀1 (fun z ↦ rfl) fun z ↦ ?_
    have hf1 : f (1, z) = f (1, 1) := Subtype.ext <| (congrArg Subtype.val
      ((F.apply_one z).trans (F.apply_one 1).symm) :)
    show (Φ (1, f (1, z))).1 = (Φ (1, f (1, 1))).1
    rw [hf1]
  -- slide to the level
  have hP : ∀ s ∈ L.faces, ∀ v ∈ s, (1 / 2 : ℝ) ≤ |offPartValue B v| := fun s _ v _ ↦ by
    simp only [offPartValue]
    split_ifs <;> norm_num
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  have hR : ∀ y : ↥V₀, levelFlow L (offPartValue B) y.1 0 ∈ S := by
    intro y
    refine ⟨levelFlow_mem hP y.2.1 y.2.2.1 h0, (levelFlow_spec hP y.2.1 y.2.2.1 h0).2.1, ?_⟩
    let tr := (fun u : ℝ ↦ levelFlow L (offPartValue B) y.1 u) '' Ioo (-(1 / 2)) (1 / 2)
    have htr : IsPreconnected tr := isPreconnected_Ioo.image _
      ((continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).continuousOn)
    refine h.towardPart_mem_component htr ?_ ⟨_, abs_lt.1 y.2.2.1, levelFlow_self⟩ y.2.2.2
      ⟨0, abs_lt.1 h0, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨levelFlow_mem hP y.2.1 y.2.2.1 (abs_lt.2 hu), ?_⟩
    rw [(levelFlow_spec hP y.2.1 y.2.2.1 (abs_lt.2 hu)).2.1]
    exact hu.2
  let R : C(↥V₀, ↥S) := ⟨fun y ↦ ⟨_, hR y⟩, Continuous.subtype_mk
    ((continuousOn_levelFlow hP h.finite).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun y ↦ ⟨⟨y.2.1, y.2.2.1⟩, trivial⟩) _⟩
  have hnull₀ : γ₀.Nullhomotopic := ⟨_, hstart.trans hend⟩
  convert hnull₀.comp_right R using 1
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  show γ z = levelFlow L (offPartValue B) (γ z) 0
  rw [← (hγ z).2.1, levelFlow_self]

end IsBoundaryPart

end Canon

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}
  {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ} {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}

/-- **A cut keeps injectivity off the axis.** With narrow enough bands the collar level over a
component of the exposed surface is injective off the axis. -/
theorem IsCutData.exists_widths_isInjectiveOffAxis
    (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
    (hinj : IsInjectiveOffAxis K.space g S) :
    ∃ r₁ r₃, r < r₁ ∧ r₁ < η ∧ r₂ < r₃ ∧ r₃ < η₂ ∧
      ∀ (K₄ L₄ : SimplicialComplex ℝ E), IsPeriodicPolyhedron K₄ g p → K₄.space = K.space →
        L₄.faces ⊆ K₄.faces → L₄.space = outerPart L₂ h η₂ r₂ (j '' plBall 2) →
        IsBoundaryPart L₄ (cutSurface K P S η t L₂ h j η₂ r₂) →
        (∀ y ∈ L₄.space,
          vertexMap L₄ (offPartValue (cutSurface K P S η t L₂ h j η₂ r₂)) y < 1 / 2 →
            (y ∈ closedBand K P η r₁ S ∧ |vertexMap K P y - t| ≤ r₁ - r) ∨
              y ∈ closedBand L₂ h η₂ r₃ (j '' plBall 2)) →
        ∀ b ∈ cutSurface K P S η t L₂ h j η₂ r₂,
          (∃ U, IsOpen U ∧ connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b =
            U ∩ cutSurface K P S η t L₂ h j η₂ r₂) →
          IsInjectiveOffAxis K.space g {y | y ∈ L₄.space ∧
            vertexMap L₄ (offPartValue (cutSurface K P S η t L₂ h j η₂ r₂)) y = 0 ∧
            towardPart L₄ (cutSurface K P S η t L₂ h j η₂ r₂) y ∈
              connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b} := by
  obtain ⟨r₃, δ₂, π, hr₃, hr₃η, hδ₂, hδ₂r, hδη, hπ, hπm, hπid⟩ := hC.exists_near_retraction
  obtain ⟨δ, hδ, hδle, H, hH, hHspec⟩ := hC.exists_push hr₃η hδ₂ hδη
  refine ⟨r + δ, r₃, by linarith, by linarith, hr₃, hr₃η, ?_⟩
  intro K₄ L₄ _ _ _ hs₄ hB hlow b hb hbo
  obtain ⟨G, hG, hGm, hGid⟩ := hC.exists_component_retraction hr₃ hr₃η hδη hπ hπm hπid hb hbo
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set C := connectedComponentIn Z b
  set U := sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ (j '' plBall 2)
  set U₁ := sideBand K P η t δ S L₂.space ∪ closedBand L₂ h η₂ r₃ (j '' plBall 2)
  set A := axis K.space g
  have hU₁U : U₁ ⊆ U := union_subset_union_left _ fun y hy ↦ ⟨hy.1, hy.2.1, hy.2.2.trans hδle⟩
  have hUK : U ⊆ K.space := fun y hy ↦
    hC.space_subset (hy.elim (fun h' ↦ h'.1) fun h' ↦ h'.1.1)
  have hL₄ : L₄.space ⊆ L₂.space := fun y hy ↦ (hs₄.subset hy).1
  have hnear : ∀ y ∈ L₄.space, vertexMap L₄ (offPartValue Z) y < 1 / 2 → y ∈ U₁ := fun y hy hk ↦
    (hlow y hy hk).imp (fun h' ↦ ⟨hL₄ hy, h'.1.1, by linarith [h'.2]⟩) id
  refine isInjectiveOffAxis_of_forall_nullhomotopic (fun y hy ↦ hC.space_subset (hL₄ hy.1)) ?_
  intro γ hγ hnull
  have hγlt : ∀ z, vertexMap L₄ (offPartValue Z) (γ z) < 1 / 2 := fun z ↦ by
    rw [(hγ z).1.2.1]
    norm_num
  have hγU₁ : ∀ z, γ z ∈ U₁ \ A := fun z ↦ ⟨hnear _ (hγ z).1.1 (hγlt z), (hγ z).2⟩
  -- the track into the band of the surface
  have hHc : Continuous fun p : I × Circle ↦ H ((p.1 : ℝ), γ p.2) :=
    hH.comp_continuous (by fun_prop) fun p ↦ ⟨p.1.2, hγU₁ p.2⟩
  have hHU : ∀ p : I × Circle, H ((p.1 : ℝ), γ p.2) ∈ U \ A := fun p ↦
    (hHspec _ (hγU₁ p.2)).2.2 _ p.1.2
  let γ₁ : C(Circle, E) := ⟨fun z ↦ H (((1 : I) : ℝ), γ z),
    hHc.comp (Continuous.prodMk_right (1 : I))⟩
  have hγ₁ : ∀ z, γ₁ z ∈ sideBand K P η t δ₂ S L₂.space \ A := fun z ↦ by
    simpa [γ₁] using (hHspec _ (hγU₁ z)).2.1
  set k := vertexMap K P
  have hfin := hC.surface.polyhedron.finite
  have hη0 : |(0 : ℝ)| < η := by simpa using hC.eta_pos
  have hkc : Continuous fun z ↦ k (γ₁ z) := (isPiecewiseAffineOn_vertexMap hfin P).1.comp_continuous
    γ₁.continuous fun z ↦ (hγ₁ z).1.2.1.1
  have hflow : ∀ v : I × Circle → ℝ, Continuous v →
      Continuous fun p : I × Circle ↦ levelFlow K P (γ₁ p.2) (v p) := fun v hv ↦
    (continuousOn_levelFlow hC.le_abs hfin).comp_continuous
      ((γ₁.continuous.comp continuous_snd).prodMk hv) fun p ↦
      ⟨⟨(hγ₁ p.2).1.2.1.1, (hγ₁ p.2).1.2.1.2.1⟩, trivial⟩
  let γ₀ : C(Circle, E) := ⟨fun z ↦ levelFlow K P (γ₁ z) 0,
    (hflow (fun _ ↦ 0) continuous_const).comp (Continuous.prodMk_right (1 : I))⟩
  have hγ₀ : ∀ z, γ₀ z ∈ S \ A := fun z ↦ ⟨(hγ₁ z).1.2.1.2.2, fun ha ↦ (hγ₁ z).2
    ⟨(hγ₁ z).1.2.1.1, (hC.surface.polyhedron.apply_levelFlow_eq_iff Subset.rfl hC.le_abs
      (hγ₁ z).1.2.1.1 (hγ₁ z).1.2.1.2.1 hη0).1 ha.2⟩⟩
  -- in the space off the axis the curve is homotopic to one of the surface
  have hSK : S ⊆ K.space := fun y hy ↦ (hC.mem_level hy).1
  have hnull₀ : (⟨fun z ↦ ⟨γ₀ z, hSK (hγ₀ z).1, (hγ₀ z).2⟩, γ₀.continuous.subtype_mk _⟩ :
      C(Circle, ↥(K.space \ A))).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    let γ₁' : C(Circle, ↥(K.space \ A)) :=
      ⟨fun z ↦ ⟨γ₁ z, (hγ₁ z).1.2.1.1, (hγ₁ z).2⟩, γ₁.continuous.subtype_mk _⟩
    refine ⟨y, (ContinuousMap.Homotopic.trans (g := γ₁') (.symm ?_) (.symm ?_)).trans hy⟩
    · let v : I × Circle → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * k (γ₁ p.2)
      have hv : ∀ p, |v p| < η := fun p ↦ by
        rw [abs_mul, abs_of_nonneg (by linarith [p.1.2.2] : (0 : ℝ) ≤ 1 - p.1)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [p.1.2.1])).trans_lt
          (hγ₁ p.2).1.2.1.2.1
      refine homotopic_of_track (fun p ↦ levelFlow K P (γ₁ p.2) (v p))
        (hflow v ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hkc.comp continuous_snd))) (fun p ↦ ?_) (fun z ↦ ?_) fun z ↦ ?_
      · have hK := (hγ₁ p.2).1.2.1
        exact ⟨levelFlow_mem hC.le_abs hK.1 hK.2.1 (hv p), fun ha ↦ (hγ₁ p.2).2 ⟨hK.1,
          (hC.surface.polyhedron.apply_levelFlow_eq_iff Subset.rfl hC.le_abs hK.1 hK.2.1
            (hv p)).1 ha.2⟩⟩
      · simp [v, γ₁', levelFlow_self, k]
      · simp [v, γ₀]
    · exact homotopic_of_track (fun p ↦ H ((p.1 : ℝ), γ p.2)) hHc
        (fun p ↦ ⟨hUK (hHU p).1, (hHU p).2⟩) (fun z ↦ by simpa using (hHspec _ (hγU₁ z)).1)
        fun z ↦ rfl
  have hS₀ := hinj.nullhomotopic hSK hγ₀ hnull₀
  -- so the retracted curve is null-homotopic in the component
  have hsame : ∀ y ∈ sideBand K P η t δ₂ S L₂.space, ∀ u ∈ Icc (0 : ℝ) 1,
      levelFlow K P y ((1 - u) * k y + u * t) ∈ sideBand K P η t δ₂ S L₂.space := by
    intro y hy u hu
    set v := (1 - u) * k y + u * t
    have hyK := hy.2.1
    have hky : r ≤ |k y| :=
      not_lt.1 fun hlt ↦ (hC.space_eq.subset hy.1).2 ⟨hyK, hlt⟩
    have hvt : |v - t| ≤ δ₂ := by
      rw [show v - t = (1 - u) * (k y - t) by simp only [v]; ring, abs_mul,
        abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans hy.2.2
    have hvη : |v| < η := by
      linarith [abs_sub_abs_le_abs_sub v t, hC.abs_side]
    have hvr : r ≤ |v| := by
      have hd : -δ₂ ≤ k y - t ∧ k y - t ≤ δ₂ := abs_le.1 hy.2.2
      rcases hC.side with ht | ht
      · have hk0 : r ≤ k y := by
          rcases abs_cases (k y) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [hd.1, ht, hky, hδ₂r]
        refine le_trans ?_ (le_abs_self v)
        simp only [v, ht]
        nlinarith [mul_le_mul_of_nonneg_left hk0 (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      · have hk0 : k y ≤ -r := by
          rcases abs_cases (k y) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [hd.2, ht, hky, hδ₂r]
        refine le_trans ?_ (neg_le_abs v)
        simp only [v, ht]
        nlinarith [mul_le_mul_of_nonneg_left hk0 (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
    obtain ⟨hband, hkv⟩ := levelFlow_mem_band hC.le_abs hyK hvη
    refine ⟨hC.space_eq.superset ⟨hband.1, fun hn ↦ ?_⟩, hband, hkv.symm ▸ hvt⟩
    exact hn.2.not_ge (hkv.symm ▸ hvr)
  have hrim : ∀ y : ↥S, levelFlow K P y.1 t ∈ U := fun y ↦ by
    obtain ⟨h₁, h₂, -⟩ := levelFlow_spec_level hC.le_abs (fun _ ↦ hC.mem_level) hC.abs_side_lt y.2
    exact .inl ⟨(hC.rim_subset_plBoundary ⟨h₁, h₂⟩).1, h₁, by simp [h₂, hδ₂.le]⟩
  let Gc : C(↥U, ↥C) := ⟨fun y ↦ ⟨G y, hGm y.2⟩, hG.domRestrict.subtype_mk _⟩
  let fl : C(↥S, ↥U) := ⟨fun y ↦ ⟨_, hrim y⟩, ((continuousOn_levelFlow_level hfin hC.le_abs
    (fun _ ↦ hC.mem_level) hC.eta_pos).domRestrict).subtype_mk _⟩
  let γU : C(Circle, ↥U) := ⟨fun z ↦ ⟨γ z, hU₁U (hγU₁ z).1⟩, γ.continuous.subtype_mk _⟩
  let γ₁U : C(Circle, ↥U) := ⟨fun z ↦ ⟨γ₁ z, .inl (hγ₁ z).1⟩, γ₁.continuous.subtype_mk _⟩
  let γ₀S : C(Circle, ↥S) := ⟨fun z ↦ ⟨γ₀ z, (hγ₀ z).1⟩, γ₀.continuous.subtype_mk _⟩
  have hπ₄ : ∀ z, towardPart L₄ Z (γ z) ∈ C := fun z ↦ (hγ z).1.2.2
  have hπ₄c : Continuous fun z ↦ towardPart L₄ Z (γ z) :=
    hB.continuousOn_towardPart.comp_continuous γ.continuous fun z ↦ ⟨(hγ z).1.1, hγlt z⟩
  let πγ : C(Circle, ↥C) := ⟨fun z ↦ ⟨_, hπ₄ z⟩, hπ₄c.subtype_mk _⟩
  have hsegU : ∀ z, ∀ y ∈ segment ℝ (towardPart L₄ Z (γ z)) (γ z), y ∈ U := fun z y hy ↦ by
    obtain ⟨h₁, h₂⟩ := (hB.towardPart_spec (hγ z).1.1 (hγlt z)).2 y hy
    exact hU₁U (hnear y h₁ (h₂.trans_lt (hγlt z)))
  let πγU : C(Circle, ↥U) := ⟨fun z ↦ ⟨_, hsegU z _ (left_mem_segment ℝ _ _)⟩, hπ₄c.subtype_mk _⟩
  have h₁ : γU.Homotopic γ₁U := homotopic_of_track (fun p ↦ H ((p.1 : ℝ), γ p.2)) hHc
    (fun p ↦ (hHU p).1) (fun z ↦ by simpa [γU] using (hHspec _ (hγU₁ z)).1) fun z ↦ rfl
  have h₂ : γ₁U.Homotopic (fl.comp γ₀S) := by
    refine homotopic_of_track
      (fun p ↦ levelFlow K P (γ₁ p.2) ((1 - (p.1 : ℝ)) * k (γ₁ p.2) + p.1 * t))
      (hflow _ (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hkc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          continuous_const))) (fun p ↦ .inl (hsame _ (hγ₁ p.2).1 _ p.1.2))
      (fun z ↦ by simp [γ₁U, k, levelFlow_self]) fun z ↦ ?_
    simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact (levelFlow_levelFlow hC.le_abs (hγ₁ z).1.2.1.1 (hγ₁ z).1.2.1.2.1 hη0 t).symm
  have h₃ : γU.Homotopic πγU :=
    homotopic_of_track (fun p ↦ (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • (πγ p.2 : E))
      (by fun_prop) (fun p ↦ hsegU p.2 _ ⟨p.1, 1 - p.1, p.1.2.1, by linarith [p.1.2.2], by ring,
        add_comm _ _⟩) (fun z ↦ by simp [γU]) fun z ↦ by simp [πγU, πγ]
  have hGπ : Gc.comp πγU = πγ := ContinuousMap.ext fun z ↦ Subtype.ext
    (hGid _ (hsegU z _ (left_mem_segment ℝ _ _)) (hπ₄ z))
  have hπnull : πγ.Nullhomotopic := by
    obtain ⟨y, hy⟩ := (hS₀.comp_right fl).comp_right Gc
    refine ⟨y, ?_⟩
    rw [← hGπ]
    exact (ContinuousMap.Homotopic.comp (.refl Gc) ((h₃.symm.trans h₁).trans h₂)).trans hy
  exact hB.nullhomotopic_level hbo (fun z ↦ (hγ z).1) (fun z ↦ rfl) hπnull

end SmithConjecture
