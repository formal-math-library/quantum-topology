/-
Smooth disoriented surfaces glued along collars of a common end.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Ends
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Orient
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Paste

/-!
# Gluing smooth disoriented surfaces along collars

Two smooth disoriented surfaces have an end in common, and collars of it in which the seams are
straight.  Then they can be glued: the orientations and the fringes of both fit together.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.CommonEnd`: collars of a common end.
* `ClarkMorrisonWalker.SmoothCobordism.CommonEnd.glued`: the surface glued.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.CommonEnd.exists_gluing`.
-/

open Set Function Topology Manifold Sum Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T U : DisorientedSmoothing}

/-- At a point which is not common to two glued surfaces a seam has a defining function on the glued
surface. -/
theorem exists_defines_of_ne {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 2) A] [IsManifold (𝓡∂ 2) ∞ A]
    {d : Khovanov.DisorientedManifold (𝓡∂ 2) A} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {j : A → X} {a : A} (ha : a ∈ d.seam)
    (hj : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j a) :
    ∃ ψ : X → ℝ, (∀ᶠ y in 𝓝 (j a), ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ y) ∧ d.Defines (ψ ∘ j) a := by
  obtain ⟨φ, hφ⟩ := Khovanov.DisorientedManifold.exists_defines ha
  refine ⟨φ ∘ hj.localInverse, ?_, hφ.congr ?_⟩
  · obtain ⟨V, hV, hs, -⟩ := hφ
    have h1 := hj.localInverse_contMDiffAt.continuousAt
    have h2 : hj.localInverse (j a) = a := hj.localInverse_eventuallyEq_left.self_of_nhds
    rw [ContinuousAt, h2] at h1
    filter_upwards [hj.localInverse_open_source.mem_nhds hj.localInverse_mem_source,
      h1.eventually (eventually_mem_nhds_iff.2 hV)] with y hy hy'
    exact (hs.contMDiffAt hy').comp y (hj.localInverse_contMDiffOn.contMDiffAt
      (hj.localInverse_open_source.mem_nhds hy))
  · filter_upwards [hj.localInverse_eventuallyEq_left] with x hx
    exact congrArg φ hx

/-- The fringe of a piece is on the positive side of a function which defines the seams. -/
theorem mem_fringe_iff_of_defines {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 2) A] [IsManifold (𝓡∂ 2) ∞ A]
    {d : Khovanov.DisorientedManifold (𝓡∂ 2) A} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {j : A → X} {ψ : X → ℝ} {a : A} (ha : a ∈ d.seam)
    (hj : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) j a) (hψ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ψ (j a))
    (h : d.Defines (ψ ∘ j) a) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) j a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v ∈
      {w : EuclideanSpace ℝ (Fin 2) | @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ψ (j a) w)} ↔
      v ∈ d.fringe a ha := by
  obtain ⟨V, hV, -, -, -, hfr, -⟩ := h
  rw [hfr a (mem_of_mem_nhds hV) ha, mfderiv_comp a hψ hj]
  rfl

section Piece

variable {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 2) A]
  [IsManifold (𝓡∂ 2) ∞ A] {d : Khovanov.DisorientedManifold (𝓡∂ 2) A} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {D : Khovanov.DisorientedManifold (𝓡∂ 2) X} {f : A → X}
  {o : X → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))} {F : X → Set (EuclideanSpace ℝ (Fin 2))}

/-- A vector at a seam point of a piece points to the same side in the surface. -/
theorem pointsToSide_of_isPiece (h : d.IsPiece f D.seam o F) (hF : ∀ y hy, D.fringe y hy = F y)
    {x : A} {v : EuclideanSpace ℝ (Fin 2)} {b : Bool} (hv : PointsToSide d x v b) :
    PointsToSide D (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) b := by
  obtain ⟨hx, hv⟩ := hv
  refine ⟨(h.mem_seam_iff x).2 hx, ?_⟩
  rw [hF]
  have h1 := (h.fringe x hx _).2 hv
  cases b
  · exact (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x).map_neg v ▸ h1
  · exact h1

/-- A vector along the boundary of a piece has the same direction in the surface, at points which
are on the boundary of both. -/
theorem directedAlong_of_isPiece (h : d.IsPiece f D.seam o F) (ho : ∀ y hy, D.orient y hy = o y)
    {x : A} {v : EuclideanSpace ℝ (Fin 2)} {b : Bool} (hb : (𝓡∂ 2).IsBoundaryPoint (f x))
    (hv : DirectedAlong d x v b) : DirectedAlong D (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) b := by
  obtain ⟨hx, e, he0, rfl, he⟩ := hv
  obtain ⟨A, hA, hAo⟩ := h.orient x hx
  let e' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e
  refine ⟨mt (h.mem_seam_iff x).1 hx, e'.map A, ?_, hA _, ?_⟩
  · refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => IsOutwardPointing (𝓡∂ 2) (f x) v)
      (hA (e' 0))).mpr ?_
    exact he0.map_mfderiv (h.contMDiff.mdifferentiableAt (by simp)) (h.bijective x) hb
  · let r : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      finCongr finrank_euclideanSpace_fin.symm
    rw [ho, ← hAo, Orientation.reindex_finCongr_self]
    refine Iff.trans ?_ he
    have h1 : ((e'.map A).reindex r).orientation = _root_.Orientation.map _ A
        (e'.reindex r).orientation := by
      rw [Basis.orientation_reindex, Basis.orientation_map, Basis.orientation_reindex,
        Orientation.reindex_map_apply]
    exact (Eq.congr_left h1).trans (_root_.Orientation.map _ A).apply_eq_iff_eq

omit [IsManifold (𝓡∂ 2) ∞ A] [IsManifold (𝓡∂ 2) ∞ X] in
/-- The velocity of the image of a curve. -/
theorem curveVelocity_comp {γ : ℝ → A} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t) :
    curveVelocity (fun s => f (γ s)) t = mfderiv (𝓡∂ 2) (𝓡∂ 2) f (γ t) (curveVelocity γ t) :=
  DFunLike.congr_fun ((hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt).mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc_zero_one t ht))) (1 : ℝ)

/-- A circle along the boundary of a piece has the same direction in the surface. -/
theorem directedAlong_circle_of_isPiece (h : d.IsPiece f D.seam o F)
    (ho : ∀ y hy, D.orient y hy = o y) {γ : Circle → A} (hγ : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ γ) {t : ℝ}
    {b : Bool} (hb : (𝓡∂ 2).IsBoundaryPoint (f (γ (Circle.exp t))))
    (hv : DirectedAlong d (γ (Circle.exp t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => γ (Circle.exp s)) t (1 : ℝ)) b) :
    DirectedAlong D (f (γ (Circle.exp t)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => f (γ (Circle.exp s))) t (1 : ℝ)) b := by
  have h1 := mfderiv_comp t (h.contMDiff.mdifferentiableAt (by simp))
    ((hγ.comp contMDiff_circleExp).mdifferentiableAt (x := t) (by simp))
  exact DFunLike.congr_fun h1 (1 : ℝ) ▸ directedAlong_of_isPiece h ho hb hv

/-- A curve along the boundary of a piece has the same direction in the surface. -/
theorem directedAlong_curve_of_isPiece (h : d.IsPiece f D.seam o F)
    (ho : ∀ y hy, D.orient y hy = o y) {γ : ℝ → A}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool}
    (hb : (𝓡∂ 2).IsBoundaryPoint (f (γ t))) (hv : DirectedAlong d (γ t) (curveVelocity γ t) b) :
    DirectedAlong D (f (γ t)) (curveVelocity (fun s => f (γ s)) t) b :=
  curveVelocity_comp ht (h.contMDiff.mdifferentiableAt (by simp))
    (hγ.mdifferentiableOn (by simp) t ht) ▸ directedAlong_of_isPiece h ho hb hv

/-- A curve of a piece enters or leaves a seam on the same side in the surface. -/
theorem pointsToSide_curve_of_isPiece (h : d.IsPiece f D.seam o F)
    (hF : ∀ y hy, D.fringe y hy = F y) {γ : ℝ → A}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool} :
    (PointsToSide d (γ t) (curveVelocity γ t) b →
      PointsToSide D (f (γ t)) (curveVelocity (fun s => f (γ s)) t) b) ∧
    (PointsToSide d (γ t) (-curveVelocity γ t) b →
      PointsToSide D (f (γ t)) (-curveVelocity (fun s => f (γ s)) t) b) := by
  rw [curveVelocity_comp ht (h.contMDiff.mdifferentiableAt (by simp))
    (hγ.mdifferentiableOn (by simp) t ht)]
  exact ⟨pointsToSide_of_isPiece h hF, fun hv =>
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (γ t)).map_neg (curveVelocity γ t) ▸ pointsToSide_of_isPiece h hF hv⟩

/-- A function which defines a seam of the surface defines the seam of a piece. -/
theorem isDefiningFunction_of_isPiece (h : d.IsPiece f D.seam o F)
    (hF : ∀ y hy, D.fringe y hy = F y) {x : A} {ψ : X → ℝ} (hψ : IsDefiningFunction D ψ (f x)) :
    IsDefiningFunction d (ψ ∘ f) x where
  mem_seam := (h.mem_seam_iff x).1 hψ.mem_seam
  contMDiffAt := hψ.contMDiffAt.comp x (h.contMDiff x)
  eq_zero_iff := (h.contMDiff.continuous.continuousAt.eventually hψ.eq_zero_iff).mono
    fun y hy => hy.trans (h.mem_seam_iff y)
  fringe_eq := by
    ext v
    refine (h.fringe x _ v).symm.trans ?_
    rw [← hF _ hψ.mem_seam, hψ.fringe_eq, mfderiv_comp x
      (hψ.contMDiffAt.mdifferentiableAt (by simp)) (h.contMDiff.mdifferentiableAt (by simp))]
    rfl

end Piece

/-- **Collars of a common end** of two smooth disoriented surfaces, the target of the first and the
source of the second: they have one base, and at the marks the seams are straight. -/
structure CommonEnd (M : SmoothCobordism S T) (M' : SmoothCobordism T U) where
  /-- The end, as a closed curve. -/
  base : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace base]
  [compactSpace : CompactSpace base]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) base]
  /-- The collar in the first surface. -/
  lower : EuclideanHalfSpace 1 × base → M.carrier
  /-- The collar in the second surface. -/
  upper : EuclideanHalfSpace 1 × base → M'.carrier
  isLocalDiffeomorph_lower : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ lower
  injective_lower : Injective lower
  isLocalDiffeomorph_upper : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ upper
  injective_upper : Injective upper
  exists_base_iff : ∀ x x', (∃ q, x = lower (halfLineMk 0, q) ∧ x' = upper (halfLineMk 0, q)) ↔
    ∃ p, x = M.target p ∧ x' = M'.source p
  /-- Near a mark one function of the base defines the seams of both surfaces. -/
  exists_height : ∀ q, lower (halfLineMk 0, q) ∈ M.seam →
    ∃ (u : base → ℝ) (φ : M.carrier → ℝ) (φ' : M'.carrier → ℝ),
      (∀ᶠ q' in 𝓝 q, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ u q') ∧
      M.disorientation.Defines φ (lower (halfLineMk 0, q)) ∧
      M'.disorientation.Defines φ' (upper (halfLineMk 0, q)) ∧
      ∀ᶠ p in 𝓝 (halfLineMk 0, q), φ (lower p) = u p.2 ∧ φ' (upper p) = u p.2

namespace CommonEnd

variable {M : SmoothCobordism S T} {M' : SmoothCobordism T U} (C : CommonEnd M M')

instance : TopologicalSpace C.base := C.topologicalSpace

instance : CompactSpace C.base := C.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) C.base := C.chartedSpace

variable {C} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {j₁ : M.carrier → X} {j₂ : M'.carrier → X}
  (h : IsGluedAlong (𝓡∂ 2) (𝓡 1) C.lower C.upper j₁ j₂)

include h

/-- The surfaces have the common end in common. -/
theorem eq_iff (x : M.carrier) (x' : M'.carrier) :
    j₁ x = j₂ x' ↔ ∃ p, x = M.target p ∧ x' = M'.source p :=
  (h.left_eq_right_iff x x').trans (C.exists_base_iff x x')

/-- At the common points the seams are the same. -/
theorem mem_seam_iff {x : M.carrier} {x' : M'.carrier} (hx : j₁ x = j₂ x') :
    x ∈ M.seam ↔ x' ∈ M'.seam := by
  obtain ⟨m | ⟨c, z⟩ | ⟨i, t⟩, rfl, rfl⟩ := (eq_iff h x x').1 hx
  · exact iff_of_true (M.mark_mem_seam _) (M'.mark_mem_seam _)
  · exact iff_of_false (M.circle_notMem_seam _ _) (M'.circle_notMem_seam _ _)
  · exact iff_of_false (M.interval_notMem_seam _ t.2) (M'.interval_notMem_seam _ t.2)

/-- At the common points the orientations are the same. -/
theorem carriesOrientation {x : M.carrier} {x' : M'.carrier} (hx : j₁ x = j₂ x') (hs : x ∉ M.seam)
    (hs' : x' ∉ M'.seam) {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (ho : CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (M.disorientation.orient x hs) o (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ x)) :
    CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (M'.disorientation.orient x' hs') o (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₂ x') := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨m | ⟨c, z⟩ | ⟨i, t⟩, rfl, rfl⟩ := (eq_iff h x x').1 hx
  · exact (hs (M.mark_mem_seam _)).elim
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine carriesOrientation_of_directedAlong h C.isLocalDiffeomorph_lower
      C.isLocalDiffeomorph_upper (γ := fun s => M.circle (inr c) (Circle.exp s))
      (γ' := fun s => M'.circle (inl c) (Circle.exp s)) ?_ ?_ (.of_forall fun s => ?_) hs hs'
      (M.directedAlong_circle (inr c) t) (M'.directedAlong_circle (inl c) t) ho
    · exact ((M.contMDiff_circle (inr c)).comp contMDiff_circleExp).mdifferentiableAt hn
    · exact ((M'.contMDiff_circle (inl c)).comp contMDiff_circleExp).mdifferentiableAt hn
    · exact (eq_iff h _ _).2 ⟨inr (inl (c, _)), rfl, rfl⟩
  · have ht := Icc_mem_nhds t.2.1 t.2.2
    have h1 := M.directedAlong_interval (inr i) t t.2
    have h2 := M'.directedAlong_interval (inl i) t t.2
    rw [curveVelocity, mfderivWithin_of_mem_nhds ht] at h1 h2
    refine carriesOrientation_of_directedAlong h C.isLocalDiffeomorph_lower
      C.isLocalDiffeomorph_upper ((M.contMDiffOn_interval _).contMDiffAt ht |>.mdifferentiableAt hn)
      ((M'.contMDiffOn_interval _).contMDiffAt ht |>.mdifferentiableAt hn) ?_ hs hs' h1 h2 ho
    filter_upwards [Ioo_mem_nhds t.2.1 t.2.2] with s hs
    exact (eq_iff h _ _).2 ⟨inr (inr (i, ⟨s, hs⟩)), rfl, rfl⟩

/-- The seams of the glued surface. -/
abbrev gluedSeam (j₁ : M.carrier → X) (j₂ : M'.carrier → X) : Set X := j₁ '' M.seam ∪ j₂ '' M'.seam

theorem left_mem_gluedSeam_iff (x : M.carrier) : j₁ x ∈ gluedSeam j₁ j₂ ↔ x ∈ M.seam := by
  constructor
  · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · rwa [← h.isClosedEmbedding_left.injective hyx]
    · exact (mem_seam_iff h hyx.symm).2 hy
  · exact fun hx => .inl ⟨x, hx, rfl⟩

theorem right_mem_gluedSeam_iff (x : M'.carrier) : j₂ x ∈ gluedSeam j₁ j₂ ↔ x ∈ M'.seam := by
  constructor
  · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · exact (mem_seam_iff h hyx).1 hy
    · rwa [← h.isClosedEmbedding_right.injective hyx]
  · exact fun hx => .inr ⟨x, hx, rfl⟩

/-- Near every point of the seams of the glued surface one function defines the seams of both
pieces. -/
theorem exists_defines (y : X) (hy : y ∈ gluedSeam j₁ j₂) : ∃ ψ : X → ℝ,
    (∀ᶠ y' in 𝓝 y, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ y') ∧
      (∀ x, j₁ x = y → M.disorientation.Defines (ψ ∘ j₁) x) ∧
      ∀ x, j₂ x = y → M'.disorientation.Defines (ψ ∘ j₂) x := by
  by_cases hc : ∃ x x', j₁ x = y ∧ j₂ x' = y
  · obtain ⟨x, x', rfl, hx'⟩ := hc
    obtain ⟨q, rfl, rfl⟩ := (h.left_eq_right_iff x x').1 hx'.symm
    obtain ⟨u, φ, φ', hu, hφ, hφ', hc⟩ := C.exists_height q ((left_mem_gluedSeam_iff h _).1 hy)
    obtain ⟨ρ, hρ, hρc⟩ := h.exists_coordinates q
    refine ⟨fun y => u (ρ y).2, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : Tendsto (fun y => (ρ y).2) (𝓝 (j₁ (C.lower (halfLineMk 0, q)))) (𝓝 q) := by
        have h2 := continuousAt_snd.comp hρ.contMDiffAt.continuousAt
        rwa [ContinuousAt, comp_apply, hρc.self_of_nhds.1] at h2
      obtain ⟨Φ, hΦ, hΦρ⟩ := hρ
      filter_upwards [h1.eventually hu, Φ.open_source.mem_nhds hΦ] with y hy hy'
      exact hy.comp y (contMDiffAt_snd.comp y ((Φ.contMDiffOn.congr hΦρ).contMDiffAt
        (Φ.open_source.mem_nhds hy')))
    · obtain rfl := h.isClosedEmbedding_left.injective hx
      refine hφ.congr (C.isLocalDiffeomorph_lower.isOpenMap.nhds_le _ ?_)
      refine (hc.and hρc).mono fun p hp => ?_
      exact (congrArg (fun z => u z.2) hp.2.1).trans hp.1.1.symm
    · obtain rfl := h.isClosedEmbedding_right.injective (hx.trans hx'.symm)
      refine hφ'.congr (C.isLocalDiffeomorph_upper.isOpenMap.nhds_le _ ?_)
      refine (hc.and hρc).mono fun p hp => ?_
      exact (congrArg (fun z => u z.2) hp.2.2).trans hp.1.2.symm
  · push Not at hc
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have h1 : ∀ x', j₂ x' ≠ j₁ x := fun x' => hc x x' rfl
      obtain ⟨ψ, hψ, hψx⟩ := exists_defines_of_ne hx (h.isLocalDiffeomorphAt_left x fun q hq =>
        h1 _ ((h.left_eq_right_iff _ _).2 ⟨q, hq, rfl⟩).symm)
      exact ⟨ψ, hψ, fun x' hx' => h.isClosedEmbedding_left.injective hx' ▸ hψx,
        fun x' hx' => (h1 x' hx').elim⟩
    · have h1 : ∀ x', j₁ x' ≠ j₂ x := fun x' hx' => hc x' x hx' rfl
      obtain ⟨ψ, hψ, hψx⟩ := exists_defines_of_ne hx (h.isLocalDiffeomorphAt_right x fun q hq =>
        h1 _ ((h.left_eq_right_iff _ _).2 ⟨q, rfl, hq⟩))
      exact ⟨ψ, hψ, fun x' hx' => (h1 x' hx').elim,
        fun x' hx' => h.isClosedEmbedding_right.injective hx' ▸ hψx⟩

/-- The orientations and fringes of the two pieces fit together. -/
theorem exists_isPiece : ∃ (o : X → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (F : X → Set (EuclideanSpace ℝ (Fin 2))),
    M.disorientation.IsPiece j₁ (gluedSeam j₁ j₂) o F ∧
      M'.disorientation.IsPiece j₂ (gluedSeam j₁ j₂) o F := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hl := fun x => h.contMDiffAt_and_bijective C.isLocalDiffeomorph_lower x
  have hr := fun x => h.symm.contMDiffAt_and_bijective C.isLocalDiffeomorph_upper x
  have ho : ∀ y, ∃ o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ x hx, j₁ x = y → CarriesOrientation (E := EuclideanSpace ℝ (Fin 2))
        (E' := EuclideanSpace ℝ (Fin 2)) (M.disorientation.orient x hx) o
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ x)) ∧
      ∀ x hx, j₂ x = y → CarriesOrientation (E := EuclideanSpace ℝ (Fin 2))
        (E' := EuclideanSpace ℝ (Fin 2)) (M'.disorientation.orient x hx) o
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₂ x) := fun y => by
    by_cases h1 : ∃ x, x ∉ M.seam ∧ j₁ x = y
    · obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨o, ho⟩ := exists_carriesOrientation (E := EuclideanSpace ℝ (Fin 2))
        (E' := EuclideanSpace ℝ (Fin 2)) (M.disorientation.orient x hx) (hl x).2
      refine ⟨o, fun x' hx' e => ?_, fun x' hx' e => carriesOrientation h e.symm hx hx' ho⟩
      obtain rfl := h.isClosedEmbedding_left.injective e
      exact ho
    by_cases h2 : ∃ x, x ∉ M'.seam ∧ j₂ x = y
    · obtain ⟨x, hx, rfl⟩ := h2
      obtain ⟨o, ho⟩ := exists_carriesOrientation (E := EuclideanSpace ℝ (Fin 2))
        (E' := EuclideanSpace ℝ (Fin 2)) (M'.disorientation.orient x hx) (hr x).2
      refine ⟨o, fun x' hx' e => (h1 ⟨x', hx', e⟩).elim, fun x' hx' e => ?_⟩
      obtain rfl := h.isClosedEmbedding_right.injective e
      exact ho
    · exact ⟨(finBasis ℝ _).orientation, fun x hx e => (h1 ⟨x, hx, e⟩).elim,
        fun x hx e => (h2 ⟨x, hx, e⟩).elim⟩
  have hF : ∀ y, ∃ F : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ x hx, j₁ x = y → ∀ v : EuclideanSpace ℝ (Fin 2), (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v ∈ F ↔
          v ∈ M.disorientation.fringe x hx) ∧
      ∀ x hx, j₂ x = y → ∀ v : EuclideanSpace ℝ (Fin 2), (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₂ x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v ∈ F ↔
          v ∈ M'.disorientation.fringe x hx := fun y => by
    by_cases hy : y ∈ gluedSeam j₁ j₂
    · obtain ⟨ψ, hψ, h1, h2⟩ := exists_defines h y hy
      have hψd := hψ.self_of_nhds.mdifferentiableAt hn
      refine ⟨{w | @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ψ y w)}, fun x hx e v => ?_,
        fun x hx e v => ?_⟩
      · subst e
        exact mem_fringe_iff_of_defines hx ((hl x).1.mdifferentiableAt hn) hψd (h1 x rfl) v
      · subst e
        exact mem_fringe_iff_of_defines hx ((hr x).1.mdifferentiableAt hn) hψd (h2 x rfl) v
    · exact ⟨∅, fun x hx e => (hy (e ▸ .inl ⟨x, hx, rfl⟩)).elim,
        fun x hx e => (hy (e ▸ .inr ⟨x, hx, rfl⟩)).elim⟩
  choose o ho ho' using ho
  choose F hF hF' using hF
  exact ⟨o, F, ⟨fun x => (hl x).1, h.isClosedEmbedding_left, fun x => (hl x).2,
    left_mem_gluedSeam_iff h, fun x hx => ho _ x hx rfl, fun x hx => hF _ x hx rfl⟩,
    ⟨fun x => (hr x).1, h.isClosedEmbedding_right, fun x => (hr x).2,
    right_mem_gluedSeam_iff h, fun x hx => ho' _ x hx rfl, fun x hx => hF' _ x hx rfl⟩⟩

/-- Close to a common point there are common points off the seams. -/
theorem frequently_common (x : M.carrier) (x' : M'.carrier) (hx : j₁ x = j₂ x') :
    ∃ᶠ y in 𝓝 (j₁ x), y ∉ gluedSeam j₁ j₂ ∧ y ∈ range j₁ ∧ y ∈ range j₂ := by
  rcases exists_endPoint_iff.1 ((eq_iff h x x').1 hx) with ⟨c, z, rfl, rfl⟩ | ⟨i, t, ht, rfl, rfl⟩
  · exact fun h1 => h1.self_of_nhds ⟨mt (left_mem_gluedSeam_iff h _).1 (M.circle_notMem_seam _ _),
      ⟨_, rfl⟩, ⟨_, hx.symm⟩⟩
  · have h1 : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ht
    have h2 : Tendsto (fun t => j₁ (M.interval (inr i) t)) (𝓝[Ioo (0 : ℝ) 1] t)
        (𝓝 (j₁ (M.interval (inr i) t))) :=
      (h.isClosedEmbedding_left.continuous.tendsto _).comp
        (((M.contMDiffOn_interval _).continuousOn t ht).mono Ioo_subset_Icc_self)
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨mt (left_mem_gluedSeam_iff h _).1 (M.interval_notMem_seam _ hs), ⟨_, rfl⟩,
      ⟨M'.interval (inl i) s, ((eq_iff h _ _).2 ⟨inr (inr (i, ⟨s, hs⟩)), rfl, rfl⟩).symm⟩⟩

/-- The boundary points of the glued surface in the first piece. -/
theorem isBoundaryPoint_left_iff (x : M.carrier) :
    (𝓡∂ 2).IsBoundaryPoint (j₁ x) ↔ ∃ p, M.source p = x := by
  rw [h.isBoundaryPoint_left_iff]
  constructor
  · rintro ⟨hx, hq⟩
    refine (M.source_or_target hx).resolve_right fun ⟨p, hp⟩ => ?_
    obtain ⟨q, hq', -⟩ := (C.exists_base_iff x (M'.source p)).2 ⟨p, hp.symm, rfl⟩
    exact hq q hq'
  · rintro ⟨p, rfl⟩
    refine ⟨M.isBoundaryPoint_source p, fun q hq => ?_⟩
    obtain ⟨r, hr, -⟩ := (C.exists_base_iff _ _).1 ⟨q, hq, rfl⟩
    exact M.source_ne_target _ _ hr

/-- The boundary points of the glued surface in the second piece. -/
theorem isBoundaryPoint_right_iff (x : M'.carrier) :
    (𝓡∂ 2).IsBoundaryPoint (j₂ x) ↔ ∃ p, M'.target p = x := by
  rw [h.symm.isBoundaryPoint_left_iff]
  constructor
  · rintro ⟨hx, hq⟩
    refine (M'.source_or_target hx).resolve_left fun ⟨p, hp⟩ => ?_
    obtain ⟨q, -, hq'⟩ := (C.exists_base_iff (M.target p) x).2 ⟨p, rfl, hp.symm⟩
    exact hq q hq'
  · rintro ⟨p, rfl⟩
    refine ⟨M'.isBoundaryPoint_target p, fun q hq => ?_⟩
    obtain ⟨r, -, hr⟩ := (C.exists_base_iff _ _).1 ⟨q, rfl, hq⟩
    exact M'.source_ne_target _ _ hr.symm

/-- The boundary of the glued surface, sorted by the ends. -/
theorem bijOn_glued :
    BijOn (Sum.elim (j₁ ∘ M.source) (j₂ ∘ M'.target)) univ ((𝓡∂ 2).boundary X) := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · rintro (p | p) -
    exacts [(isBoundaryPoint_left_iff h _).2 ⟨p, rfl⟩, (isBoundaryPoint_right_iff h _).2 ⟨p, rfl⟩]
  · rintro (p | p) - (q | q) - hpq
    · exact congrArg inl (M.injective_source (h.isClosedEmbedding_left.injective hpq))
    · obtain ⟨r, hr, -⟩ := (eq_iff h _ _).1 hpq
      exact (M.source_ne_target _ _ hr).elim
    · obtain ⟨r, hr, -⟩ := (eq_iff h _ _).1 hpq.symm
      exact (M.source_ne_target _ _ hr).elim
    · exact congrArg inr (M'.injective_target (h.isClosedEmbedding_right.injective hpq))
  · rcases h.cover.symm ▸ mem_univ y with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨p, rfl⟩ := (isBoundaryPoint_left_iff h x).1 hy
      exact ⟨inl p, mem_univ _, rfl⟩
    · obtain ⟨p, rfl⟩ := (isBoundaryPoint_right_iff h x).1 hy
      exact ⟨inr p, mem_univ _, rfl⟩

omit h

variable [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
  {o : X → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))} {F : X → Set (EuclideanSpace ℝ (Fin 2))}

/-- **The glued surface** is a smooth disoriented surface. -/
def glued (h : IsGluedAlong (𝓡∂ 2) (𝓡 1) C.lower C.upper j₁ j₂)
    (hl : M.disorientation.IsPiece j₁ (gluedSeam j₁ j₂) o F)
    (hr : M'.disorientation.IsPiece j₂ (gluedSeam j₁ j₂) o F) : SmoothCobordism S U where
  carrier := X
  disorientation := hl.paste hr h.cover (frequently_common h) (exists_defines h)
  dots R := (∑ᶠ r : {r // j₁ '' M.regionSet r ⊆
      {x | ∃ hx : x ∉ gluedSeam j₁ j₂, ConnectedComponents.mk ⟨x, hx⟩ = R}}, M.dots r) +
    ∑ᶠ r : {r // j₂ '' M'.regionSet r ⊆
      {x | ∃ hx : x ∉ gluedSeam j₁ j₂, ConnectedComponents.mk ⟨x, hx⟩ = R}}, M'.dots r
  mark := Sum.elim (fun m => j₁ (M.mark (inl m))) fun m => j₂ (M'.mark (inr m))
  circle := Sum.elim (fun c z => j₁ (M.circle (inl c) z)) fun c z => j₂ (M'.circle (inr c) z)
  interval := Sum.elim (fun i t => j₁ (M.interval (inl i) t)) fun i t => j₂ (M'.interval (inr i) t)
  contMDiff_circle := by
    rintro (c | c)
    exacts [hl.contMDiff.comp (M.contMDiff_circle _), hr.contMDiff.comp (M'.contMDiff_circle _)]
  contMDiffOn_interval := by
    rintro (i | i)
    exacts [hl.contMDiff.comp_contMDiffOn (M.contMDiffOn_interval _),
      hr.contMDiff.comp_contMDiffOn (M'.contMDiffOn_interval _)]
  interval_zero := by
    rintro (i | i)
    exacts [congrArg j₁ (M.interval_zero _), congrArg j₂ (M'.interval_zero _)]
  interval_one := by
    rintro (i | i)
    exacts [congrArg j₁ (M.interval_one _), congrArg j₂ (M'.interval_one _)]
  bijOn_boundary := by
    refine ((bijOn_glued h).comp (bijOn_univ.2 endPointEquiv.symm.bijective)).congr fun p _ => ?_
    rcases p with (m | m) | (⟨c | c, z⟩ | ⟨i | i, t⟩) <;> rfl
  directedAlong_circle := by
    rintro (c | c) t
    · exact directedAlong_circle_of_isPiece hl (fun _ _ => rfl) (M.contMDiff_circle _)
        ((isBoundaryPoint_left_iff h _).2 ⟨inr (inl (c, _)), rfl⟩)
        (M.directedAlong_circle (inl c) t)
    · exact directedAlong_circle_of_isPiece hr (fun _ _ => rfl) (M'.contMDiff_circle _)
        ((isBoundaryPoint_right_iff h _).2 ⟨inr (inl (c, _)), rfl⟩)
        (M'.directedAlong_circle (inr c) t)
  directedAlong_interval := by
    rintro (i | i) t ht
    · exact directedAlong_curve_of_isPiece hl (fun _ _ => rfl) (M.contMDiffOn_interval _)
        (Ioo_subset_Icc_self ht)
        ((isBoundaryPoint_left_iff h _).2 ⟨inr (inr (i, ⟨t, ht⟩)), rfl⟩)
        (M.directedAlong_interval (inl i) t ht)
    · exact directedAlong_curve_of_isPiece hr (fun _ _ => rfl) (M'.contMDiffOn_interval _)
        (Ioo_subset_Icc_self ht)
        ((isBoundaryPoint_right_iff h _).2 ⟨inr (inr (i, ⟨t, ht⟩)), rfl⟩)
        (M'.directedAlong_interval (inr i) t ht)
  pointsToSide_start := by
    rintro (i | i)
    · exact (pointsToSide_curve_of_isPiece hl (fun _ _ => rfl) (M.contMDiffOn_interval _)
        (left_mem_Icc.2 zero_le_one)).1 (M.pointsToSide_start (inl i))
    · exact (pointsToSide_curve_of_isPiece hr (fun _ _ => rfl) (M'.contMDiffOn_interval _)
        (left_mem_Icc.2 zero_le_one)).1 (M'.pointsToSide_start (inr i))
  pointsToSide_finish := by
    rintro (i | i)
    · exact (pointsToSide_curve_of_isPiece hl (fun _ _ => rfl) (M.contMDiffOn_interval _)
        (right_mem_Icc.2 zero_le_one)).2 (M.pointsToSide_finish (inl i))
    · exact (pointsToSide_curve_of_isPiece hr (fun _ _ => rfl) (M'.contMDiffOn_interval _)
        (right_mem_Icc.2 zero_le_one)).2 (M'.pointsToSide_finish (inr i))

/-- The surface glued from two is a gluing of them. -/
def gluing (h : IsGluedAlong (𝓡∂ 2) (𝓡 1) C.lower C.upper j₁ j₂)
    (hl : M.disorientation.IsPiece j₁ (gluedSeam j₁ j₂) o F)
    (hr : M'.disorientation.IsPiece j₂ (gluedSeam j₁ j₂) o F) : M.Gluing M' (glued h hl hr) where
  lower := j₁
  upper := j₂
  continuous_lower := h.isClosedEmbedding_left.continuous
  continuous_upper := h.isClosedEmbedding_right.continuous
  injective_lower := h.isClosedEmbedding_left.injective
  injective_upper := h.isClosedEmbedding_right.injective
  cover y := (h.cover.symm ▸ mem_univ y : y ∈ range j₁ ∪ range j₂)
  lower_eq_upper_iff x x' := (eq_iff h x x').trans exists_endPoint_iff
  lower_circle _ _ := rfl
  upper_circle _ _ := rfl
  lower_interval _ _ _ := rfl
  upper_interval _ _ _ := rfl
  lower_mem_seam_iff x := (left_mem_gluedSeam_iff h x : j₁ x ∈ gluedSeam j₁ j₂ ↔ x ∈ M.seam)
  upper_mem_seam_iff x := (right_mem_gluedSeam_iff h x : j₂ x ∈ gluedSeam j₁ j₂ ↔ x ∈ M'.seam)
  fringe_lower _ _ _ hφ hψ := eventually_pos_iff (isDefiningFunction_of_isPiece
    (D := hl.paste hr h.cover (frequently_common h) (exists_defines h)) hl (fun _ _ => rfl) hψ) hφ
  fringe_upper _ _ _ hφ hψ := eventually_pos_iff (isDefiningFunction_of_isPiece
    (D := hl.paste hr h.cover (frequently_common h) (exists_defines h)) hr (fun _ _ => rfl) hψ) hφ
  dots _ := rfl

end CommonEnd

/-- **Surfaces are glued along a common end** with collars. -/
theorem CommonEnd.exists_gluing {M : SmoothCobordism S T} {M' : SmoothCobordism T U}
    (C : CommonEnd M M') : ∃ N : SmoothCobordism S U, Nonempty (M.Gluing M' N) := by
  obtain ⟨X, _, _, _, _, _, j₁, j₂, h⟩ := exists_isGluedAlong C.isLocalDiffeomorph_lower
    C.injective_lower C.isLocalDiffeomorph_upper C.injective_upper
  obtain ⟨o, F, hl, hr⟩ := exists_isPiece h
  exact ⟨glued h hl hr, ⟨gluing h hl hr⟩⟩

end ClarkMorrisonWalker.SmoothCobordism
