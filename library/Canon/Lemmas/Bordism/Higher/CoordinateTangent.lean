import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Geometry.Manifold.Euclidean.Defs
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The tangent space of a smooth manifold in a coordinate space

`Canon.Geometry.Manifold.Euclidean.Defs` describes a smooth manifold `M` in a coordinate space
through local parametrizations, and its tangent space at a point as the set of the velocities of
the smooth paths in `M` through the point.  For a finite index set these notions agree with those
of `Canon.Bordism.Higher`: such a manifold is a submanifold in the sense of local equations, and
its tangent space `HigherBord.tangentSpace` is that set of velocities.  For an index set `A` of
any cardinality, the tangent vectors of a subset of the sequence space `ℓ²(A)` are tangent
vectors of the subset in the coordinate space `ℝ^A`.
-/

open scoped ContDiff Topology

namespace HigherBord

/-- The velocity of a smooth path in a subset of `ℝ^m`, in the sense of
`CoordinateSpace.SmoothPath`, is tangent to the subset. -/
theorem velocity_mem_tangentSpace {m : ℕ} {M : Set (Fin m → ℝ)} {x : Fin m → ℝ}
    (p : CoordinateSpace.SmoothPath M x) : p.velocity ∈ tangentSpace M x := by
  have hopen : Set.Ioo (-p.ε) p.ε ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [p.ε_pos], p.ε_pos⟩
  have hsm : ContDiffOn ℝ ∞ p.toFun (Set.Ioo (-p.ε) p.ε) := contDiffOn_pi.2 p.smoothOn
  have hd : DifferentiableAt ℝ p.toFun 0 :=
    (hsm.contDiffAt hopen).differentiableAt (by simp)
  have hv : deriv p.toFun 0 = p.velocity := by
    funext a
    exact (hasDerivAt_pi.1 hd.hasDerivAt a).deriv.symm
  refine mem_tangentSpace_of_hasDerivAt (γ := p.toFun) ?_ p.map_zero ?_
  · rw [← hv]
    exact hd.hasDerivAt
  · filter_upwards [hopen] with t ht using p.mapsTo ht

/-- For an index set `A` of any cardinality, a tangent vector of a subset of the sequence space
`ℓ²(A)` at a point with a local defining submersion is, read as a family of real numbers, a
tangent vector of the subset of the coordinate space `ℝ^A` in the sense of
`CoordinateSpace.tangentSpace`: the velocity of a path in the subset that is smooth in each
coordinate. -/
theorem coe_mem_coordinateSpace_tangentSpace {A : Type*} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M : Set (lp (fun _ : A => ℝ) 2)} {x : lp (fun _ : A => ℝ) 2}
    {F : lp (fun _ : A => ℝ) 2 → G} (hF : IsLocalDefiningSubmersion M x F) (hx : x ∈ M)
    {v : lp (fun _ : A => ℝ) 2} (hv : v ∈ tangentSpace M x) :
    ⇑v ∈ CoordinateSpace.tangentSpace ((fun f : lp (fun _ : A => ℝ) 2 => ⇑f) '' M) ⇑x := by
  obtain ⟨ε, hε, p, hp, hpM, hp0, rfl⟩ :=
    (mem_tangentSpace_iff_exists_smooth_curve_of_isLocalDefiningSubmersion hF hx v).1 hv
  have hmem : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hd : DifferentiableAt ℝ p 0 :=
    ((hp 0 ⟨by linarith, hε⟩).contDiffAt hmem).differentiableAt (by simp)
  refine ⟨⟨ε, hε, fun t => ⇑(p t), fun a => ?_, fun t ht => ⟨p t, hpM t ht, rfl⟩, by rw [hp0]⟩, ?_⟩
  · exact (lp.evalCLM ℝ (fun _ : A => ℝ) 2 a).contDiff.comp_contDiffOn hp
  · funext a
    exact ((lp.evalCLM ℝ (fun _ : A => ℝ) 2 a).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv

/-- At a point of a subset of `ℝ^m` with a local equation, the tangent space is the set of the
velocities of the smooth paths in the subset through the point: the tangent space of
`CoordinateSpace.tangentSpace`. -/
theorem coe_tangentSpace_eq_coordinateSpace {m : ℕ} {M : Set (Fin m → ℝ)} {x : Fin m → ℝ}
    {c : ℕ} {F : (Fin m → ℝ) → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    (tangentSpace M x : Set (Fin m → ℝ)) = CoordinateSpace.tangentSpace M x := by
  ext v
  constructor
  · intro hv
    have hv0 : fderiv ℝ F x v = 0 := by simpa using tangentSpace_le_ker hF hv
    obtain ⟨ε, hε, γ, hγ, hM, h0, hd⟩ := hF.exists_smooth_curve hx hv0
    refine ⟨⟨ε, hε, γ, fun a => contDiffOn_pi.1 hγ a, hM, h0⟩, ?_⟩
    funext a
    exact (hasDerivAt_pi.1 hd a).deriv
  · rintro ⟨p, rfl⟩
    exact velocity_mem_tangentSpace p


/-- A subset of `ℝ^m` that is a smooth manifold of dimension `n` in the sense of
`CoordinateSpace.IsSmoothManifold`, given near each point by a local parametrization, is a
submanifold of dimension `n` in the sense of local equations. -/
theorem isSubmanifold_of_isSmoothManifold {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : CoordinateSpace.IsSmoothManifold M n) : IsSubmanifold n M := by
  classical
  intro x hx
  obtain ⟨φ, hφ⟩ := hM x hx
  let e : OpenPartialHomeomorph (Fin n → ℝ) M := φ.toOpenPartialHomeomorph
  let h : (Fin n → ℝ) → Fin m → ℝ := fun a => ((e a : M) : Fin m → ℝ)
  have hxt : (⟨x, hx⟩ : M) ∈ e.target := hφ
  have hu : e.symm ⟨x, hx⟩ ∈ e.source := e.map_target hxt
  have hhu : h (e.symm ⟨x, hx⟩) = x := congrArg Subtype.val (e.right_inv hxt)
  have hh : ContDiffOn ℝ ∞ h e.source := contDiffOn_pi.2 φ.smoothOn
  have hd : HasFDerivAt h (fderiv ℝ h (e.symm ⟨x, hx⟩)) (e.symm ⟨x, hx⟩) :=
    ((hh.contDiffAt (e.open_source.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hpartial : ∀ i : Fin n, CoordinateSpace.partialDeriv h i (e.symm ⟨x, hx⟩) =
      fderiv ℝ h (e.symm ⟨x, hx⟩) (Pi.single i 1) := by
    intro i
    funext a
    have := (hasFDerivAt_pi'.1 hd a).fderiv
    simp only [CoordinateSpace.partialDeriv]
    rw [this]
    rfl
  have hli : LinearIndependent ℝ fun i : Fin n =>
      fderiv ℝ h (e.symm ⟨x, hx⟩) (Pi.single i 1) := by
    have := φ.linearIndependent (e.symm ⟨x, hx⟩) hu
    convert this using 2 with i
    exact (hpartial i).symm
  have hinj : Function.Injective (fderiv ℝ h (e.symm ⟨x, hx⟩)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hsum : ∑ i, v i • fderiv ℝ h (e.symm ⟨x, hx⟩) (Pi.single i 1) = 0 := by
      have hv' : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv', map_sum] at hv
      simpa using hv
    funext i
    exact Fintype.linearIndependent_iff.1 hli v hsum i
  obtain ⟨W, hW, hWt⟩ := isOpen_induced_iff.1 e.open_target
  have hMW : h '' e.source = M ∩ W := by
    rw [← Subtype.image_preimage_coe, hWt, ← e.image_source_eq_target, Set.image_image]
  let g : (Fin m → ℝ) → Fin n → ℝ := fun y => if hy : y ∈ M then e.symm ⟨y, hy⟩ else 0
  have hgval : g ∘ (Subtype.val : M → Fin m → ℝ) = e.symm := by
    funext z
    simp [g]
  have hg : ContinuousOn g (h '' e.source) := by
    have h1 : h '' e.source = Subtype.val '' e.target := by
      rw [← e.image_source_eq_target, Set.image_image]
    rw [h1, Topology.IsInducing.subtypeVal.continuousOn_image_iff, hgval]
    exact e.continuousOn_symm
  have hgh : ∀ a ∈ e.source, g (h a) = a := by
    intro a ha
    have : g (h a) = e.symm (e a) := by simp [g, h]
    rw [this, e.left_inv ha]
  obtain ⟨c, F, hc, hF, -⟩ :=
    exists_isLocalEquation_of_parametrization e.open_source hu hh hinj hW hMW hg hgh
  rw [hhu] at hF
  exact ⟨c, F, hc, hF⟩

/-- For a smooth manifold in `ℝ^m` in the sense of `CoordinateSpace.IsSmoothManifold`, the tangent
space at a point is the set of the velocities of the smooth paths through the point: the tangent
space of `CoordinateSpace.tangentSpace`. -/
theorem coe_tangentSpace_eq_of_isSmoothManifold {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : CoordinateSpace.IsSmoothManifold M n) {x : Fin m → ℝ} (hx : x ∈ M) :
    (tangentSpace M x : Set (Fin m → ℝ)) = CoordinateSpace.tangentSpace M x := by
  obtain ⟨c, F, -, hF⟩ := isSubmanifold_of_isSmoothManifold hM x hx
  exact coe_tangentSpace_eq_coordinateSpace hF hx

end HigherBord
