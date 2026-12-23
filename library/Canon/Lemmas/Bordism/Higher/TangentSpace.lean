import Canon.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lemmas on the tangent space of a subset of a real vector space

The tangent space `HigherBord.tangentSpace M x` lies in the kernel of the derivative of every
local defining submersion of `M` at `x`, whatever the universe of its target, and it contains the
velocities of the curves in `M` through `x`.  In a complete space, at a point of `M`, it is the
kernel of the derivative of any local defining submersion, and the set of the velocities of the
smooth paths in `M` through the point.  In a finite-dimensional space the local equations with
values in `ℝ^c` give the same subspace.  The tangent space only depends on `M` near the point,
its dimension is that of the submanifold, and as a set it is Mathlib's tangent cone.  Away from
`M` the value is the whole space at the points of the closure of `M` and zero outside the
closure.
-/

open scoped ContDiff Topology

universe u

namespace HigherBord

section Submersion

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E} {x : E}

/-- A vector is tangent to `M` at `x` when the derivative at `x` of every local defining
submersion of `M` at `x`, with values in a normed space of the universe of `E`, kills it. -/
theorem mem_tangentSpace_iff_forall_isLocalDefiningSubmersion {v : E} :
    v ∈ tangentSpace M x ↔
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E → G),
        IsLocalDefiningSubmersion M x F → fderiv ℝ F x v = 0 := by
  rw [tangentSpace, Submodule.mem_sInf]
  constructor
  · intro h G _ _ F hF
    simpa using h _ ⟨G, _, _, F, hF, rfl⟩
  · rintro h _ ⟨G, _, _, F, hF, rfl⟩
    simpa using h G F hF

/-- The tangent space lies in the kernel of the derivative of each local defining submersion,
with values in a normed space of any universe: a right inverse `s` of the derivative identifies
the target with the range of `s`, a subspace of `E`. -/
theorem tangentSpace_le_ker_of_isLocalDefiningSubmersion {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G} (hF : IsLocalDefiningSubmersion M x F) :
    tangentSpace M x ≤ LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) := by
  obtain ⟨-, -, -, -, -, s, hs⟩ := id hF
  have hs' : ∀ y, fderiv ℝ F x (s y) = y := fun y => congrArg (fun g => g y) hs
  let K : Submodule ℝ E := LinearMap.range (s : G →ₗ[ℝ] E)
  let e : G ≃L[ℝ] K := ContinuousLinearEquiv.equivOfInverse
    (s.codRestrict K fun y => LinearMap.mem_range_self (s : G →ₗ[ℝ] E) y)
    ((fderiv ℝ F x).comp K.subtypeL) (fun y => hs' y) (by
      rintro ⟨_, y, rfl⟩
      exact Subtype.ext (congrArg s (hs' y)))
  intro v hv
  have h := mem_tangentSpace_iff_forall_isLocalDefiningSubmersion.1 hv K (e ∘ F)
    (hF.equiv_comp e)
  rw [← ker_fderiv_equiv_comp e F x]
  exact h

/-- The velocity at time `0` of a curve that passes through `x` at time `0` and stays in `M` for
small times is tangent to `M` at `x`. -/
theorem mem_tangentSpace_of_hasDerivAt {v : E} {γ : ℝ → E} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = x) (hM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M) : v ∈ tangentSpace M x :=
  mem_tangentSpace_iff_forall_isLocalDefiningSubmersion.2 fun _ _ _ _ hF =>
    hF.fderiv_velocity_eq_zero hγ h0 hM

end Submersion

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Set E} {x : E} {F : E → G}

/-- In a complete space, the tangent space of `M` at a point `x` of `M` is the kernel of the
derivative at `x` of any local defining submersion of `M` at `x`. -/
theorem tangentSpace_eq_ker_of_isLocalDefiningSubmersion [CompleteSpace E]
    (hF : IsLocalDefiningSubmersion M x F) (hx : x ∈ M) :
    tangentSpace M x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) := by
  refine le_antisymm (tangentSpace_le_ker_of_isLocalDefiningSubmersion hF) ?_
  intro v hv
  obtain ⟨ε, hε, γ, -, hγM, h0, hγ⟩ := hF.exists_smooth_curve hx (by simpa using hv)
  exact mem_tangentSpace_of_hasDerivAt hγ h0
    (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hε) hγM)

/-- In a complete space, the tangent vectors at a point `x` of `M` with a local defining
submersion are exactly the velocities at time `0` of the paths that are smooth on an open
interval around `0`, stay in `M` on it and pass through `x` at time `0`. -/
theorem mem_tangentSpace_iff_exists_smooth_curve_of_isLocalDefiningSubmersion [CompleteSpace E]
    (hF : IsLocalDefiningSubmersion M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∃ ε > 0, ∃ p : ℝ → E, ContDiffOn ℝ ∞ p (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, p t ∈ M) ∧ p 0 = x ∧ deriv p 0 = v := by
  constructor
  · intro hv
    rw [tangentSpace_eq_ker_of_isLocalDefiningSubmersion hF hx] at hv
    obtain ⟨ε, hε, p, hp, hpM, hp0, hpv⟩ := hF.exists_smooth_curve hx (by simpa using hv)
    exact ⟨ε, hε, p, hp, hpM, hp0, hpv.deriv⟩
  · rintro ⟨ε, hε, p, hp, hpM, hp0, rfl⟩
    have hmem : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
    have hd : DifferentiableAt ℝ p 0 :=
      ((hp 0 ⟨by linarith, hε⟩).contDiffAt hmem).differentiableAt (by simp)
    exact mem_tangentSpace_of_hasDerivAt hd.hasDerivAt hp0
      (Filter.eventually_of_mem hmem hpM)

end Complete

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed complemented linear subspace of a normed space is its own tangent space at each of
its points: the projection onto a closed complement along the subspace is a local defining
submersion, and the lines in the subspace are curves in it. -/
theorem tangentSpace_coe_of_closedComplemented {L : Submodule ℝ E} (hL : L.ClosedComplemented)
    {x : E} (hx : x ∈ L) : tangentSpace (L : Set E) x = L := by
  obtain ⟨f, hf⟩ := hL
  let K : Submodule ℝ E := LinearMap.ker (f : E →ₗ[ℝ] L)
  let P : E →L[ℝ] K := (ContinuousLinearMap.id ℝ E - L.subtypeL.comp f).codRestrict K fun y => by
    simp [K, hf]
  have hP : ∀ y, (P y : E) = y - f y := fun y => rfl
  have hPK : ∀ k : K, P k = k := fun k => by
    have hk : f (k : E) = 0 := k.2
    exact Subtype.ext (by simp [hP, hk])
  have hF : IsLocalDefiningSubmersion (L : Set E) x P := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, P.contDiff.contDiffOn, ?_, K.subtypeL, ?_⟩
    · ext y
      simp only [Set.inter_univ, SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact Subtype.ext (by simp [hP, hf ⟨y, hy⟩])
      · intro hy
        have h0 : y - f y = 0 := by simpa [hP] using congrArg Subtype.val hy
        rw [sub_eq_zero.1 h0]
        exact (f y).2
    · rw [P.fderiv]
      ext k
      simp [hPK k]
  refine le_antisymm ?_ ?_
  · intro v hv
    have h := tangentSpace_le_ker_of_isLocalDefiningSubmersion hF hv
    rw [P.fderiv] at h
    have h0 : v - f v = 0 := by simpa [hP] using congrArg Subtype.val (LinearMap.mem_ker.1 h)
    rw [sub_eq_zero.1 h0]
    exact (f v).2
  · intro v hv
    refine mem_tangentSpace_of_hasDerivAt (hasDerivAt_line x v) (by simp) ?_
    exact Filter.Eventually.of_forall fun t => L.add_mem hx (L.smul_mem t hv)

end Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a finite-dimensional space, a vector is tangent to `M` at `x` when the derivative at `x`
of every local equation of `M` at `x`, with values in `ℝ^c`, kills it. -/
theorem mem_tangentSpace_iff [FiniteDimensional ℝ E] {M : Set E} {x v : E} :
    v ∈ tangentSpace M x ↔
      ∀ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation M x F → fderiv ℝ F x v = 0 := by
  constructor
  · intro hv c F hF
    simpa using tangentSpace_le_ker_of_isLocalDefiningSubmersion hF.isLocalDefiningSubmersion hv
  · intro h
    refine mem_tangentSpace_iff_forall_isLocalDefiningSubmersion.2 fun G _ _ F hF => ?_
    obtain ⟨c, F', hF', hker⟩ := hF.exists_isLocalEquation
    have hv : v ∈ LinearMap.ker (fderiv ℝ F' x : E →ₗ[ℝ] Fin c → ℝ) := by
      simpa using h c F' hF'
    rw [hker] at hv
    simpa using hv

/-- The tangent space lies in the kernel of the derivative of each local equation. -/
theorem tangentSpace_le_ker {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) :
    tangentSpace M x ≤ LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
  tangentSpace_le_ker_of_isLocalDefiningSubmersion hF.isLocalDefiningSubmersion

/-- The tangent space of `M` at a point `x` of `M` is the kernel of the derivative at `x` of any
local equation of `M` at `x`. -/
theorem tangentSpace_eq_ker [CompleteSpace E] {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    tangentSpace M x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) := by
  refine le_antisymm (tangentSpace_le_ker hF) ?_
  intro v hv
  obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hx (by simpa using hv)
  exact mem_tangentSpace_of_hasDerivAt hγ h0 hM

/-- The tangent space at `x` only depends on the part of `M` in an open set containing `x`. -/
theorem tangentSpace_inter_of_isOpen {M U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    tangentSpace (M ∩ U) x = tangentSpace M x := by
  ext v
  simp only [mem_tangentSpace_iff_forall_isLocalDefiningSubmersion,
    isLocalDefiningSubmersion_inter_iff hU hx]

/-- The tangent space of a neighbourhood of `x` at `x` is the whole space. -/
theorem tangentSpace_eq_top_of_mem_nhds {M : Set E} {x : E} (hM : M ∈ 𝓝 x) :
    tangentSpace M x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_tangentSpace_iff_forall_isLocalDefiningSubmersion]
  intro G _ _ F hF
  rw [hF.fderiv_eq_zero_of_mem_nhds hM]
  rfl

/-- At a point of the closure of `M` that is not in `M` there is no local defining submersion of
`M`, and the tangent space is the whole space. -/
theorem tangentSpace_eq_top_of_mem_closure_diff {M : Set E} {x : E} (hx : x ∈ closure M)
    (hxM : x ∉ M) : tangentSpace M x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_tangentSpace_iff_forall_isLocalDefiningSubmersion]
  intro G _ _ F hF
  exact absurd (hF.mem_of_mem_closure hx) hxM

/-- Outside the closure of `M` the tangent space is zero: every onto affine map that does not
vanish at the point is a local equation of `M` there, and a continuous linear form separates a
non-zero vector from zero. -/
theorem tangentSpace_eq_bot_of_notMem_closure {M : Set E} {x : E} (hx : x ∉ closure M) :
    tangentSpace M x = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  by_contra hv0
  have hv0' : v ≠ 0 := hv0
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv0')
  have hφv : φ v ≠ 0 := by
    rw [hφ]
    exact_mod_cast (norm_pos_iff.2 hv0').ne'
  let L : E →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => φ
  have hL : Function.Surjective L := fun t => ⟨(t 0 / φ v) • v, by
    funext i
    simp [L, Fin.fin_one_eq_zero i, hφv]⟩
  have hU : IsOpen ((closure M)ᶜ ∩ {y | φ y ≠ φ x - 1}) :=
    isClosed_closure.isOpen_compl.inter (isOpen_ne_fun φ.continuous continuous_const)
  have hF : IsLocalEquation M x (fun e => L e - fun _ => φ x - 1) :=
    isLocalEquation_affine L (fun _ => φ x - 1) hL hU
      ⟨hx, show φ x ≠ φ x - 1 from fun h => by linarith⟩ (by
      ext y
      constructor
      · rintro ⟨hyM, hyU, -⟩
        exact absurd (subset_closure hyM) hyU
      · rintro ⟨hy, -, hyU⟩
        exact absurd (congrFun hy 0) hyU)
  have h0 := tangentSpace_le_ker hF hv
  rw [LinearMap.mem_ker] at h0
  have h1 : (fderiv ℝ (fun e => L e - fun _ => φ x - 1) x) v = L v := by
    rw [fderiv_clm_sub_const]
  exact hφv (congrFun (h1.symm.trans h0) 0)

/-- The tangent space of a `d`-dimensional submanifold at each of its points has dimension
`d`. -/
theorem finrank_tangentSpace [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (hM : IsSubmanifold d M) {x : E} (hx : x ∈ M) :
    Module.finrank ℝ (tangentSpace M x) = d := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, hc, hF⟩ := hM x hx
  rw [tangentSpace_eq_ker hF hx]
  have hrange : LinearMap.range (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) = ⊤ :=
    LinearMap.range_eq_top.mpr hF.2.1
  have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)
  rw [hrange, finrank_top, Module.finrank_fin_fun] at h
  omega

/-- The tangent space of the preimage of a set under a continuous linear map that is transverse
to the set is the preimage of the tangent space. -/
theorem tangentSpace_preimage_linear {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E] [CompleteSpace E'] {N : Set E} (L : E' →L[ℝ] E) {x' : E'} (hx : L x' ∈ N)
    {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation N (L x') F)
    (hsurj : ∀ y : Fin c → ℝ, ∃ e' : E', fderiv ℝ F (L x') (L e') = y) :
    tangentSpace (L ⁻¹' N) x' = (tangentSpace N (L x')).comap (L : E' →ₗ[ℝ] E) := by
  rw [tangentSpace_eq_ker (hF.comp_linear L hsurj) hx, tangentSpace_eq_ker hF hx,
    fderiv_comp_linear hF.1 L x']
  ext v
  simp

/-- As a set, the tangent space of `M` at a point of `M` that has a local equation is the tangent
cone of `M` at that point. -/
theorem coe_tangentSpace_eq_tangentConeAt [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    (tangentSpace M x : Set E) = tangentConeAt ℝ M x := by
  rw [tangentSpace_eq_ker hF hx, hF.tangentConeAt_eq hx]

/-- At a point of `M`, a linear map `p` is submersive on `M` onto the subspace `T` exactly when
`M` has a local equation of the right size at the point and `p` maps the tangent space onto
`T`. -/
theorem isSubmersiveOnAt_iff_map_tangentSpace [CompleteSpace E] {d : ℕ} {M : Set E}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}
    (hx : x ∈ M) :
    IsSubmersiveOnAt d M p T x ↔
      (∃ (c : ℕ) (F : E → Fin c → ℝ), c + d = Module.finrank ℝ E ∧ IsLocalEquation M x F) ∧
        (tangentSpace M x).map p = T := by
  constructor
  · rintro ⟨-, c, F, hc, hF, hmaps, hT⟩
    refine ⟨⟨c, F, hc, hF⟩, le_antisymm ?_ fun w hw => ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, tangentSpace_eq_ker hF hx] at he
      exact hmaps e (by simpa using he)
    · obtain ⟨e, he, rfl⟩ := hT w hw
      rw [tangentSpace_eq_ker hF hx]
      exact ⟨e, by simpa using he, rfl⟩
  · rintro ⟨⟨c, F, hc, hF⟩, rfl⟩
    refine ⟨hx, c, F, hc, hF, fun e he => ⟨e, ?_, rfl⟩, fun w hw => ?_⟩
    · rw [SetLike.mem_coe, tangentSpace_eq_ker hF hx]
      simpa using he
    · obtain ⟨e, he, rfl⟩ := hw
      rw [SetLike.mem_coe, tangentSpace_eq_ker hF hx] at he
      exact ⟨e, by simpa using he, rfl⟩

end HigherBord
