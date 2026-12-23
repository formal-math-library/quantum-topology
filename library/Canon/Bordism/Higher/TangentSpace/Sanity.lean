import Canon.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.Bordism.Higher.NoLocalEquation
import Canon.Lemmas.Bordism.Higher.TangentSpaceIncomplete
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Bordism.Higher.CoordinateTangent
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Tests for the tangent space of a subset of a real vector space

At a point of a set with a local defining submersion in a complete space, the tangent space is
the kernel of the derivative of that submersion, whichever submersion is taken and whatever the
dimensions; it is the set of velocities of the smooth paths in the set through the point.  A
closed complemented linear subspace of a normed space is its own tangent space, as a line of the
sequence space `ℓ²`.  In a finite-dimensional space the local equations with values in `ℝ^c` give
the same subspace.

At a point of a set with a local equation the tangent space is the kernel of the derivative of
that equation, whichever equation is taken; it is the set of velocities of the curves in the set
through the point, differentiable at the point or smooth on an interval, the set of vectors on
which the derivatives of the smooth functions vanishing on the set vanish, and Mathlib's tangent
cone.  Its dimension is that of the submanifold.  The
tangent space of the preimage of a set under a smooth map transverse to it is the preimage of
the tangent space under the derivative, the kernel of the map induced to the quotient by the
tangent space of the set; for a one-point set this is the tangent space of a level set at a
regular point.  At a point of a local parametrization of the set, a smooth map on an open set of
`ℝ^d` with injective derivative that is a homeomorphism onto an open part of the set, the tangent
space is the range of the derivative of the parametrization.  For a smooth manifold in `ℝ^m` in
the sense of `CoordinateSpace.IsSmoothManifold` it is the tangent space
`CoordinateSpace.tangentSpace`, and for an index set `A` of any cardinality the tangent vectors
of a subset of `ℓ²(A)` are tangent vectors in the coordinate space `ℝ^A` in that sense.  The values are computed for the
whole space, a point, the level sets of an onto linear map, the unit circle, the unit sphere of a
Hilbert space, the graph of a function and the twisted cubic, a curve of codimension two.  At
the crossing point of the two coordinate axes of the plane and at the end point of a closed half
line, where there is no local defining submersion, the value is the whole plane, as the
convention says; so it is at a point of the closure of a set that is not in the set, such as the
end point of an open half line, and outside the closure of the set, as at the centre of the
circle, the value is zero.  In a normed space that is not complete two submersions of one set at
one point may have derivatives with different kernels, and the value is their intersection.
-/

namespace HigherBord

namespace TangentSpaceSanity

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Local defining submersions, in any dimension -/

/-- In a complete space the tangent space does not depend on a choice of submersion: at a point
`x` of `M`, it is the kernel of the derivative at `x` of any map `F` to a normed space that is
smooth on an open neighbourhood `U` of `x`, has `M` as its zero set in `U`, and whose derivative
at `x` has a continuous linear right inverse `s`. -/
theorem tangentSpace_eq_ker_of_submersion [CompleteSpace E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M U : Set E} {x : E} {F : E → G} (hU : IsOpen U) (hxU : x ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (hM : M ∩ U = F ⁻¹' {0} ∩ U) (s : G →L[ℝ] E)
    (hs : ∀ y, fderiv ℝ F x (s y) = y) (hx : x ∈ M) :
    tangentSpace M x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) :=
  tangentSpace_eq_ker_of_isLocalDefiningSubmersion
    ⟨U, hU, hxU, hF, hM, s, ContinuousLinearMap.ext hs⟩ hx

/-- In a complete space, of any dimension, the tangent vectors at a point of `M` with a local
defining submersion are exactly the velocity vectors of the smooth paths through the point in
`M`. -/
theorem mem_tangentSpace_iff_exists_smooth_path_of_submersion [CompleteSpace E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {M U : Set E} {x : E} {F : E → G} (hU : IsOpen U)
    (hxU : x ∈ U) (hF : ContDiffOn ℝ ∞ F U) (hM : M ∩ U = F ⁻¹' {0} ∩ U) (s : G →L[ℝ] E)
    (hs : ∀ y, fderiv ℝ F x (s y) = y) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∃ ε > 0, ∃ p : ℝ → E, ContDiffOn ℝ ∞ p (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, p t ∈ M) ∧ p 0 = x ∧ deriv p 0 = v :=
  mem_tangentSpace_iff_exists_smooth_curve_of_isLocalDefiningSubmersion
    ⟨U, hU, hxU, hF, hM, s, ContinuousLinearMap.ext hs⟩ hx v

/-- In every normed space, the velocity at time `0` of a curve that passes through `x` at time
`0` and stays in `M` for small times is tangent to `M` at `x`. -/
theorem velocity_mem_tangentSpace_of_curve {M : Set E} {x v : E} {γ : ℝ → E}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = x) (hM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M) :
    v ∈ tangentSpace M x :=
  mem_tangentSpace_of_hasDerivAt hγ h0 hM

/-- A closed complemented linear subspace of a normed space, of any dimension and codimension,
is its own tangent space at each of its points. -/
theorem tangentSpace_of_closedComplemented {L : Submodule ℝ E} (hL : L.ClosedComplemented)
    {x : E} (hx : x ∈ L) : tangentSpace (L : Set E) x = L :=
  tangentSpace_coe_of_closedComplemented hL hx

/-- The line spanned by a vector `v` of the space `ℓ²` of the square summable sequences, a
submanifold of infinite codimension, is its own tangent space at each of its points. -/
theorem tangentSpace_line_lp_two (v : lp (fun _ : ℕ => ℝ) 2) (t : ℝ) :
    tangentSpace ((ℝ ∙ v : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2)) : Set (lp (fun _ : ℕ => ℝ) 2))
      (t • v) = ℝ ∙ v :=
  tangentSpace_coe_of_closedComplemented (Submodule.ClosedComplemented.of_finiteDimensional _)
    (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v))

/-- In a finite-dimensional space the local equations with values in `ℝ^c`, smooth on the whole
space, suffice: a vector is tangent to `M` at `x` exactly when the derivative at `x` of every
local equation of `M` at `x` kills it. -/
theorem mem_tangentSpace_iff_forall_isLocalEquation [FiniteDimensional ℝ E] {M : Set E}
    {x v : E} :
    v ∈ tangentSpace M x ↔
      ∀ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation M x F → fderiv ℝ F x v = 0 :=
  mem_tangentSpace_iff

/-! ### Characterisations -/

/-- The tangent space does not depend on a choice of equation: at a point of `M` it is the kernel
of the derivative of any local equation of `M` at that point. -/
theorem tangentSpace_eq_ker_of_isLocalEquation [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    tangentSpace M x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
  tangentSpace_eq_ker hF hx

/-- The tangent vectors at a point of `M` with a local equation are exactly the velocities at
time zero of the curves that pass through the point at time zero and stay in `M` near it. -/
theorem mem_tangentSpace_iff_exists_curve [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∃ γ : ℝ → E, HasDerivAt γ v 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M := by
  constructor
  · intro hv
    rw [tangentSpace_eq_ker hF hx] at hv
    exact hF.exists_curve hx (by simpa using hv)
  · rintro ⟨γ, hγ, h0, hM⟩
    exact mem_tangentSpace_of_hasDerivAt hγ h0 hM

/-- The tangent vectors at a point of `M` with a local equation are exactly the velocity vectors
of the smooth paths through the point in `M`: the paths that are smooth on an open interval
around `0`, take their values in `M` on it and pass through the point at time `0`. -/
theorem mem_tangentSpace_iff_exists_smooth_path [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∃ ε > 0, ∃ p : ℝ → E, ContDiffOn ℝ ∞ p (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, p t ∈ M) ∧ p 0 = x ∧ deriv p 0 = v :=
  mem_tangentSpace_iff_exists_smooth_curve hF hx v

/-- The tangent vectors at a point of `M` with a local equation are exactly the vectors on which
the derivative at the point of every smooth function that vanishes on `M` near the point
vanishes. -/
theorem mem_tangentSpace_iff_forall_vanishing [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∀ᶠ y in 𝓝 x, y ∈ M → f y = 0) → fderiv ℝ f x v = 0 :=
  mem_tangentSpace_iff_forall_fderiv_eq_zero hF hx v

/-- At a point of `M` with a local equation, the tangent space is Mathlib's tangent cone. -/
theorem coe_tangentSpace_eq_tangentCone [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) :
    (tangentSpace M x : Set E) = tangentConeAt ℝ M x :=
  coe_tangentSpace_eq_tangentConeAt hF hx

/-- The tangent spaces of a submanifold of dimension `d` have dimension `d`. -/
theorem finrank_tangentSpace_of_isSubmanifold [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (hM : IsSubmanifold d M) {x : E} (hx : x ∈ M) :
    Module.finrank ℝ (tangentSpace M x) = d :=
  finrank_tangentSpace hM hx

/-- The tangent space at `x` only depends on the part of the set in a neighbourhood of `x`. -/
theorem tangentSpace_inter_open {M U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    tangentSpace (M ∩ U) x = tangentSpace M x :=
  tangentSpace_inter_of_isOpen hU hx

/-- The submersion condition of `Canon.Bordism.Higher.Submanifold` reads on the tangent space:
at a point of `M`, a linear map `p` is submersive on `M` onto `T` exactly when `M` has a local
equation of the right size there and `p` maps the tangent space onto `T`. -/
theorem isSubmersiveOnAt_iff_tangentSpace [CompleteSpace E] {d : ℕ} {M : Set E}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}
    (hx : x ∈ M) :
    IsSubmersiveOnAt d M p T x ↔
      (∃ (c : ℕ) (F : E → Fin c → ℝ), c + d = Module.finrank ℝ E ∧ IsLocalEquation M x F) ∧
        (tangentSpace M x).map p = T :=
  isSubmersiveOnAt_iff_map_tangentSpace hx

/-! ### Preimages under transverse maps -/

/-- The tangent space of the preimage of a set `N` under a smooth map `g` that is transverse to
`N` at the point (the range of the derivative of `g` and the tangent space of `N` span the
target) is the preimage of the tangent space of `N` under the derivative of `g`. -/
theorem tangentSpace_preimage_eq_comap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E] [CompleteSpace E'] {N : Set E} {g : E' → E} (hg : ContDiff ℝ ∞ g) {x' : E'}
    (hx : g x' ∈ N) {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation N (g x') F)
    (htr : LinearMap.range (fderiv ℝ g x' : E' →ₗ[ℝ] E) ⊔ tangentSpace N (g x') = ⊤) :
    tangentSpace (g ⁻¹' N) x' =
      (tangentSpace N (g x')).comap (fderiv ℝ g x' : E' →ₗ[ℝ] E) :=
  tangentSpace_preimage_of_transverse hg hx hF htr

/-- The tangent space of the preimage of a set `N` under a smooth map `g` is the kernel of the
map induced by the derivative of `g` to the quotient of the target by the tangent space of `N`,
when this induced map is onto. -/
theorem tangentSpace_preimage_eq_ker_quotient {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E'] {N : Set E} {g : E' → E}
    (hg : ContDiff ℝ ∞ g) {x' : E'} (hx : g x' ∈ N) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation N (g x') F)
    (htr : Function.Surjective
      ((tangentSpace N (g x')).mkQ ∘ₗ (fderiv ℝ g x' : E' →ₗ[ℝ] E))) :
    tangentSpace (g ⁻¹' N) x' =
      LinearMap.ker ((tangentSpace N (g x')).mkQ ∘ₗ (fderiv ℝ g x' : E' →ₗ[ℝ] E)) :=
  tangentSpace_preimage_eq_ker_mkQ_comp hg hx hF htr

/-- The tangent space of a level set of a smooth map to `ℝ^m` at a point where the derivative of
the map is onto is the kernel of the derivative. -/
theorem tangentSpace_regular_level [CompleteSpace E] {m : ℕ} {g : E → Fin m → ℝ}
    (hg : ContDiff ℝ ∞ g) {x : E} (hsurj : Function.Surjective (fderiv ℝ g x)) :
    tangentSpace (g ⁻¹' {g x}) x = LinearMap.ker (fderiv ℝ g x : E →ₗ[ℝ] Fin m → ℝ) :=
  tangentSpace_preimage_singleton hg hsurj

/-! ### Parametrizations -/

/-- The tangent space at a point of a local parametrization is the range of the derivative of the
parametrization.  Here `h` is smooth on the open set `U` of `ℝ^d`, its derivative at the point `u`
of `U` is injective, and `h` maps `U` homeomorphically onto the part of `M` in an open set `W`:
the inverse `g` is continuous on the image. -/
theorem tangentSpace_eq_range_of_parametrization [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    {U : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → E} {u : Fin d → ℝ} (hU : IsOpen U) (hu : u ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) (hinj : Function.Injective (fderiv ℝ h u))
    {W : Set E} (hW : IsOpen W) (hMW : h '' U = M ∩ W)
    {g : E → Fin d → ℝ} (hg : ContinuousOn g (h '' U)) (hgh : ∀ a ∈ U, g (h a) = a) :
    tangentSpace M (h u) = LinearMap.range (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E) :=
  tangentSpace_eq_range_fderiv_of_parametrization hU hu hh hinj hW hMW hg hgh

/-- A set with a local parametrization by an open set of `ℝ^d` at each of its points is a
submanifold of dimension `d`. -/
theorem isSubmanifold_of_parametrizations [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (hM : ∀ x ∈ M, ∃ (U : Set (Fin d → ℝ)) (h : (Fin d → ℝ) → E) (u : Fin d → ℝ) (W : Set E)
      (g : E → Fin d → ℝ), IsOpen U ∧ u ∈ U ∧ h u = x ∧ ContDiffOn ℝ ∞ h U ∧
        Function.Injective (fderiv ℝ h u) ∧ IsOpen W ∧ h '' U = M ∩ W ∧
        ContinuousOn g (h '' U) ∧ ∀ a ∈ U, g (h a) = a) :
    IsSubmanifold d M := by
  intro x hx
  obtain ⟨U, h, u, W, g, hU, hu, rfl, hh, hinj, hW, hMW, hg, hgh⟩ := hM x hx
  obtain ⟨c, F, hc, hF, -⟩ :=
    exists_isLocalEquation_of_parametrization hU hu hh hinj hW hMW hg hgh
  exact ⟨c, F, hc, hF⟩

/-! ### The tangent space of a smooth manifold in a coordinate space -/

/-- At a point of a subset of `ℝ^m` with a local equation, the tangent space is the set of the
velocities of the smooth paths in the subset through the point, which is the tangent space of
`Canon.Geometry.Manifold.Euclidean.Defs`. -/
theorem coe_tangentSpace_eq_coordinateSpace_tangentSpace {m : ℕ} {M : Set (Fin m → ℝ)}
    {x : Fin m → ℝ} {c : ℕ} {F : (Fin m → ℝ) → Fin c → ℝ} (hF : IsLocalEquation M x F)
    (hx : x ∈ M) : (tangentSpace M x : Set (Fin m → ℝ)) = CoordinateSpace.tangentSpace M x :=
  coe_tangentSpace_eq_coordinateSpace hF hx

/-- For an index set `A` of any cardinality, finite or not: at a point of a subset `M` of the
sequence space `ℓ²(A)` with a local defining submersion, every tangent vector is, read as a
family of real numbers indexed by `A`, a tangent vector of `M` in the coordinate space `ℝ^A` in
the sense of `Canon.Geometry.Manifold.Euclidean.Defs`: the velocity of a path in `M` that is
smooth in each coordinate. -/
theorem coe_mem_coordinateSpace_tangentSpace_of_lp_two {A : Type*} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {M U : Set (lp (fun _ : A => ℝ) 2)}
    {x : lp (fun _ : A => ℝ) 2} {F : lp (fun _ : A => ℝ) 2 → G} (hU : IsOpen U) (hxU : x ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (hM : M ∩ U = F ⁻¹' {0} ∩ U) (s : G →L[ℝ] lp (fun _ : A => ℝ) 2)
    (hs : ∀ y, fderiv ℝ F x (s y) = y) (hx : x ∈ M) {v : lp (fun _ : A => ℝ) 2}
    (hv : v ∈ tangentSpace M x) :
    ⇑v ∈ CoordinateSpace.tangentSpace ((fun f : lp (fun _ : A => ℝ) 2 => ⇑f) '' M) ⇑x :=
  coe_mem_coordinateSpace_tangentSpace ⟨U, hU, hxU, hF, hM, s, ContinuousLinearMap.ext hs⟩ hx hv

/-- A smooth manifold of dimension `n` in `ℝ^m`, given by local parametrizations, is a
submanifold of dimension `n` in the sense of local equations. -/
theorem isSubmanifold_of_coordinateSpace_isSmoothManifold {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : CoordinateSpace.IsSmoothManifold M n) : IsSubmanifold n M :=
  isSubmanifold_of_isSmoothManifold hM

/-- The tangent space at a point of a smooth manifold in `ℝ^m`, given by local
parametrizations, is the set of the velocities of the smooth paths in the manifold through the
point. -/
theorem coe_tangentSpace_eq_of_coordinateSpace_isSmoothManifold {m n : ℕ}
    {M : Set (Fin m → ℝ)} (hM : CoordinateSpace.IsSmoothManifold M n) {x : Fin m → ℝ}
    (hx : x ∈ M) : (tangentSpace M x : Set (Fin m → ℝ)) = CoordinateSpace.tangentSpace M x :=
  coe_tangentSpace_eq_of_isSmoothManifold hM hx

/-- The tangent space at a point of a smooth manifold of dimension `n` in `ℝ^m`, given by local
parametrizations, has dimension `n`. -/
theorem finrank_tangentSpace_of_coordinateSpace_isSmoothManifold {m n : ℕ}
    {M : Set (Fin m → ℝ)} (hM : CoordinateSpace.IsSmoothManifold M n) {x : Fin m → ℝ}
    (hx : x ∈ M) : Module.finrank ℝ (tangentSpace M x) = n :=
  finrank_tangentSpace (isSubmanifold_of_isSmoothManifold hM) hx

/-! ### Values -/

/-- The tangent space of the whole space is the whole space. -/
theorem tangentSpace_univ (x : E) : tangentSpace (Set.univ : Set E) x = ⊤ :=
  tangentSpace_eq_top_of_mem_nhds Filter.univ_mem

/-- The tangent space of an open set at each of its points is the whole space. -/
theorem tangentSpace_of_isOpen {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    tangentSpace U x = ⊤ :=
  tangentSpace_eq_top_of_mem_nhds (hU.mem_nhds hx)

/-- The tangent space of a level set of an onto linear map is the kernel of the map. -/
theorem tangentSpace_level [CompleteSpace E] {c : ℕ} (L : E →L[ℝ] (Fin c → ℝ))
    (hL : Function.Surjective L) (b : Fin c → ℝ) {x : E} (hx : L x = b) :
    tangentSpace {e | L e = b} x = LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ) := by
  have hF : IsLocalEquation {e | L e = b} x (fun e => L e - b) :=
    isLocalEquation_affine L b hL isOpen_univ trivial rfl
  rw [tangentSpace_eq_ker hF hx, fderiv_clm_sub_const]

/-- The tangent space of a point is zero. -/
theorem tangentSpace_singleton (m : ℕ) (a : Fin m → ℝ) :
    tangentSpace {a} a = ⊥ := by
  have hF : IsLocalEquation {a} a (fun e : Fin m → ℝ =>
      ContinuousLinearMap.id ℝ (Fin m → ℝ) e - a) := by
    refine isLocalEquation_affine (ContinuousLinearMap.id ℝ (Fin m → ℝ)) a
      Function.surjective_id isOpen_univ trivial ?_
    ext y
    simp
  rw [tangentSpace_eq_ker hF rfl, fderiv_clm_sub_const]
  exact LinearMap.ker_id

/-- The twisted cubic, the curve of the points `(s, s², s³)` of `ℝ³`, is a one-dimensional
submanifold of codimension two; its tangent space at `(t, t², t³)` is the line spanned by the
velocity `(1, 2t, 3t²)`. -/
theorem tangentSpace_twistedCubic (t : ℝ) :
    tangentSpace (Set.range fun s : ℝ => ![s, s ^ 2, s ^ 3]) ![t, t ^ 2, t ^ 3] =
      Submodule.span ℝ {![1, 2 * t, 3 * t ^ 2]} := by
  let γ : ℝ → Fin 3 → ℝ := fun s => ![s, s ^ 2, s ^ 3]
  let h : (Fin 1 → ℝ) → Fin 3 → ℝ := fun a => γ (a 0)
  let u : Fin 1 → ℝ := fun _ => t
  have hγsm : ContDiff ℝ ∞ γ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_id
    · exact contDiff_id.pow 2
    · exact contDiff_id.pow 3
  have hsm : ContDiff ℝ ∞ h := hγsm.comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hγd : HasDerivAt γ ![1, 2 * t, 3 * t ^ 2] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_id t
    · have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact h2
    · have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      exact h3
  have hd : HasFDerivAt h (((1 : ℝ →L[ℝ] ℝ).smulRight ![1, 2 * t, 3 * t ^ 2]).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) u :=
    HasFDerivAt.comp u (g := γ) hγd.hasFDerivAt (hasFDerivAt_apply (0 : Fin 1) u)
  have hfd : ∀ a : Fin 1 → ℝ, fderiv ℝ h u a = a 0 • ![1, 2 * t, 3 * t ^ 2] := by
    intro a
    rw [hd.fderiv]
    simp
  have hinj : Function.Injective (fderiv ℝ h u) := by
    intro a b hab
    rw [hfd, hfd] at hab
    have h0 := congrFun hab 0
    funext i
    fin_cases i
    simpa using h0
  have hg : ContinuousOn (fun (y : Fin 3 → ℝ) (_ : Fin 1) => y 0) (h '' Set.univ) :=
    (continuous_pi fun _ => continuous_apply 0).continuousOn
  have himage : h '' Set.univ = (Set.range fun s : ℝ => ![s, s ^ 2, s ^ 3]) ∩ Set.univ := by
    ext y
    constructor
    · rintro ⟨a, -, rfl⟩
      exact ⟨⟨a 0, rfl⟩, trivial⟩
    · rintro ⟨⟨s, rfl⟩, -⟩
      exact ⟨fun _ => s, trivial, rfl⟩
  have key := tangentSpace_eq_range_fderiv_of_parametrization (u := u) isOpen_univ
    (Set.mem_univ u) hsm.contDiffOn hinj isOpen_univ himage hg (fun a _ => by
      funext i
      fin_cases i
      rfl)
  have hu : h u = ![t, t ^ 2, t ^ 3] := rfl
  rw [hu] at key
  rw [key]
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton, hfd]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a 0, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨fun _ => s, rfl⟩

/-- The tangent line of the unit circle at a point `x` consists of the vectors orthogonal
to `x`. -/
theorem mem_tangentSpace_circle_iff {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1)
    (v : Fin 2 → ℝ) :
    v ∈ tangentSpace {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1} x ↔ x 0 * v 0 + x 1 * v 1 = 0 := by
  have hF : IsLocalEquation {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1} x circleEquation := by
    refine ⟨contDiff_circleEquation, surjective_fderiv_circleEquation hx, Set.univ, isOpen_univ,
      trivial, ?_⟩
    ext y
    simp [circleEquation_eq_zero_iff]
  rw [tangentSpace_eq_ker hF hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_circleEquation]
  constructor
  · intro h
    have := congrFun h 0
    simp only [Pi.zero_apply] at this
    linarith
  · intro h
    funext i
    simp only [Pi.zero_apply]
    linarith

/-- At the right-hand point `(1, 0)` of the unit circle the vertical vector is tangent. -/
theorem vertical_mem_tangentSpace_circle :
    (![0, 1] : Fin 2 → ℝ) ∈ tangentSpace {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1} ![1, 0] :=
  (mem_tangentSpace_circle_iff (by simp) _).2 (by simp)

/-- At the right-hand point `(1, 0)` of the unit circle the radial vector is not tangent. -/
theorem radial_notMem_tangentSpace_circle :
    (![1, 0] : Fin 2 → ℝ) ∉ tangentSpace {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1} ![1, 0] :=
  fun h => absurd ((mem_tangentSpace_circle_iff (by simp) _).1 h) (by simp)

/-- The tangent space of the unit sphere of a real Hilbert space at a point `x` consists of the
vectors orthogonal to `x`. -/
theorem mem_tangentSpace_sphere_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {x : H} (hx : ‖x‖ = 1) (v : H) :
    v ∈ tangentSpace (Metric.sphere (0 : H) 1) x ↔ inner ℝ x v = 0 := by
  have hg : ContDiff ℝ ∞ (fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2) :=
    contDiff_pi.2 fun _ => contDiff_norm_sq ℝ
  have hder : ∀ w : H, fderiv ℝ (fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2) x w =
      fun _ => 2 * inner ℝ x w := by
    intro w
    have h2 : HasFDerivAt (fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2)
        (ContinuousLinearMap.pi fun _ : Fin 1 => 2 • innerSL ℝ x) x :=
      hasFDerivAt_pi.2 fun _ => (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [h2.fderiv]
    funext i
    simp
  have hsurj : Function.Surjective (fderiv ℝ (fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2) x) := by
    intro y
    refine ⟨(y 0 / 2) • x, ?_⟩
    rw [hder]
    funext i
    rw [Fin.fin_one_eq_zero i, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hset : Metric.sphere (0 : H) 1 =
      (fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2) ⁻¹' {(fun y : H => fun _ : Fin 1 => ‖y‖ ^ 2) x} := by
    ext y
    simp only [mem_sphere_iff_norm, sub_zero, Set.mem_preimage, Set.mem_singleton_iff, hx]
    constructor
    · intro h
      funext i
      simp [h]
    · intro h
      have h0 := congrFun h 0
      simp only [one_pow] at h0
      have hn : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
  rw [hset, tangentSpace_preimage_singleton hg hsurj, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, hder]
  constructor
  · intro h
    have := congrFun h 0
    simp only [Pi.zero_apply] at this
    linarith
  · intro h
    funext i
    simp only [Pi.zero_apply]
    linarith

/-- The tangent line of the graph of a smooth function `f` at the point over `a` is the line of
slope `f' a`. -/
theorem mem_tangentSpace_graph_iff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (v : ℝ × ℝ) :
    v ∈ tangentSpace {p : ℝ × ℝ | p.2 = f p.1} (a, f a) ↔ v.2 = deriv f a * v.1 := by
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fun _ : Fin 1 => p.2 - f p.1) :=
    contDiff_pi.2 fun _ => contDiff_snd.sub (hf.comp contDiff_fst)
  have hder : ∀ w : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => fun _ : Fin 1 => p.2 - f p.1) (a, f a) w =
      fun _ => w.2 - deriv f a * w.1 := by
    intro w
    have hfa : HasDerivAt f (deriv f a) a :=
      (hf.differentiable (by simp) a).hasDerivAt
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - f p.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv f a)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) (a, f a) :=
      hasFDerivAt_snd.sub (hfa.hasFDerivAt.comp (a, f a) hasFDerivAt_fst)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => fun _ : Fin 1 => p.2 - f p.1)
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.snd ℝ ℝ ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv f a)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) (a, f a) :=
      hasFDerivAt_pi.2 fun _ => h1
    rw [h2.fderiv]
    funext i
    simp [mul_comm]
  have hF : IsLocalEquation {p : ℝ × ℝ | p.2 = f p.1} (a, f a)
      (fun p : ℝ × ℝ => fun _ : Fin 1 => p.2 - f p.1) := by
    refine ⟨hsm, fun y => ⟨(0, y 0), ?_⟩, Set.univ, isOpen_univ, trivial, ?_⟩
    · rw [hder]
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        funext i
        simp [h]
      · intro h
        have := congrFun h 0
        simp only [Pi.zero_apply] at this
        linarith
  rw [tangentSpace_eq_ker hF rfl, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hder]
  constructor
  · intro h
    have := congrFun h 0
    simp only [Pi.zero_apply] at this
    linarith
  · intro h
    funext i
    simp only [Pi.zero_apply]
    linarith

/-! ### The convention at points without a local equation -/

/-- The union of the two coordinate axes of the plane has no local equation at the origin, and
there the value of the tangent space is the whole plane. -/
theorem tangentSpace_cross :
    tangentSpace {x : Fin 2 → ℝ | x 0 * x 1 = 0} 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_tangentSpace_iff]
  intro c F hF
  exact absurd hF (not_isLocalEquation_cross F)

/-- The closed half line `[0, ∞) × {0}` of the plane is not a submanifold at its end point, a
point of the set: it has no local defining submersion there, and the value of the tangent space
is the whole plane. -/
theorem tangentSpace_closedHalfLine :
    tangentSpace {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} (0, 0) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_tangentSpace_iff]
  intro c F hF
  exact absurd hF (not_isLocalEquation_closedHalfLine F)

/-! ### The convention off the set -/

/-- At a point of the closure of `M` that is not in `M` there is no local equation of `M`, and
the value is the whole space. -/
theorem tangentSpace_eq_top_of_mem_closure_of_notMem {M : Set E} {x : E} (hx : x ∈ closure M)
    (hxM : x ∉ M) : tangentSpace M x = ⊤ :=
  tangentSpace_eq_top_of_mem_closure_diff hx hxM

/-- At the end point of the open half line of positive numbers the value is the whole line. -/
theorem tangentSpace_Ioi_zero : tangentSpace (Set.Ioi (0 : ℝ)) 0 = ⊤ :=
  tangentSpace_eq_top_of_mem_closure_diff (by rw [closure_Ioi]; simp) (by simp)

/-- At a point outside the closure of `M` the value is zero. -/
theorem tangentSpace_eq_bot_of_notMem {M : Set E} {x : E} (hx : x ∉ closure M) :
    tangentSpace M x = ⊥ :=
  tangentSpace_eq_bot_of_notMem_closure hx

/-- At the centre of the unit circle, which is not on the circle, the value is zero. -/
theorem tangentSpace_circle_centre :
    tangentSpace {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1} 0 = ⊥ := by
  refine tangentSpace_eq_bot_of_notMem_closure ?_
  rw [(isClosed_eq (by fun_prop) continuous_const).closure_eq]
  simp

/-- Without completeness the kernels need not coincide: some normed space has a set with two local
defining submersions at one of its points, the derivatives of which have different kernels.  The
value is then the intersection, here zero, the tangent space of a point. -/
theorem exists_ker_ne_of_not_completeSpace :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (M : Set E) (G : Type)
      (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (F : E → G) (x : E),
      x ∈ M ∧ IsLocalDefiningSubmersion M x F ∧ IsLocalDefiningSubmersion M x (fun y : E => y - x) ∧
        LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) ≠
          LinearMap.ker (fderiv ℝ (fun y : E => y - x) x : E →ₗ[ℝ] E) ∧
        tangentSpace M x = ⊥ :=
  exists_isLocalDefiningSubmersion_ker_ne

end TangentSpaceSanity

end HigherBord
