import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Tests for the vertical tangent spaces of a family over the extended simplex

For the family of boxes every vector of `ℝ^r × ℝ^d` is vertical; for a point that moves with the
parameter none is, although the family has a tangent line; for a line of slope `2` in the plane
that moves with the parameter, the vertical vectors are those of slope `2`.  The vertical tangent
space is the kernel of the projection to the simplex on the tangent space.  The vertical tangent
spaces of an `l`-simplex of the space of `n`-dimensional embedded bordisms have dimension `n`,
and the tangent spaces of the family have `l` dimensions more.  Over a point,
`l = 0`, the vertical tangent space is the tangent space of the bordism.  The spaces are unchanged
by the structure maps of the spaces of bordisms.  Off the family the values are those of the
convention: the whole space at the points of the closure, zero outside the closure.
-/

namespace HigherBord

namespace VerticalSpaceSanity

open scoped Topology

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-! ### Values -/

/-- At each of its points, the vertical tangent space of the family of boxes times `ℝ^r` is the
whole of `ℝ^r × ℝ^d`. -/
theorem verticalSpace_box_eq_top (I : ∀ i : Fin d, IntSimplex (k i) l) (x : Total r d l)
    (hx : x.2 ∈ boxFamily I) :
    verticalSpace (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hmem : x.toAmbient ∈ Total.toAmbient '' (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) :=
    ⟨x, hx, rfl⟩
  change _ ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker (isLocalEquation_box I x hx) hmem, fderiv_simplexSum_sub]
  exact (Ambient.simplexSum_eq_zero_iff _).2 (by
    rw [mem_simplexDirection]
    simp)

/-- The two affine equations of a point of the line that moves with the first coordinate of the
parameter, inside `ℝ^1 × ℝ^0 × ℝ^2`. -/
def movingEquation : Ambient 1 0 1 →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun e := ![e.1 0 - e.2.2 0, e.2.2 0 + e.2.2 1]
  map_add' e e' := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c e := by
    ext i
    fin_cases i <;> simp <;> ring

/-- A family of points of the line that moves with the parameter, `u = s_0`, has no vertical
tangent vector but the zero vector, although it is a curve with a tangent line at each point. -/
theorem verticalSpace_movingPoint (x : Total 1 0 1) (hx : x.1 0 = x.2.2.1 0) :
    verticalSpace {y : Total 1 0 1 | y.1 0 = y.2.2.1 0} x = ⊥ := by
  have hL : Function.Surjective (LinearMap.toContinuousLinearMap movingEquation) := by
    intro y
    refine ⟨(fun _ => y 0, 0, ![0, y 1]), ?_⟩
    ext i
    fin_cases i <;> simp [movingEquation]
  have hset : Total.toAmbient '' {y : Total 1 0 1 | y.1 0 = y.2.2.1 0} ∩ Set.univ =
      {e | LinearMap.toContinuousLinearMap movingEquation e = ![0, 1]} ∩ Set.univ := by
    ext e
    simp only [Set.inter_univ, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsum := y.2.2.2
      rw [Fin.sum_univ_two] at hsum
      ext i
      fin_cases i
      · simp [movingEquation, Total.toAmbient, hy]
      · simpa [movingEquation, Total.toAmbient] using hsum
    · intro he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp [movingEquation] at h0 h1
      refine ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_two]; exact h1⟩), ?_, rfl⟩
      change e.1 0 = e.2.2 0
      linarith
  have hF := isLocalEquation_affine (LinearMap.toContinuousLinearMap movingEquation) ![0, 1] hL
    isOpen_univ (Set.mem_univ x.toAmbient) hset
  rw [eq_bot_iff]
  intro v hv
  have hv' : (v.1, v.2, (0 : Fin 2 → ℝ)) ∈
      tangentSpace (Total.toAmbient '' {y : Total 1 0 1 | y.1 0 = y.2.2.1 0}) x.toAmbient := hv
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker] at hv'
  have h0 := congrFun hv' 0
  simp [movingEquation] at h0
  rw [Submodule.mem_bot]
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  rw [Subsingleton.elim i 0]
  exact h0

/-- The two affine equations of a line in the plane that moves with the first coordinate of the
parameter, inside `ℝ^1 × ℝ^1 × ℝ^2`. -/
def movingLineEquation : Ambient 1 1 1 →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun e := ![e.2.1 0 - 2 * e.1 0 - e.2.2 0, e.2.2 0 + e.2.2 1]
  map_add' e e' := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c e := by
    ext i
    fin_cases i <;> simp <;> ring

/-- A family of lines of slope `2` in the plane that moves with the parameter, `w = 2 u + s_0`:
its vertical tangent space at each point is the line of slope `2`, the tangent line of the member
of the family through the point; the motion of the family does not enter. -/
theorem mem_verticalSpace_movingLine (x : Total 1 1 1) (hx : x.2.1 0 = 2 * x.1 0 + x.2.2.1 0)
    (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace {y : Total 1 1 1 | y.2.1 0 = 2 * y.1 0 + y.2.2.1 0} x ↔
      v.2 0 = 2 * v.1 0 := by
  have hL : Function.Surjective (LinearMap.toContinuousLinearMap movingLineEquation) := by
    intro y
    refine ⟨(0, fun _ => y 0, ![0, y 1]), ?_⟩
    ext i
    fin_cases i <;> simp [movingLineEquation]
  have hset : Total.toAmbient '' {y : Total 1 1 1 | y.2.1 0 = 2 * y.1 0 + y.2.2.1 0} ∩
      Set.univ =
      {e | LinearMap.toContinuousLinearMap movingLineEquation e = ![0, 1]} ∩ Set.univ := by
    ext e
    simp only [Set.inter_univ, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsum := y.2.2.2
      rw [Fin.sum_univ_two] at hsum
      ext i
      fin_cases i
      · simp [movingLineEquation, Total.toAmbient, hy]
      · simpa [movingLineEquation, Total.toAmbient] using hsum
    · intro he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp [movingLineEquation] at h0 h1
      refine ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_two]; exact h1⟩), ?_, rfl⟩
      change e.2.1 0 = 2 * e.1 0 + e.2.2 0
      linarith
  have hF := isLocalEquation_affine (LinearMap.toContinuousLinearMap movingLineEquation) ![0, 1]
    hL isOpen_univ (Set.mem_univ x.toAmbient) hset
  change (v.1, v.2, (0 : Fin 2 → ℝ)) ∈ tangentSpace
    (Total.toAmbient '' {y : Total 1 1 1 | y.2.1 0 = 2 * y.1 0 + y.2.2.1 0}) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
  constructor
  · intro hv
    have h0 := congrFun hv 0
    simp [movingLineEquation] at h0
    linarith
  · intro hv
    ext i
    fin_cases i <;> simp [movingLineEquation, hv]

/-! ### The kernel of the projection to the simplex -/

/-- The vertical tangent space is the kernel of the derivative of the projection to the simplex
on the tangent space of the family: put into `ℝ^r × ℝ^d × ℝ^(l+1)` by `(u, w) ↦ (u, w, 0)`, it
consists of the tangent vectors whose simplex component vanishes. -/
theorem map_verticalSpace_eq (M : Set (Total r d l)) (x : Total r d l) :
    (verticalSpace M x).map
        (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) =
      tangentSpace (Total.toAmbient '' M) x.toAmbient ⊓ LinearMap.ker (simplexProj r d l) := by
  have hrg : LinearMap.range
      (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)) :
        (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] Ambient r d l) = LinearMap.ker (simplexProj r d l) := by
    ext e
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro he
      have he' : e.2.2 = 0 := he
      exact ⟨(e.1, e.2.1), Prod.ext rfl (Prod.ext rfl he'.symm)⟩
  unfold verticalSpace
  rw [Submodule.map_comap_eq, hrg, inf_comm]

/-! ### The dimension -/

/-- The vertical tangent spaces of an `l`-simplex of the space of `n`-dimensional embedded
bordisms have dimension `n`: the family is a submanifold of dimension `n + l` that is submersed
onto the `l`-dimensional extended simplex. -/
theorem finrank_verticalSpace_eq (σ : PBordSimplex r n d k l) {x : Total r d l} (hx : x ∈ σ.M) :
    Module.finrank ℝ (verticalSpace σ.M x) = n :=
  σ.finrank_verticalSpace hx

/-- The tangent space of an `l`-simplex of the space of embedded bordisms at one of its points
is larger than the vertical tangent space by the `l` directions of the simplex, onto which the
family is submersed. -/
theorem finrank_tangentSpace_eq (σ : PBordSimplex r n d k l) {x : Total r d l} (hx : x ∈ σ.M) :
    Module.finrank ℝ (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient) =
      Module.finrank ℝ (verticalSpace σ.M x) + l := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  obtain ⟨⟨c, F, hc, hF⟩, -⟩ :=
    (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (σ.submersion x hx)
  rw [tangentSpace_eq_ker hF hx', σ.finrank_verticalSpace hx]
  have h1 := hF.finrank_ker_add
  rw [finrank_ambient] at h1 hc
  omega

/-! ### Over a point -/

/-- The only point of the extended simplex `|Δ^0|_e` has coordinate one. -/
theorem extSimplex_zero_val (s : ExtSimplex 0) : s.1 = fun _ => 1 := by
  funext i
  have h := s.2
  rw [Fin.sum_univ_one] at h
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  exact h

/-- Over a point, `l = 0`, the vertical tangent space of `M` is the tangent space of the bordism
itself, the image of `M` in `ℝ^r × ℝ^d`, wherever both sets have local equations. -/
theorem verticalSpace_eq_tangentSpace_of_zero {M : Set (Total r d 0)} {x : Total r d 0}
    (hx : x ∈ M) {c : ℕ} {F : Ambient r d 0 → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' M) x.toAmbient F) {c' : ℕ}
    {G : (Fin r → ℝ) × (Fin d → ℝ) → Fin c' → ℝ}
    (hG : IsLocalEquation ((fun y : Total r d 0 => (y.1, y.2.1)) '' M) (x.1, x.2.1) G) :
    verticalSpace M x = tangentSpace ((fun y : Total r d 0 => (y.1, y.2.1)) '' M) (x.1, x.2.1) := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  have hp : (x.1, x.2.1) ∈ (fun y : Total r d 0 => (y.1, y.2.1)) '' M := ⟨x, hx, rfl⟩
  apply le_antisymm
  · intro v hv
    have hv' : (v.1, v.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient := hv
    rw [tangentSpace_eq_ker hF hx'] at hv'
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hx' (by simpa using hv')
    have hL : HasDerivAt (fun t => ((γ t).1, (γ t).2.1))
        (((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin 1 → ℝ))).prod
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin 1 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin 1 → ℝ)))))
          (v.1, v.2, (0 : Fin 1 → ℝ))) 0 :=
      (ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin 1 → ℝ))).prod
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin 1 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin 1 → ℝ)))))).comp_hasDerivAt
              0 hγ
    refine mem_tangentSpace_of_hasDerivAt (γ := fun t => ((γ t).1, (γ t).2.1)) hL ?_ ?_
    · rw [h0]
      rfl
    · filter_upwards [hM] with t ht
      obtain ⟨y, hy, hyt⟩ := ht
      exact ⟨y, hy, by rw [← hyt]; rfl⟩
  · intro v hv
    rw [tangentSpace_eq_ker hG hp] at hv
    obtain ⟨δ, hδ, h0, hN⟩ := hG.exists_curve hp (by simpa using hv)
    have hJ : HasDerivAt (fun t => (((δ t).1, (δ t).2, fun _ => 1) : Ambient r d 0))
        (((ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
          (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin 1 → ℝ))) v) 0 := by
      have h1 := ((ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
          (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin 1 → ℝ)))).comp_hasDerivAt 0 hδ).add_const
            ((0, 0, fun _ => 1) : Ambient r d 0)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp
    refine mem_tangentSpace_of_hasDerivAt (γ := fun t => (((δ t).1, (δ t).2, fun _ => 1) :
      Ambient r d 0)) hJ ?_ ?_
    · change ((δ 0).1, (δ 0).2, fun _ => 1) = x.toAmbient
      rw [h0]
      exact Prod.ext rfl (Prod.ext rfl (extSimplex_zero_val x.2.2).symm)
    · filter_upwards [hN] with t ht
      obtain ⟨y, hy, hyt⟩ := ht
      refine ⟨y, hy, ?_⟩
      rw [← hyt]
      exact Prod.ext rfl (Prod.ext rfl (extSimplex_zero_val y.2.2))

/-! ### Structure maps -/

/-- Pulling a family of embedded bordisms back along a map of extended simplices does not change
its vertical tangent spaces. -/
theorem verticalSpace_spatial_eq (σ : PBordSimplex r n d k l) (f : Fin (m + 1) → Fin (l + 1))
    (x : Total r d m) (hx : Total.map f x ∈ σ.M) :
    verticalSpace (Total.map f ⁻¹' σ.M) x = verticalSpace σ.M (Total.map f x) :=
  σ.verticalSpace_spatial f x hx

/-- Cutting a family down to the part over a family of boxes does not change its vertical tangent
spaces at the points over these boxes. -/
theorem verticalSpace_inter_box_eq (M : Set (Total r d l)) (I : ∀ i : Fin d, IntSimplex (k i) l)
    {x : Total r d l} (hx : x.2 ∈ boxFamily I) :
    verticalSpace (M ∩ Prod.snd ⁻¹' boxFamily I) x = verticalSpace M x :=
  verticalSpace_inter_box M I hx

/-! ### The convention off the family -/

/-- At a point of the closure of the family `M` that is not in `M` the value is the whole of
`ℝ^r × ℝ^d`. -/
theorem verticalSpace_eq_top_of_mem_closure_of_notMem {M : Set (Total r d l)} {x : Total r d l}
    (hx : x ∈ closure M) (hxM : x ∉ M) : verticalSpace M x = ⊤ := by
  have h : tangentSpace (Total.toAmbient '' M) x.toAmbient = ⊤ := by
    refine tangentSpace_eq_top_of_mem_closure_diff ?_ ?_
    · rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image] at hx
      exact hx
    · rintro ⟨y, hy, hyx⟩
      exact hxM (Total.toAmbient_injective hyx ▸ hy)
  rw [eq_top_iff]
  intro v _
  change _ ∈ tangentSpace _ _
  rw [h]
  trivial

/-- At a point outside the closure of the family `M` the value is zero. -/
theorem verticalSpace_eq_bot_of_notMem_closure {M : Set (Total r d l)} {x : Total r d l}
    (hx : x ∉ closure M) : verticalSpace M x = ⊥ := by
  have h : tangentSpace (Total.toAmbient '' M) x.toAmbient = ⊥ := by
    refine tangentSpace_eq_bot_of_notMem_closure ?_
    rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image] at hx
    exact hx
  rw [eq_bot_iff]
  intro v hv
  have hv' : (v.1, v.2, (0 : Fin (l + 1) → ℝ)) ∈
      tangentSpace (Total.toAmbient '' M) x.toAmbient := hv
  rw [h, Submodule.mem_bot] at hv'
  rw [Submodule.mem_bot]
  exact Prod.ext (show v.1 = 0 from congrArg Prod.fst hv')
    (show v.2 = 0 from congrArg (fun p => p.2.1) hv')

end VerticalSpaceSanity

end HigherBord
