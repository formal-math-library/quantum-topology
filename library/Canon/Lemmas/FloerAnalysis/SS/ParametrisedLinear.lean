/-
The linear algebra behind the universal space of a family of Fredholm maps.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Fredholm maps with parameters

Let `L : X × P → Z` be a surjective continuous linear map whose restriction `D` to `X` is
Fredholm.  We show that the kernel of `L` is complemented and that its projection to the
parameters is Fredholm, with the index of `D`, and surjective exactly when `D` is.  Applied to the
derivative of a parametrised equation, this lets the theorem of Sard and Smale find the
parameters at which the solutions are regular.

## Main results

* `FloerAnalysis.closedComplemented_ker_of_isFredholm_inl`: the kernel of `L` is complemented.
* `FloerAnalysis.isFredholm_paramProjection`: the projection is Fredholm.
* `FloerAnalysis.index_paramProjection`: the projection has the index of `D`.
* `FloerAnalysis.surjective_paramProjection_iff`: it is surjective exactly when `D` is.
-/

open Set Module Topology

namespace FloerAnalysis

variable {X P Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A Fredholm map undoes the quasi-inverse of a package on the essential part of its target. -/
theorem apply_quasiInverse {u : X →L[ℝ] Z} (pkg : u.FredholmPackage) (z : Z) :
    u (pkg.quasiInverse z) = (pkg.decCodom.proj z : Z) := by
  refine (DFunLike.congr_fun pkg.eq_equiv _).trans ?_
  simp [ContinuousLinearMap.FredholmPackage.quasiInverse]

/-- The quasi-inverse of a package undoes the map on the essential part of its source. -/
theorem quasiInverse_apply {u : X →L[ℝ] Z} (pkg : u.FredholmPackage) (x : X) :
    pkg.quasiInverse (u x) = (pkg.decDom.proj x : X) := by
  rw [DFunLike.congr_fun pkg.eq_equiv x]
  simp [ContinuousLinearMap.FredholmPackage.quasiInverse]

/-- Splitting a map on a product at a point. -/
theorem apply_eq_inl_add_inr (L : X × P →L[ℝ] Z) (x : X) (p : P) :
    L (x, p) = L.comp (.inl ℝ X P) x + L.comp (.inr ℝ X P) p := by
  simp [← map_add]

/-- A parameter lifts to the kernel of `L` exactly when `L (0, p)` lies in the range of the
restriction to `X`. -/
theorem range_paramProjection (L : X × P →L[ℝ] Z) :
    ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).range =
      (L.comp (.inl ℝ X P)).range.comap (L.comp (.inr ℝ X P) : P →ₗ[ℝ] Z) := by
  ext p
  simp only [Submodule.mem_comap, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨⟨x, q⟩, hxq⟩, rfl⟩
    refine ⟨-x, ?_⟩
    have h : L.comp (.inl ℝ X P) x + L.comp (.inr ℝ X P) q = 0 := by
      rw [← apply_eq_inl_add_inr]
      exact hxq
    exact (map_neg _ x).trans (neg_eq_of_add_eq_zero_right h)
  · rintro ⟨x, hx⟩
    refine ⟨⟨(-x, p), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    exact (apply_eq_inl_add_inr L (-x) p).trans
      (by rw [map_neg]; exact neg_add_eq_zero.2 hx)

/-- The kernel of the projection to the parameters is that of the restriction to `X`. -/
noncomputable def kerParamProjectionEquiv (L : X × P →L[ℝ] Z) :
    ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).ker ≃ₗ[ℝ] (L.comp (.inl ℝ X P)).ker :=
  LinearEquiv.ofBijective
    (((LinearMap.fst ℝ X P).comp (L.ker.subtype.comp
      ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).ker.subtype)).codRestrict _
      fun v => by
        have h : (v.1.1 : X × P) = (v.1.1.1, 0) := Prod.ext rfl (v.2 : v.1.1.2 = 0)
        have h' : L v.1.1 = 0 := v.1.2
        rw [h] at h'
        exact h')
    ⟨fun v w h => by
      have h1 : v.1.1.1 = w.1.1.1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (Prod.ext h1 ((v.2 : v.1.1.2 = 0).trans
        (w.2 : w.1.1.2 = 0).symm))),
    fun x => ⟨⟨⟨(x.1, 0), x.2⟩, rfl⟩, rfl⟩⟩

/-- The projection of the kernel of a surjective `L` to the parameters is surjective exactly when
the restriction of `L` to `X` is. -/
theorem surjective_paramProjection_iff (L : X × P →L[ℝ] Z) (hL : Function.Surjective L) :
    Function.Surjective ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL) ↔
      Function.Surjective (L.comp (.inl ℝ X P)) := by
  constructor
  · intro h z
    obtain ⟨⟨x, p⟩, hxp⟩ := hL z
    obtain ⟨⟨⟨x', q⟩, hxq⟩, hq⟩ := h p
    have hq' : q = p := hq
    refine ⟨x - x', ?_⟩
    have h0 : L (x', p) = 0 := hq' ▸ hxq
    calc L.comp (.inl ℝ X P) (x - x') = L ((x, p) - (x', p)) := by simp
      _ = z := by rw [map_sub, hxp, h0, sub_zero]
  · intro h p
    have hp : p ∈ ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).range := by
      rw [range_paramProjection]
      exact h _
    exact hp

/-- A surjective map on a product with Fredholm restriction to `X` has a continuous linear right
inverse, hence a complemented kernel. -/
theorem closedComplemented_ker_of_isFredholm_inl (L : X × P →L[ℝ] Z)
    (hL : Function.Surjective L) (hD : (L.comp (.inl ℝ X P)).IsFredholm) :
    L.ker.ClosedComplemented := by
  set D := L.comp (.inl ℝ X P) with hDdef
  obtain ⟨pkg⟩ := hD.nonempty_fredholmPackage
  have := pkg.decCodom.finite_X₀
  set S : Submodule ℝ Z := pkg.decCodom.X₁
  set C : Submodule ℝ Z := pkg.decCodom.X₀
  -- lift a basis of the finite part
  obtain ⟨T, hT⟩ : ∃ T : C →ₗ[ℝ] X × P, ∀ c : C, L (T c) = c := by
    obtain ⟨g, hg⟩ := (L : X × P →ₗ[ℝ] Z).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hL)
    exact ⟨g.comp C.subtype, fun c => LinearMap.congr_fun hg (c : Z)⟩
  let πS : Z →L[ℝ] S := pkg.decCodom.proj
  let πC : Z →L[ℝ] C := C.projectionOntoL S pkg.decCodom.isTopCompl.symm
  let R : Z →L[ℝ] X × P :=
    (ContinuousLinearMap.inl ℝ X P).comp pkg.quasiInverse +
      (LinearMap.toContinuousLinearMap T).comp πC
  have hR : ∀ z, L (R z) = z := by
    intro z
    have h1 : D (pkg.quasiInverse z) = (πS z : Z) := apply_quasiInverse pkg z
    have h2 : ((πS z : Z) + (πC z : Z)) = z :=
      Submodule.projection_add_projection_eq_self pkg.decCodom.isTopCompl.isCompl z
    calc L (R z) = L (ContinuousLinearMap.inl ℝ X P (pkg.quasiInverse z)) + L (T (πC z)) := by
          simp [R, map_add]
      _ = (πS z : Z) + (πC z : Z) := by rw [hT]; exact congrArg (· + _) h1
      _ = z := h2
  refine ⟨(ContinuousLinearMap.id ℝ (X × P) - R.comp L).codRestrict L.ker (fun v => ?_),
    fun v => Subtype.ext ?_⟩
  · simp [hR]
  · have hv : L v.1 = 0 := v.2
    simp [hv]

/-- The projection of the kernel of a surjective map on a product with Fredholm restriction to
`X` to the parameters is Fredholm. -/
theorem isFredholm_paramProjection (L : X × P →L[ℝ] Z)
    (hD : (L.comp (.inl ℝ X P)).IsFredholm) :
    ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).IsFredholm := by
  set D := L.comp (.inl ℝ X P) with hDdef
  set K := L.comp (.inr ℝ X P) with hKdef
  obtain ⟨pkg⟩ := hD.nonempty_fredholmPackage
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  set π := (ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL with hπ
  -- the solutions in the essential part of `X`, and the parameters they lie over
  let E₁ : Submodule ℝ L.ker := pkg.decDom.X₁.comap ((LinearMap.fst ℝ X P).comp L.ker.subtype)
  let F₁ : Submodule ℝ P := D.range.comap (K : P →ₗ[ℝ] Z)
  have hE₁c : IsClosed (E₁ : Set L.ker) :=
    (pkg.decDom.isTopCompl.isClosed).preimage (continuous_fst.comp continuous_subtype_val)
  have hF₁c : IsClosed (F₁ : Set P) := hD.isClosed_range.preimage K.continuous
  have : E₁.CoFG := by
    have h : E₁ = LinearMap.ker ((pkg.decDom.X₁.mkQ.comp (LinearMap.fst ℝ X P)).comp
        L.ker.subtype) := by
      simp only [E₁, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp]
    rw [h]
    have : Module.Finite ℝ (X ⧸ pkg.decDom.X₁) :=
      Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _
        pkg.decDom.isTopCompl.isCompl).symm
    exact Submodule.CoFG.ker _
  have : F₁.CoFG := by
    have h : F₁ = LinearMap.ker (D.range.mkQ.comp (K : P →ₗ[ℝ] Z)) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [h]
    have : Module.Finite ℝ (Z ⧸ D.range) := hD.finite_coker
    exact Submodule.CoFG.ker _
  have hmaps : MapsTo π E₁ F₁ := fun v _ => by
    have h : (v.1 : X × P).2 ∈ π.range := ⟨v, rfl⟩
    rwa [hπ, range_paramProjection] at h
  -- the inverse: solve in the essential part of `X`
  let σ : P →L[ℝ] X × P :=
    (-(pkg.quasiInverse.comp K)).prod (ContinuousLinearMap.id ℝ P)
  have hDQ : ∀ z ∈ D.range, D (pkg.quasiInverse z) = z := by
    intro z hz
    rw [pkg.range_eq] at hz
    rw [apply_quasiInverse]
    simp [Submodule.projectionOntoL_apply_left _ (⟨z, hz⟩ : pkg.decCodom.X₁)]
  have hσ : ∀ p : F₁, σ p ∈ L.ker := fun p => by
    have h := hDQ (K p) p.2
    rw [LinearMap.mem_ker]
    refine (apply_eq_inl_add_inr L _ _).trans ?_
    change D (-(pkg.quasiInverse (K p))) + K p = 0
    rw [map_neg, h, neg_add_cancel]
  have hσX : ∀ p : P, (σ p).1 ∈ pkg.decDom.X₁ := fun p =>
    Submodule.neg_mem _ (Subtype.mem (pkg.equiv.symm (pkg.decCodom.proj (K p))))
  refine .of_isInvertible_restrict hE₁c hF₁c hmaps (.of_inverse
    (g := ((σ.comp F₁.subtypeL).codRestrict L.ker hσ).codRestrict E₁ fun p => hσX p) ?_ ?_)
  · ext p
    rfl
  · refine ContinuousLinearMap.ext fun v => Subtype.ext (Subtype.ext ?_)
    -- injectivity of `D` on the essential part
    obtain ⟨⟨⟨x, p⟩, hxp⟩, hx⟩ := v
    have hx' : x ∈ pkg.decDom.X₁ := hx
    have h : D x + K p = 0 := by
      rw [← apply_eq_inl_add_inr]
      exact hxp
    change ((-(pkg.quasiInverse (K p)), p) : X × P) = (x, p)
    rw [eq_neg_of_add_eq_zero_right h, map_neg, neg_neg]
    rw [quasiInverse_apply]
    simp [Submodule.projectionOntoL_apply_left _ (⟨x, hx'⟩ : pkg.decDom.X₁)]

/-- The projection to the parameters has the index of the restriction to `X`. -/
theorem index_paramProjection (L : X × P →L[ℝ] Z) (hL : Function.Surjective L) :
    LinearMap.index (((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL : L.ker →L[ℝ] P) :
        L.ker →ₗ[ℝ] P) =
      LinearMap.index ((L.comp (.inl ℝ X P) : X →L[ℝ] Z) : X →ₗ[ℝ] Z) := by
  set D := L.comp (.inl ℝ X P) with hDdef
  set K := L.comp (.inr ℝ X P) with hKdef
  let q : P →ₗ[ℝ] Z ⧸ D.range := D.range.mkQ.comp (K : P →ₗ[ℝ] Z)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨z, rfl⟩ := D.range.mkQ_surjective z
    obtain ⟨⟨x, p⟩, rfl⟩ := hL z
    refine ⟨p, (Submodule.Quotient.eq _).2 ⟨-x, ?_⟩⟩
    rw [apply_eq_inl_add_inr]
    change D (-x) = K p - (D x + K p)
    simp
  have hqker : q.ker = ((ContinuousLinearMap.snd ℝ X P).comp L.ker.subtypeL).range := by
    rw [range_paramProjection, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (kerParamProjectionEquiv L).finrank_eq,
    ((Submodule.quotEquivOfEq _ _ hqker.symm).trans (q.quotKerEquivOfSurjective hq)).finrank_eq]

end FloerAnalysis
