import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# Parameters of a family of bordisms near a point where a coordinate is transverse

Let `M` be a family of embedded bordisms over the extended simplex, `x` a point of `M` and `i` a
coordinate of `ℝ^r`.  If some vertical tangent vector of `M` at `x` has a non-zero `i`-th
coordinate, then the level set of the `i`-th coordinate through `x` crosses the fibre of `M`
transversally at `x`, and the points of `M` on this level set lie over a neighbourhood of the
parameter of `x`: the family is submersive over the simplex, and the vertical vector lets one
correct the `i`-th coordinate without leaving the fibre.  For the hyperplane of `ℝ^∞` that
bounds the half-space this says that the coloured boundary of a family of bordisms with
coloured boundary does not end over an interior parameter.

## Main result

* `HigherBord.PBordSimplex.setOf_exists_mem_coord_mem_nhds`: the parameters `s` such that `M`
  has a point over `s` with the `i`-th coordinate of `x` form a neighbourhood of the parameter
  of `x`.
-/

open Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Near a point `x` of a family `M` of embedded bordisms at which some vertical tangent vector
has a non-zero `i`-th coordinate in `ℝ^r`, the points of `M` whose `i`-th coordinate is that of
`x` lie over a neighbourhood of the parameter of `x` in the extended simplex. -/
theorem PBordSimplex.setOf_exists_mem_coord_mem_nhds (σ : PBordSimplex r n d k l)
    {x : Total r d l} (hx : x ∈ σ.M) (i : Fin r) {v : (Fin r → ℝ) × (Fin d → ℝ)}
    (hv : v ∈ verticalSpace σ.M x) (hvi : v.1 i ≠ 0) :
    {s : ExtSimplex l | ∃ y ∈ σ.M, y.1 i = x.1 i ∧ y.2.2 = s} ∈ 𝓝 x.2.2 := by
  obtain ⟨-, c, F, -, hFeq, -, hT⟩ := σ.submersion x hx
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hFeq
  -- the `i`-th coordinate of `ℝ^r`, as a functional on the ambient space
  let P : Ambient r d l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hΦ : HasStrictFDerivAt
      (fun e : Ambient r d l => (F e, P e, Ambient.simplexChart r d l e))
      ((fderiv ℝ F x.toAmbient).prod (P.prod (Ambient.simplexChart r d l))) x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (P.hasStrictFDerivAt.prodMk (Ambient.simplexChart r d l).hasStrictFDerivAt)
  -- the vertical vector, in the ambient space
  have hw₀F : fderiv ℝ F x.toAmbient ((v.1, v.2, 0) : Ambient r d l) = 0 := by
    have h := tangentSpace_le_ker hFeq hv
    simpa using h
  have hrange : ((fderiv ℝ F x.toAmbient).prod (P.prod (Ambient.simplexChart r d l))).range =
      ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, t, w⟩ -
    have hmem : (a, w) ∈
        ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)).range := by
      rw [range_prod_simplexChart hsurj hT]
      trivial
    obtain ⟨e₁, he₁⟩ := hmem
    have h1 : fderiv ℝ F x.toAmbient e₁ = a := congrArg Prod.fst he₁
    have h2 : Ambient.simplexChart r d l e₁ = w := congrArg Prod.snd he₁
    refine ⟨e₁ + ((t - P e₁) / v.1 i) • ((v.1, v.2, 0) : Ambient r d l), Prod.ext ?_
      (Prod.ext ?_ ?_)⟩
    · change fderiv ℝ F x.toAmbient (e₁ + ((t - P e₁) / v.1 i) • (v.1, v.2, 0)) = a
      rw [map_add, map_smul, hw₀F, smul_zero, add_zero, h1]
    · change P (e₁ + ((t - P e₁) / v.1 i) • ((v.1, v.2, 0) : Ambient r d l)) = t
      rw [map_add, map_smul]
      change P e₁ + ((t - P e₁) / v.1 i) • v.1 i = t
      rw [smul_eq_mul, div_mul_cancel₀ _ hvi]
      ring
    · change Ambient.simplexChart r d l
        (e₁ + ((t - P e₁) / v.1 i) • ((v.1, v.2, 0) : Ambient r d l)) = w
      rw [map_add, map_smul, h2]
      have h0 : Ambient.simplexChart r d l ((v.1, v.2, 0) : Ambient r d l) = 0 := by
        funext j
        rfl
      rw [h0, smul_zero, add_zero]
  have hFx : F x.toAmbient = 0 :=
    ((Set.ext_iff.1 hMU x.toAmbient).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, P e, Ambient.simplexChart r d l e)) '' U ∈
      𝓝 ((fun e : Ambient r d l => (F e, P e, Ambient.simplexChart r d l e)) x.toAmbient) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (hU.mem_nhds hxU)
  have hg : Continuous fun s : ExtSimplex l =>
      ((0 : Fin c → ℝ), x.1 i, fun j : Fin l => s.1 (Fin.castSucc j)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun j =>
      (continuous_apply _).comp continuous_subtype_val))
  have hgx : ((0 : Fin c → ℝ), x.1 i, fun j : Fin l => x.2.2.1 (Fin.castSucc j)) =
      (F x.toAmbient, P x.toAmbient, Ambient.simplexChart r d l x.toAmbient) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2.2) (by rw [hgx]; exact hU')]
    with s hs
  obtain ⟨e, heU, hes⟩ := hs
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst hes, heU⟩).1
  exact ⟨y, hy, congrArg (fun q => q.2.1) hes,
    ExtSimplex.ext_castSucc fun j => congrFun (congrArg (fun q => q.2.2) hes) j⟩

end HigherBord
