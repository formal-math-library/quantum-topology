import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Framed surfaces cut out by one equation

A smooth function `G` on `ℝ × ℝ^2`, the space of a height `v` and two box coordinates, cuts out a
surface in the box spanned by intervals in the two directions.  When the surface is bounded, the
derivative of `G` vanishes nowhere on it and the cuts are transversal, it is a bordism embedded in
`ℝ^1 × ℝ^2`, and a continuous family of linear maps to `ℝ^2` that are injective on the kernels of
the derivative of `G` frames it.  The folded strips and the cap and the saddle between them are of
this form, for quadratic functions `G`.

## Main definitions

* `HigherBord.CutsOutSurface I G`: the conditions on `G`.
* `HigherBord.PBordSimplex.levelSurface`, `HigherBord.StrSimplex.levelSurface`: the surface and
  the framed surface.
* `HigherBord.foldQuadric a b e f`: the quadratic functions of the strips, the cap and the saddle.
-/

open CategoryTheory Bundle

open scoped ContDiff Topology

namespace HigherBord

variable {k : Fin 2 → ℕ} {I : ∀ i : Fin 2, IntSimplex (k i) 0}
  {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ}

/-- The zero set of `G` in the box spanned by the intervals `I`, over the extended `0`-simplex. -/
def levelSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0) (G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ) :
    Set (Total 1 2 0) :=
  {x | G (x.1, x.2.1) = 0 ∧ x.2 ∈ boxFamily I}

/-- The two equations of the zero set of `G` in the ambient vector space. -/
def levelSurfaceEquation (G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ) (e : Ambient 1 2 0) : Fin 2 → ℝ :=
  ![G (e.1, e.2.1), e.2.2 0 - 1]

/-- The hypotheses on an equation `G` under which its zero set in the box of `I` is a bordism
(`HigherBord.PBordSimplex.levelSurface`): `G` is smooth, the height is bounded on the zero
set, the derivative of `G` vanishes nowhere there, and over the intervals in the direction `i` every
vector of box coordinates from `i` on is the shadow of a vector that the derivative kills.  These are sufficient conditions, not the definition of a bordism, and not every
bordism arises so. -/
def CutsOutSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0)
    (G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧ (∃ R : ℝ, ∀ x ∈ levelSurface I G, |x.1 0| ≤ R) ∧
    (∀ x ∈ levelSurface I G, ∃ u, fderiv ℝ G (x.1, x.2.1) u ≠ 0) ∧
    ∀ i j, ∀ x ∈ levelSurface I G, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∀ w : Fin 2 → ℝ, ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
        fderiv ℝ G (x.1, x.2.1) u = 0 ∧ ∀ m, i ≤ m → u.2 m = w m

/-- An equation that cuts out a surface is smooth. -/
theorem CutsOutSurface.contDiff (h : CutsOutSurface I G) : ContDiff ℝ ∞ G := h.1

/-- The zero set of an equation that cuts out a surface has bounded height. -/
theorem CutsOutSurface.bounded (h : CutsOutSurface I G) :
    ∃ R : ℝ, ∀ x ∈ levelSurface I G, |x.1 0| ≤ R := h.2.1

/-- An equation that cuts out a surface is regular on its zero set. -/
theorem CutsOutSurface.regular (h : CutsOutSurface I G) :
    ∀ x ∈ levelSurface I G, ∃ u, fderiv ℝ G (x.1, x.2.1) u ≠ 0 := h.2.2.1

/-- Over the intervals in the direction `i` the box coordinates from `i` on are free on the
surface. -/
theorem CutsOutSurface.cut (h : CutsOutSurface I G) :
    ∀ i j, ∀ x ∈ levelSurface I G, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∀ w : Fin 2 → ℝ, ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
        fderiv ℝ G (x.1, x.2.1) u = 0 ∧ ∀ m, i ≤ m → u.2 m = w m := h.2.2.2

/-- The derivative of the two equations of a zero set. -/
theorem fderiv_levelSurfaceEquation (hG : ContDiff ℝ ∞ G) (x e : Ambient 1 2 0) :
    fderiv ℝ (levelSurfaceEquation G) x e =
      ![fderiv ℝ G (x.1, x.2.1) (e.1, e.2.1), e.2.2 0] := by
  have hd : ContDiff ℝ ∞ (levelSurfaceEquation G) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hG.comp (contDiff_fst.prodMk contDiff_snd.fst)
    · show ContDiff ℝ ∞ fun e : Ambient 1 2 0 => e.2.2 0 - 1
      fun_prop
  refine fderiv_apply_eq_of_forall_hasDerivAt_line (hd.differentiable (by simp) x) fun i => ?_
  fin_cases i
  · have h1 : HasFDerivAt G (fderiv ℝ G (x.1, x.2.1)) (x.1, x.2.1) :=
      ((hG.differentiable (by simp)) _).hasFDerivAt
    exact h1.hasLineDerivAt (e.1, e.2.1)
  · have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)).sub_const 1
    exact hs

/-- The two equations are a local equation of the zero set at each of its points. -/
theorem CutsOutSurface.isLocalEquation (h : CutsOutSurface I G) {x : Total 1 2 0}
    (hx : x ∈ levelSurface I G) :
    IsLocalEquation (Total.toAmbient '' levelSurface I G) x.toAmbient (levelSurfaceEquation G) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine ⟨?_, ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · exact h.contDiff.comp (contDiff_fst.prodMk contDiff_snd.fst)
    · show ContDiff ℝ ∞ fun e : Ambient 1 2 0 => e.2.2 0 - 1
      fun_prop
  · intro y
    obtain ⟨u, hu⟩ := h.regular x hx
    refine ⟨((y 0 / fderiv ℝ G (x.1, x.2.1) u) • u.1,
      (y 0 / fderiv ℝ G (x.1, x.2.1) u) • u.2, fun _ => y 1), ?_⟩
    rw [fderiv_levelSurfaceEquation h.contDiff]
    funext i
    fin_cases i
    · show fderiv ℝ G (x.1, x.2.1) ((y 0 / fderiv ℝ G (x.1, x.2.1) u) • u) = y 0
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
    · rfl
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have hsum : y.2.2.1 0 = 1 := by
        have := y.2.2.2
        rwa [Fin.sum_univ_one] at this
      funext i
      fin_cases i
      · exact hy.1
      · show y.2.2.1 0 - 1 = 0
        rw [hsum, sub_self]
    · rintro ⟨h1, h2⟩
      have h0 : G (e.1, e.2.1) = 0 := congrFun h1 0
      have hs : e.2.2 0 - 1 = 0 := congrFun h1 1
      let z : Total 1 2 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨h0, (hW z).1 h2⟩, rfl⟩, h2⟩

/-- The zero set of `G` is bounded in the direction of the height. -/
theorem CutsOutSurface.isBounded_fst (h : CutsOutSurface I G) :
    Bornology.IsBounded (Prod.fst '' levelSurface I G) := by
  obtain ⟨R, hR⟩ := h.bounded
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := R)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hR x hx))]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact hR x hx

/-- The zero set of `G` is closed over the box. -/
theorem CutsOutSurface.mem_of_mem_closure (h : CutsOutSurface I G) {x : Total 1 2 0}
    (hx : x ∈ closure (levelSurface I G)) (hbox : x.2 ∈ boxFamily I) : x ∈ levelSurface I G := by
  have hcl : IsClosed {y : Total 1 2 0 | G (y.1, y.2.1) = 0} :=
    isClosed_eq (h.contDiff.continuous.comp (by unfold Total; fun_prop)) continuous_const
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The bordism cut out by `G` in the box of `I`. -/
def PBordSimplex.levelSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0)
    (G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ) (h : CutsOutSurface I G) : PBordSimplex 1 2 2 k 0 where
  I := I
  M := HigherBord.levelSurface I G
  subset_box _ hx := hx.2
  isBounded := h.isBounded_fst
  isClosed _ hx hbox := h.mem_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded h.isBounded_fst
      (fun _ hx hbox => h.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, levelSurfaceEquation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).simplexProj_mem hx he, fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, 2, levelSurfaceEquation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
    · obtain ⟨u, hu, hw'⟩ :=
        h.cut i j x hx h1 h2 fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      refine ⟨(u.1, u.2, 0), ?_, Prod.ext (funext fun m => ?_)
        (eq_zero_of_mem_simplexDirection_zero hw.2).symm⟩
      · rw [fderiv_levelSurfaceEquation h.contDiff]
        funext a
        fin_cases a
        · exact hu
        · rfl
      · exact (hw' m.1 m.2).trans (dif_pos m.2)

/-- A vector is tangent to the zero set exactly when the derivative of `G` kills it. -/
theorem CutsOutSurface.mem_verticalSpace (h : CutsOutSurface I G) {x : Total 1 2 0}
    (hx : x ∈ HigherBord.levelSurface I G) (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    u ∈ verticalSpace (HigherBord.levelSurface I G) x ↔ fderiv ℝ G (x.1, x.2.1) u = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' HigherBord.levelSurface I G := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' HigherBord.levelSurface I G) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (h.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_levelSurfaceEquation h.contDiff]
  constructor
  · exact fun hu => congrFun hu 0
  · intro hu
    funext i
    fin_cases i
    · exact hu
    · rfl

/-- The tangent spaces of the zero set are planes. -/
theorem CutsOutSurface.finrank_verticalSpace (h : CutsOutSurface I G) {x : Total 1 2 0}
    (hx : x ∈ HigherBord.levelSurface I G) :
    Module.finrank ℝ (verticalSpace (HigherBord.levelSurface I G) x) = 2 := by
  obtain ⟨u₀, hu₀⟩ := h.regular x hx
  have heq : verticalSpace (HigherBord.levelSurface I G) x =
      LinearMap.ker (fderiv ℝ G (x.1, x.2.1) : ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ) := by
    ext u
    rw [h.mem_verticalSpace hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hne : (fderiv ℝ G (x.1, x.2.1) : ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ) ≠ 0 := fun h0 =>
    hu₀ (LinearMap.congr_fun h0 u₀)
  have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [heq]
  simp [Module.finrank_prod] at hsum
  omega

/-- The linear isomorphisms of the tangent planes with `ℝ^2` given by linear maps that are
injective on them. -/
noncomputable def CutsOutSurface.triv (h : CutsOutSurface I G)
    (L : HigherBord.levelSurface I G →
      ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : HigherBord.levelSurface I G) u, fderiv ℝ G (x.1.1, x.1.2.1) u = 0 →
      L x u = 0 → u = 0) (x : HigherBord.levelSurface I G) :
    verticalSpace (HigherBord.levelSurface I G) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofBijective ((L x).comp (Submodule.subtype _))
    (by
      have hinj : Function.Injective
          ((L x).comp (verticalSpace (HigherBord.levelSurface I G) x.1).subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        exact Subtype.ext (hL x u.1 ((h.mem_verticalSpace x.2 u.1).1 u.2) hu)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [h.finrank_verticalSpace x.2, finrank_euclideanSpace_fin])).1 hinj⟩)

/-- The surface cut out by `G`, framed by the linear maps `L`. -/
noncomputable def StrSimplex.levelSurface (I : ∀ i : Fin 2, IntSimplex (k i) 0)
    (G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ) (h : CutsOutSurface I G)
    (L : HigherBord.levelSurface I G →
      ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : HigherBord.levelSurface I G) u, fderiv ℝ G (x.1.1, x.1.2.1) u = 0 →
      L x u = 0 → u = 0)
    (hc : Continuous fun p : HigherBord.levelSurface I G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      L p.1 p.2) :
    StrSimplex (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      1 2 2 k 0 :=
  StrSimplex.ofContinuous (PBordSimplex.levelSurface I G h) (fun _ => PUnit.unit) continuous_const
    (fun x => h.triv L hL x)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin 2))).continuous_iff.2
        (continuous_const.prodMk (hc.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
            (continuous_snd.comp continuous_subtype_val)))))

/-- The triples of the graph of a framed surface cut out by `G`. -/
theorem StrSimplex.mem_graphInf_levelSurface (h : CutsOutSurface I G)
    (L : HigherBord.levelSurface I G →
      ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ (x : HigherBord.levelSurface I G) u, fderiv ℝ G (x.1.1, x.1.2.1) u = 0 →
      L x u = 0 → u = 0)
    (hc : Continuous fun p : HigherBord.levelSurface I G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      L p.1 p.2)
    (z : GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      2 0) :
    z ∈ (StrSimplex.levelSurface I G h L hL hc).graphInf ↔
      ∃ (x : Total 1 2 0) (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) (hx : x ∈ HigherBord.levelSurface I G),
        fderiv ℝ G (x.1, x.2.1) u = 0 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, L ⟨x, hx⟩ u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (h.mem_verticalSpace q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (h.mem_verticalSpace hx u).2 hu⟩, rfl⟩

/-! ### Quadrics -/

/-- With `H`, `X`, `Y` the height and the two box coordinates measured from `1/2`, the function
`a H^2 + b X^2 - e X - f Y`. -/
noncomputable def foldQuadric (a b e f : ℝ) (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  a * (p.1 0 - 1 / 2) ^ 2 + b * (p.2 0 - 1 / 2) ^ 2 - e * (p.2 0 - 1 / 2) - f * (p.2 1 - 1 / 2)

/-- The quadrics are smooth. -/
theorem contDiff_foldQuadric (a b e f : ℝ) : ContDiff ℝ ∞ (foldQuadric a b e f) := by
  unfold foldQuadric
  fun_prop

/-- The derivative of a quadric. -/
theorem fderiv_foldQuadric (a b e f : ℝ) (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ (foldQuadric a b e f) p u =
      2 * a * (p.1 0 - 1 / 2) * u.1 0 + (2 * b * (p.2 0 - 1 / 2) - e) * u.2 0 - f * u.2 1 := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_foldQuadric a b e f).differentiable (by simp) p) ?_
  have h : ∀ c v : ℝ, HasDerivAt (fun s : ℝ => c + s * v - 1 / 2) v 0 := fun c v => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c).sub_const (1 / 2)
  have hH := h (p.1 0) (u.1 0)
  have hX := h (p.2 0) (u.2 0)
  have hY := h (p.2 1) (u.2 1)
  have hd := ((((hH.pow 2).const_mul a).add ((hX.pow 2).const_mul b)).sub (hX.const_mul e)).sub
    (hY.const_mul f)
  exact hd.congr_deriv (by norm_num; ring)

/-- A vector killed by the derivative of a quadric at a point with `H ≠ 0` and with prescribed
box coordinates. -/
theorem exists_fderiv_foldQuadric_eq_zero {a b e f : ℝ} {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (ha : a ≠ 0) (hH : p.1 0 ≠ 1 / 2) (w : Fin 2 → ℝ) :
    ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
      fderiv ℝ (foldQuadric a b e f) p u = 0 ∧ u.2 = w := by
  refine ⟨(fun _ => (f * w 1 - (2 * b * (p.2 0 - 1 / 2) - e) * w 0) /
    (2 * a * (p.1 0 - 1 / 2)), w), ?_, rfl⟩
  have h0 : 2 * a * (p.1 0 - 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ha) (sub_ne_zero.2 hH)
  rw [fderiv_foldQuadric]
  show 2 * a * (p.1 0 - 1 / 2) * (_ / (2 * a * (p.1 0 - 1 / 2))) + _ - _ = (0 : ℝ)
  rw [mul_div_cancel₀ _ h0]
  ring

end HigherBord
