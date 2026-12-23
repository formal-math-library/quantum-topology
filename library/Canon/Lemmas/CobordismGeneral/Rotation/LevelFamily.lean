import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Bordism.Higher.Framed

/-!
# Families of hypersurfaces cut out by one equation

In every dimension `n` and over every extended simplex, a smooth function on `ℝ × ℝ^n × ℝ^(l+1)`
cuts out a family of hypersurfaces of `ℝ × ℝ^n` in the boxes spanned by intervals. When the family
is bounded in the coordinate of `ℝ`, the derivative along the fibres vanishes nowhere and, over
the intervals of a direction, is seen by the coordinate of `ℝ` and the box coordinates before
that direction, it is a family of embedded bordisms; linear maps to `ℝ^n` that are injective on
the tangent hyperplanes frame it. This is the form of `HigherBord.CutsOutSurface` for families and
for all dimensions.

## Main definitions

* `CobordismGeneral.Rotation.IsLevelFamily I G`: the conditions on the function.
* `CobordismGeneral.Rotation.IsLevelFamily.framed`: the framed family.

## Main results

* `CobordismGeneral.Rotation.IsLevelFamily.mem_graphInf_framed`: the graph of the framed family.
-/

open CategoryTheory Bundle Module
open HigherBord
open scoped ContDiff Topology

namespace CobordismGeneral.Rotation

variable {n l : ℕ} {k : Fin n → ℕ} {I : ∀ i : Fin n, IntSimplex (k i) l}
  {G : Ambient 1 n l → ℝ}

/-- The zero set of `G` in the boxes spanned by the intervals `I`. -/
def levelSet (I : ∀ i : Fin n, IntSimplex (k i) l) (G : Ambient 1 n l → ℝ) : Set (Total 1 n l) :=
  {x | G x.toAmbient = 0 ∧ x.2 ∈ boxFamily I}

/-- The derivative of `G` along the fibre at a point, a linear form on `ℝ × ℝ^n`. -/
noncomputable def fibreForm (G : Ambient 1 n l → ℝ) (x : Total 1 n l) :
    ((Fin 1 → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  (fderiv ℝ G x.toAmbient).toLinearMap.comp
    (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)))

/-- The value of the derivative along the fibre. -/
theorem fibreForm_apply (G : Ambient 1 n l → ℝ) (x : Total 1 n l)
    (u : (Fin 1 → ℝ) × (Fin n → ℝ)) :
    fibreForm G x u = fderiv ℝ G x.toAmbient (u.1, u.2, 0) :=
  rfl

/-- The conditions under which the zero set of `G` in the boxes of `I` is a family of bordisms:
`G` is smooth, the zero set is bounded in the coordinate of `ℝ`, the derivative along the fibres
vanishes nowhere on it, and at a point over an interval of the direction `i` it does not vanish
on the vectors without box coordinates from `i` on. -/
structure IsLevelFamily (I : ∀ i : Fin n, IntSimplex (k i) l) (G : Ambient 1 n l → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  bounded : ∃ C : ℝ, ∀ x ∈ levelSet I G, |x.1 0| ≤ C
  regular : ∀ x ∈ levelSet I G, ∃ u, fibreForm G x u ≠ 0
  cut : ∀ i j, ∀ x ∈ levelSet I G, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
    ∃ u, fibreForm G x u ≠ 0 ∧ ∀ m, i ≤ m → u.2 m = 0

/-- The two equations of the zero set in the ambient vector space. -/
def levelEquation (G : Ambient 1 n l → ℝ) (e : Ambient 1 n l) : Fin 2 → ℝ :=
  ![G e, Ambient.simplexSum 1 n l e 0 - 1]

namespace IsLevelFamily

variable (h : IsLevelFamily I G)

include h in
/-- The derivative of the two equations. -/
theorem fderiv_levelEquation (x e : Ambient 1 n l) :
    fderiv ℝ (levelEquation G) x e = ![fderiv ℝ G x e, Ambient.simplexSum 1 n l e 0] := by
  let S : Ambient 1 n l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (Ambient.simplexSum 1 n l)
  let D : Ambient 1 n l →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![fderiv ℝ G x, S]
  have hD : HasFDerivAt (levelEquation G) D x := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact ((h.contDiff.differentiable (by simp)) x).hasFDerivAt
    · exact (S.hasFDerivAt).sub_const 1
  rw [hD.fderiv]
  funext i
  fin_cases i <;> rfl

include h in
/-- The equations are smooth. -/
theorem contDiff_levelEquation : ContDiff ℝ ∞ (levelEquation G) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h.contDiff
  · show ContDiff ℝ ∞ fun e => Ambient.simplexSum 1 n l e 0 - 1
    exact ((contDiff_apply ℝ ℝ 0).comp (Ambient.simplexSum 1 n l).contDiff).sub contDiff_const

include h in
/-- A vector of the total space corrected by a vector of the fibre is killed by the equations. -/
theorem exists_fderiv_eq_zero {x : Total 1 n l} {u : (Fin 1 → ℝ) × (Fin n → ℝ)}
    (hu : fibreForm G x u ≠ 0) (e : Ambient 1 n l) (he : e.2.2 ∈ simplexDirection l) :
    ∃ c : ℝ, fderiv ℝ (levelEquation G) x.toAmbient (e + c • (u.1, u.2, 0)) = 0 := by
  refine ⟨-(fderiv ℝ G x.toAmbient e / fibreForm G x u), ?_⟩
  rw [h.fderiv_levelEquation]
  funext a
  fin_cases a
  · show fderiv ℝ G x.toAmbient (e + _ • ((u.1, u.2, 0) : Ambient 1 n l)) = 0
    rw [map_add, map_smul, ← fibreForm_apply, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hu,
      add_neg_cancel]
  · show Ambient.simplexSum 1 n l (e + _ • ((u.1, u.2, 0) : Ambient 1 n l)) 0 = 0
    rw [(Ambient.simplexSum_eq_zero_iff _).2]
    · rfl
    · simpa using he

include h in
/-- The equations are local equations of the zero set at each of its points. -/
theorem isLocalEquation {x : Total 1 n l} (hx : x ∈ levelSet I G) :
    IsLocalEquation (Total.toAmbient '' levelSet I G) x.toAmbient (levelEquation G) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine ⟨h.contDiff_levelEquation, ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · intro y
    obtain ⟨u, hu⟩ := h.regular x hx
    let e₀ : Ambient 1 n l := (0, 0, Pi.single 0 (y 1))
    refine ⟨e₀ + ((y 0 - fderiv ℝ G x.toAmbient e₀) / fibreForm G x u) • (u.1, u.2, 0), ?_⟩
    rw [h.fderiv_levelEquation]
    funext a
    fin_cases a
    · show fderiv ℝ G x.toAmbient (e₀ + _ • ((u.1, u.2, 0) : Ambient 1 n l)) = y 0
      rw [map_add, map_smul, ← fibreForm_apply, smul_eq_mul, div_mul_cancel₀ _ hu, add_sub_cancel]
    · show Ambient.simplexSum 1 n l (e₀ + _ • ((u.1, u.2, 0) : Ambient 1 n l)) 0 = y 1
      rw [Ambient.simplexSum_apply]
      simp [e₀]
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      funext a
      fin_cases a
      · exact hy.1
      · show Ambient.simplexSum 1 n l y.toAmbient 0 - 1 = 0
        rw [Ambient.simplexSum_apply]
        exact sub_eq_zero.2 y.2.2.2
    · rintro ⟨h1, h2⟩
      have h0 : G e = 0 := congrFun h1 0
      have hs : Ambient.simplexSum 1 n l e 0 - 1 = 0 := congrFun h1 1
      rw [Ambient.simplexSum_apply] at hs
      let z : Total 1 n l := (e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 hs⟩)
      exact ⟨⟨z, ⟨h0, (hW z).1 h2⟩, rfl⟩, h2⟩

include h in
/-- The zero set is bounded in the coordinate of `ℝ`. -/
theorem isBounded_fst : Bornology.IsBounded (Prod.fst '' levelSet I G) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := C)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hC x hx))]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact hC x hx

include h in
/-- The zero set is closed over the boxes. -/
theorem mem_of_mem_closure {x : Total 1 n l} (hx : x ∈ closure (levelSet I G))
    (hbox : x.2 ∈ boxFamily I) : x ∈ levelSet I G := by
  have hcl : IsClosed {y : Total 1 n l | G y.toAmbient = 0} :=
    isClosed_eq (h.contDiff.continuous.comp Total.continuous_toAmbient) continuous_const
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The family of bordisms cut out by `G`. -/
def toPBordSimplex : PBordSimplex 1 n n k l where
  I := I
  M := levelSet I G
  subset_box _ hx := hx.2
  isBounded := h.isBounded_fst
  isClosed _ hx hbox := h.mem_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded h.isBounded_fst
      (fun _ hx hbox => h.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, levelEquation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).simplexProj_mem hx he, fun w hw => ?_⟩
    · rw [finrank_ambient]
      ring
    · obtain ⟨u, hu⟩ := h.regular x hx
      obtain ⟨c, hc⟩ := h.exists_fderiv_eq_zero hu (0, 0, w) hw
      exact ⟨_, hc, by simp [simplexProj]⟩
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, 2, levelEquation G, ?_, h.isLocalEquation hx,
      fun e he => (h.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
      ring
    · obtain ⟨u, hu, hu0⟩ := h.cut i j x hx h1 h2
      obtain ⟨c, hc⟩ := h.exists_fderiv_eq_zero hu
        (0, fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0, w.2) hw.2
      refine ⟨_, hc, Prod.ext (funext fun m => ?_) ?_⟩
      · simp [cutProj, hu0 m.1 m.2, m.2]
      · simp [cutProj]

include h in
/-- A vector is tangent to the fibre exactly when the derivative along the fibre kills it. -/
theorem mem_verticalSpace {x : Total 1 n l} (hx : x ∈ levelSet I G)
    (u : (Fin 1 → ℝ) × (Fin n → ℝ)) :
    u ∈ verticalSpace (levelSet I G) x ↔ fibreForm G x u = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' levelSet I G := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' levelSet I G) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (h.isLocalEquation hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, h.fderiv_levelEquation]
  constructor
  · exact fun hu => congrFun hu 0
  · intro hu
    funext a
    fin_cases a
    · exact hu
    · show Ambient.simplexSum 1 n l (u.1, u.2, 0) 0 = 0
      simp [Ambient.simplexSum_apply]

include h in
/-- The tangent spaces of the fibres have dimension `n`. -/
theorem finrank_verticalSpace {x : Total 1 n l} (hx : x ∈ levelSet I G) :
    finrank ℝ (verticalSpace (levelSet I G) x) = n := by
  have heq : verticalSpace (levelSet I G) x = LinearMap.ker (fibreForm G x) := by
    ext u
    rw [h.mem_verticalSpace hx, LinearMap.mem_ker]
  obtain ⟨u₀, hu₀⟩ := h.regular x hx
  have hne : fibreForm G x ≠ 0 := fun h0 => hu₀ (LinearMap.congr_fun h0 u₀)
  have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [heq]
  simp [Module.finrank_prod] at hsum
  omega

/-- The isomorphism of a tangent hyperplane with `ℝ^n` given by a linear map that is injective
on it. -/
noncomputable def triv
    (L : levelSet I G → ((Fin 1 → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ (x : levelSet I G) u, fibreForm G x.1 u = 0 → L x u = 0 → u = 0)
    (x : levelSet I G) :
    verticalSpace (levelSet I G) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofBijective ((L x).comp (Submodule.subtype _))
    (by
      have hinj : Function.Injective
          ((L x).comp (verticalSpace (levelSet I G) x.1).subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        exact Subtype.ext (hL x u.1 ((h.mem_verticalSpace x.2 u.1).1 u.2) hu)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [h.finrank_verticalSpace x.2, finrank_euclideanSpace_fin])).1 hinj⟩)

/-- The family cut out by `G`, framed by the linear maps `L`. -/
noncomputable def framed
    (L : levelSet I G → ((Fin 1 → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ (x : levelSet I G) u, fibreForm G x.1 u = 0 → L x u = 0 → u = 0)
    (hc : Continuous fun p : levelSet I G × ((Fin 1 → ℝ) × (Fin n → ℝ)) => L p.1 p.2) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      1 n n k l :=
  StrSimplex.ofContinuous h.toPBordSimplex (fun _ => PUnit.unit) continuous_const
    (fun x => h.triv L hL x)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous_iff.2
        (continuous_const.prodMk (hc.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
            (continuous_snd.comp continuous_subtype_val)))))

/-- The graph of the framed family. -/
theorem mem_graphInf_framed
    (L : levelSet I G → ((Fin 1 → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ (x : levelSet I G) u, fibreForm G x.1 u = 0 → L x u = 0 → u = 0)
    (hc : Continuous fun p : levelSet I G × ((Fin 1 → ℝ) × (Fin n → ℝ)) => L p.1 p.2)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n l) :
    z ∈ (h.framed L hL hc).graphInf ↔
      ∃ (x : Total 1 n l) (u : (Fin 1 → ℝ) × (Fin n → ℝ)) (hx : x ∈ levelSet I G),
        fibreForm G x u = 0 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, L ⟨x, hx⟩ u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (h.mem_verticalSpace q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (h.mem_verticalSpace hx u).2 hu⟩, rfl⟩

end IsLevelFamily

end CobordismGeneral.Rotation
