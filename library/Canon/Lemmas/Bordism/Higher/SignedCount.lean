import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CurveDegree
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Tangle.Higher.EmptyFibre
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The signed count of points of framed one-dimensional bordisms

At a height inside one of the intervals a framed one-dimensional bordism is cut in finitely many
points.  A point counts `1` when the framing sends a tangent vector that points upwards to a
positive number, and `-1` otherwise.  Along a family the count over a moving height inside an
interval is locally constant, by the inverse function theorem and properness; in one bordism it
is the same for all intervals, since the bordism is an oriented curve with compact parts over
compact intervals of heights (`HigherBord.orientedFibreCount_eq`).

## Main definitions and results

* `HigherBord.GraphInf.signedPoints`, `HigherBord.GraphInf.signedCount`: the points of either
  sign and their signed number.
* `HigherBord.StrSimplex.eventually_ncard_signedPoints`: the numbers are locally constant in
  families.
* `HigherBord.StrSimplex.signedCount_eq`: the signed number is the same at all intervals.
-/

open Bundle Filter Topology Set
open scoped ContDiff

noncomputable section

namespace HigherBord

/-- The triples of a point, a tangent vector and its image of which the graphs of framed
one-dimensional bordisms consist. -/
abbrev LineGraph (l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 l

/-- The vertical component of the tangent vector of a triple times the image of the vector: a
positive number when the framing agrees with the upward direction of the line. -/
def LineGraph.product {l : ℕ} (z : LineGraph l) : ℝ :=
  z.1.2.2 0 * (z.2.2 : EuclideanSpace ℝ (Fin 1)) 0

/-- The condition of having a given sign. -/
def HasSign (b : Bool) (a : ℝ) : Prop := if b then 0 < a else a < 0

/-- The points of a graph over the height `t` and the parameter `s` with the sign `b`. -/
def GraphInf.signedPoints {l : ℕ} (G : Set (LineGraph l)) (t : ℝ) (s : ExtSimplex l) (b : Bool) :
    Set (TotalInf 1 l) :=
  {y | y.2.1 0 = t ∧ y.2.2 = s ∧ ∃ z ∈ G, z.1.1 = y ∧ HasSign b z.product}

/-- The number of positive points of a graph over a height and a parameter minus the number of
negative ones. -/
def GraphInf.signedCount {l : ℕ} (G : Set (LineGraph l)) (t : ℝ) (s : ExtSimplex l) : ℤ :=
  (GraphInf.signedPoints G t s true).ncard - (GraphInf.signedPoints G t s false).ncard

variable {r l : ℕ} {k : Fin 1 → ℕ}

/-- Near a point of a set with a local equation `F`, a linear map that completes the derivative
of `F` to a bijection has a continuously differentiable section with values in the set, whose
derivatives are tangent to the set. -/
theorem IsLocalEquation.exists_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (P : E →L[ℝ] G)
    (hP : Function.Bijective ((fderiv ℝ F x).prod P)) :
    ∃ (V : Set E) (B : Set G) (ψ : G → E), IsOpen V ∧ x ∈ V ∧ IsOpen B ∧ P x ∈ B ∧
      ψ (P x) = x ∧ ContDiffOn ℝ 1 ψ B ∧ (∀ g ∈ B, ψ g ∈ M ∩ V ∧ P (ψ g) = g) ∧
      (∀ y ∈ M ∩ V, P y ∈ B ∧ ψ (P y) = y) ∧
      ∀ g ∈ B, ∀ w, fderiv ℝ ψ g w ∈ tangentSpace M (ψ g) ∧ P (fderiv ℝ ψ g w) = w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hx0 := hF.apply_eq_zero hx
  obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hF
  let Φ : E → (Fin c → ℝ) × G := fun e => (F e, P e)
  have hΦ : ContDiffAt ℝ 1 Φ x :=
    (hsm.contDiffAt.of_le (by simp)).prodMk P.contDiff.contDiffAt
  let A := ContinuousLinearEquiv.ofBijective ((fderiv ℝ F x).prod P)
    (LinearMap.ker_eq_bot.2 hP.1) (LinearMap.range_eq_top.2 hP.2)
  have hΦ' : HasFDerivAt Φ (A : E →L[ℝ] (Fin c → ℝ) × G) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hsm.differentiable (by simp) x).hasFDerivAt.prodMk P.hasFDerivAt
  let e := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hsymm : ContDiffAt ℝ 1 e.symm (Φ x) := hΦ.to_localInverse hΦ' one_ne_zero
  obtain ⟨N, hN, hxN, hcd⟩ := hsymm.contDiffWithinAt.contDiffOn' (m := 1) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hcd
  have hxe : x ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  let T : Set ((Fin c → ℝ) × G) := (e.target ∩ e.symm ⁻¹' U) ∩ N
  have hT : IsOpen T :=
    (e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU).inter hN
  have hj : Continuous fun g : G => ((0 : Fin c → ℝ), g) := by fun_prop
  let B : Set G := (fun g => ((0 : Fin c → ℝ), g)) ⁻¹' T
  have hΦx : ((0 : Fin c → ℝ), P x) = Φ x := Prod.ext hx0.symm rfl
  have hB : IsOpen B := hT.preimage hj
  have hψx : e.symm (0, P x) = x := by rw [hΦx]; exact e.left_inv hxe
  have hPB : P x ∈ B := by
    show ((0 : Fin c → ℝ), P x) ∈ T
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hΦx]; exact e.map_source hxe
    · show e.symm (0, P x) ∈ U
      rw [hψx]; exact hxU
    · rw [hΦx]; exact hxN
  let ψ : G → E := fun g => e.symm (0, g)
  let V : Set E := (e.source ∩ U) ∩ P ⁻¹' B
  have hΦψ : ∀ g ∈ B, F (ψ g) = 0 ∧ P (ψ g) = g := fun g hg => by
    have h := e.right_inv hg.1.1
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hmem : ∀ g ∈ B, ψ g ∈ M ∩ V := fun g hg => by
    refine ⟨((Set.ext_iff.1 hMU (ψ g)).2 ⟨(hΦψ g hg).1, hg.1.2⟩).1,
      ⟨e.map_target hg.1.1, hg.1.2⟩, ?_⟩
    show P (ψ g) ∈ B
    rw [(hΦψ g hg).2]
    exact hg
  have hcdψ : ContDiffOn ℝ 1 ψ B :=
    hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun g hg => hg.2
  refine ⟨V, B, ψ, ((e.open_source.inter hU).inter (hB.preimage P.continuous)),
    ⟨⟨hxe, hxU⟩, hPB⟩, hB, hPB, hψx, hcdψ, fun g hg => ⟨hmem g hg, (hΦψ g hg).2⟩, ?_, ?_⟩
  · rintro y ⟨hyM, ⟨hye, hyU⟩, hyB⟩
    refine ⟨hyB, ?_⟩
    have hy0 : F y = 0 := ((Set.ext_iff.1 hMU y).1 ⟨hyM, hyU⟩).1
    show e.symm (0, P y) = y
    rw [show ((0 : Fin c → ℝ), P y) = Φ y from Prod.ext hy0.symm rfl]
    exact e.left_inv hye
  · intro g hg w
    have hd : HasFDerivAt ψ (fderiv ℝ ψ g) g :=
      ((hcdψ.differentiableOn one_ne_zero).differentiableAt (hB.mem_nhds hg)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ => g + τ • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add g
    have hγ : HasDerivAt (fun τ : ℝ => ψ (g + τ • w)) (fderiv ℝ ψ g w) 0 := by
      have h0 : HasFDerivAt ψ (fderiv ℝ ψ g) (g + (0 : ℝ) • w) := by simpa using hd
      exact h0.comp_hasDerivAt 0 hline
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), g + τ • w ∈ B :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hB.mem_nhds hg)
    refine ⟨mem_tangentSpace_of_hasDerivAt hγ (by simp) (hev.mono fun τ hτ => (hmem _ hτ).1), ?_⟩
    refine (P.hasFDerivAt.comp_hasDerivAt 0 hγ).unique (hline.congr_of_eventuallyEq ?_)
    exact hev.mono fun τ hτ => (hΦψ _ hτ).2

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin 1))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) r 1 1 k l)

/-- The image of a vertical tangent vector under the framing, as a number. -/
def StrSimplex.lineValue (q : verticalBundle σ.M) : ℝ :=
  ((σ.total q).2 : EuclideanSpace ℝ (Fin 1)) 0

/-- The framing as a number depends continuously on the vector. -/
theorem StrSimplex.continuous_lineValue : Continuous σ.lineValue :=
  (PiLp.continuous_apply 2 _ 0).comp ((continuous_snd.comp
    (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 1))).continuous).comp
      σ.continuous_total)

/-- A vertical vector that is not zero has a non-zero image, and all vertical vectors at the same
point are multiples of it, with the multiple as the ratio of the images. -/
theorem StrSimplex.lineValue_ne_zero_and_eq_smul (q q' : verticalBundle σ.M) (h : q'.1.1 = q.1.1)
    (hq : q.1.2 ≠ 0) :
    σ.lineValue q ≠ 0 ∧ q'.1.2 = (σ.lineValue q' / σ.lineValue q) • q.1.2 := by
  obtain ⟨⟨x, u⟩, hx, hu⟩ := q
  obtain ⟨⟨x', u'⟩, hx', hu'⟩ := q'
  obtain rfl : x' = x := h
  let T := σ.triv ⟨x', hx'⟩
  have hext : ∀ a b : EuclideanSpace ℝ (Fin 1), a 0 = b 0 → a = b := fun a b hab => by
    ext i; rw [Fin.fin_one_eq_zero i]; exact hab
  have hne : (T ⟨u, hu⟩ : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := fun h0 => hq <| by
    have h1 : T ⟨u, hu⟩ = 0 := hext _ 0 (by simpa using h0)
    exact congrArg Subtype.val ((map_eq_zero_iff T T.injective).1 h1)
  refine ⟨hne, ?_⟩
  show u' = ((T ⟨u', hu'⟩ : EuclideanSpace ℝ (Fin 1)) 0 /
    (T ⟨u, hu⟩ : EuclideanSpace ℝ (Fin 1)) 0) • u
  have h1 : T ⟨u', hu'⟩ = T (((T ⟨u', hu'⟩ : EuclideanSpace ℝ (Fin 1)) 0 /
      (T ⟨u, hu⟩ : EuclideanSpace ℝ (Fin 1)) 0) • ⟨u, hu⟩) := by
    rw [map_smul]
    exact hext _ _ (by
      show _ = _ * (T ⟨u, hu⟩ : EuclideanSpace ℝ (Fin 1)) 0
      rw [div_mul_cancel₀ _ hne])
  exact congrArg Subtype.val (T.injective h1)

/-- The product of the upward component and the image scales with the square of the multiple. -/
theorem StrSimplex.hasSign_product_iff (q : verticalBundle σ.M) (hq : q.1.2.2 0 = 1) (b : Bool) :
    (∃ q' : verticalBundle σ.M, q'.1.1 = q.1.1 ∧
      HasSign b (q'.1.2.2 0 * σ.lineValue q')) ↔ HasSign b (σ.lineValue q) := by
  refine ⟨?_, fun h => ⟨q, rfl, by rw [hq, one_mul]; exact h⟩⟩
  rintro ⟨q', hqq, h⟩
  have hne : q.1.2 ≠ 0 := fun h0 => by rw [h0] at hq; simp at hq
  obtain ⟨hv, he⟩ := σ.lineValue_ne_zero_and_eq_smul q q' hqq hne
  have h2 : q'.1.2.2 0 = σ.lineValue q' / σ.lineValue q := by
    rw [he]
    simp [hq]
  have key : q'.1.2.2 0 * σ.lineValue q' =
      (σ.lineValue q' / σ.lineValue q) ^ 2 * σ.lineValue q := by
    rw [h2]; field_simp
  rw [key] at h
  have hsq := sq_nonneg (σ.lineValue q' / σ.lineValue q)
  cases b
  · exact (neg_of_mul_neg_right h hsq : σ.lineValue q < 0)
  · exact (pos_of_mul_pos_right h hsq : 0 < σ.lineValue q)

/-- The projection of the ambient space to the height and the first simplex coordinates. -/
def heightChart (r l : ℕ) : Ambient r 1 l →L[ℝ] ℝ × (Fin l → ℝ) :=
  (((ContinuousLinearMap.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin (l + 1) → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ)))).prod
    (Ambient.simplexChart r 1 l)

/-- Local sections of a family for a linear map `P` that completes the derivative of a local
equation, with their velocities in a direction `w` along which the parameter is fixed: vertical
vectors, whose images under the framing are continuous and not zero. -/
theorem StrSimplex.exists_section {x : Total r 1 l} (hx : x ∈ σ.M) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (P : Ambient r 1 l →L[ℝ] G) (w : G) (hw0 : w ≠ 0)
    (hw : ∀ e, P e = w → Ambient.simplexChart r 1 l e = 0)
    (hP : ∃ (c : ℕ) (F : Ambient r 1 l → Fin c → ℝ),
      IsLocalEquation (Total.toAmbient '' σ.M) x.toAmbient F ∧
        Function.Bijective ((fderiv ℝ F x.toAmbient).prod P)) :
    ∃ (V : Set (Ambient r 1 l)) (B : Set G) (ψ : G → Ambient r 1 l) (q : B → verticalBundle σ.M),
      IsOpen V ∧ x.toAmbient ∈ V ∧ IsOpen B ∧ P x.toAmbient ∈ B ∧ ContinuousOn ψ B ∧
      Continuous (fun g => σ.lineValue (q g)) ∧
      (∀ g, σ.lineValue (q g) ≠ 0 ∧ (q g).1.1.toAmbient = ψ g.1 ∧ ψ g.1 ∈ V ∧ P (ψ g.1) = g.1 ∧
        P ((q g).1.2.1, (q g).1.2.2, 0) = w ∧
        HasDerivAt (fun τ : ℝ => ψ (g.1 + τ • w)) ((q g).1.2.1, (q g).1.2.2, 0) 0) ∧
      ∀ y ∈ σ.M, Total.toAmbient y ∈ V → ∃ g, (q g).1.1 = y := by
  obtain ⟨c, F, hF, hbij⟩ := hP
  obtain ⟨V, B, ψ, hV, hxV, hB, hPB, -, hcd, hmem, huniq, htan⟩ :=
    hF.exists_graph ⟨x, hx, rfl⟩ P hbij
  have hy : ∀ g : B, ∃ y ∈ σ.M, Total.toAmbient y = ψ g.1 := fun g => (hmem g.1 g.2).1.1
  choose y hyM hyψ using hy
  have hu : ∀ g : B, (((fderiv ℝ ψ g.1 w).1, (fderiv ℝ ψ g.1 w).2.1) :
      (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace σ.M (y g) ∧ (fderiv ℝ ψ g.1 w).2.2 = 0 := by
    intro g
    obtain ⟨ht, hPw⟩ := htan g.1 g.2 w
    rw [← hyψ g] at ht
    obtain ⟨-, c', F', -, hF', hin, -⟩ := σ.submersion _ (hyM g)
    have hsum : (fderiv ℝ ψ g.1 w).2.2 ∈ simplexDirection l :=
      hin _ (by simpa using tangentSpace_le_ker hF' ht)
    have hzero : (fderiv ℝ ψ g.1 w).2.2 = 0 := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc] at hsum
      have h' : ∀ i : Fin l, (fderiv ℝ ψ g.1 w).2.2 (Fin.castSucc i) = 0 := fun i =>
        congrFun (hw _ hPw) i
      funext i
      induction i using Fin.lastCases with
      | last => simpa [h'] using hsum
      | cast i => exact h' i
    refine ⟨?_, hzero⟩
    show ((fderiv ℝ ψ g.1 w).1, (fderiv ℝ ψ g.1 w).2.1, (0 : Fin (l + 1) → ℝ)) ∈
      tangentSpace (Total.toAmbient '' σ.M) (y g).toAmbient
    rw [← hzero]
    exact ht
  have heq : ∀ g : B, (((fderiv ℝ ψ g.1 w).1, (fderiv ℝ ψ g.1 w).2.1, 0) : Ambient r 1 l) =
      fderiv ℝ ψ g.1 w := fun g => Prod.ext rfl (Prod.ext rfl (hu g).2.symm)
  let q : B → verticalBundle σ.M := fun g =>
    ⟨(y g, (fderiv ℝ ψ g.1 w).1, (fderiv ℝ ψ g.1 w).2.1), hyM g, (hu g).1⟩
  have hdψ : ContinuousOn (fun g => fderiv ℝ ψ g w) B :=
    (hcd.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hqc : Continuous q := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · rw [Total.isInducing_toAmbient.continuous_iff]
      rw [show Total.toAmbient ∘ y = B.domRestrict ψ from funext hyψ]
      exact hcd.continuousOn.domRestrict
    · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp hdψ.domRestrict
  refine ⟨V, B, ψ, q, hV, hxV, hB, hPB, hcd.continuousOn, σ.continuous_lineValue.comp hqc,
    fun g => ⟨?_, hyψ g, (hmem g.1 g.2).1.2, (hmem g.1 g.2).2,
      (congrArg P (heq g)).trans (htan g.1 g.2 w).2, ?_⟩, fun z hz hzV => ?_⟩
  · refine (σ.lineValue_ne_zero_and_eq_smul (q g) (q g) rfl fun h0 => hw0 ?_).1
    have h : fderiv ℝ ψ g.1 w = 0 := by
      rw [← heq g]
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      exact Prod.ext h1 (Prod.ext h2 rfl)
    rw [← (htan g.1 g.2 w).2, h, map_zero]
  · have hd : HasFDerivAt ψ (fderiv ℝ ψ g.1) (g.1 + (0 : ℝ) • w) := by
      simpa using ((hcd.differentiableOn one_ne_zero).differentiableAt
        (hB.mem_nhds g.2)).hasFDerivAt
    show HasDerivAt _ (((fderiv ℝ ψ g.1 w).1, (fderiv ℝ ψ g.1 w).2.1, 0) : Ambient r 1 l) 0
    rw [heq g]
    refine hd.comp_hasDerivAt 0 ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add g.1
  · obtain ⟨hzB, hzψ⟩ := huniq z.toAmbient ⟨⟨z, hz, rfl⟩, hzV⟩
    exact ⟨⟨_, hzB⟩, Total.toAmbient_injective ((hyψ _).trans hzψ)⟩

/-- At a point of a family inside an interval the height and the simplex coordinates complete
the derivative of a local equation. -/
theorem StrSimplex.exists_bijective_heightChart {x : Total r 1 l} (hx : x ∈ σ.M) {j}
    (ha : (σ.I 0).a j x.2.2 ≤ x.2.1 0) (hb : x.2.1 0 ≤ (σ.I 0).b j x.2.2) :
    ∃ (c : ℕ) (F : Ambient r 1 l → Fin c → ℝ),
      IsLocalEquation (Total.toAmbient '' σ.M) x.toAmbient F ∧
        Function.Bijective ((fderiv ℝ F x.toAmbient).prod (heightChart r l)) := by
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive 0 j x hx ha hb
  refine ⟨c, F, hF, ?_⟩
  have hsurj : Function.Surjective ((fderiv ℝ F x.toAmbient).prod (heightChart r l)) := by
    rintro ⟨y, τ, v⟩
    obtain ⟨e₁, rfl⟩ := hF.2.1 y
    let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (v i - Ambient.simplexChart r 1 l e₁ i))
      (fun i => v i - Ambient.simplexChart r 1 l e₁ i)
    have hh : h ∈ simplexDirection l := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc]
      simp [h]
    obtain ⟨e₂, he₂, hpe₂⟩ := hT ((fun _ => τ - e₁.2.1 0), h) ⟨trivial, hh⟩
    refine ⟨e₁ + e₂, Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))⟩
    · simp [map_add, he₂]
    · have h1 : e₂.2.1 0 = τ - e₁.2.1 0 := congrFun (congrArg Prod.fst hpe₂) ⟨0, le_rfl⟩
      show e₁.2.1 0 + e₂.2.1 0 = τ
      rw [h1]; ring
    · have h1 : e₂.2.2 (Fin.castSucc i) = v i - Ambient.simplexChart r 1 l e₁ i := by
        refine (congrFun (congrArg Prod.snd hpe₂) (Fin.castSucc i)).trans ?_
        simp [h]
      show e₁.2.2 (Fin.castSucc i) + e₂.2.2 (Fin.castSucc i) = v i
      rw [h1, Ambient.simplexChart_apply]; ring
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ F x.toAmbient).prod (heightChart r l)).toLinearMap) ?_).2 hsurj, hsurj⟩
  rw [← hc]
  simp [Module.finrank_prod]

/-- The points of the family over a height and a parameter with a given sign. -/
def StrSimplex.signedFibre (t : ℝ) (s : ExtSimplex l) (b : Bool) : Set (Total r 1 l) :=
  {x | x.2.1 0 = t ∧ x.2.2 = s ∧ ∃ q : verticalBundle σ.M, q.1.1 = x ∧
    HasSign b (q.1.2.2 0 * σ.lineValue q)}

/-- The points of a given sign in the graph are those of the family. -/
theorem StrSimplex.ncard_signedPoints (t : ℝ) (s : ExtSimplex l) (b : Bool) :
    (GraphInf.signedPoints σ.graphInf t s b).ncard = (σ.signedFibre t s b).ncard := by
  have hinj : Function.Injective (Total.toInf : Total r 1 l → TotalInf 1 l) := fun x y h =>
    Prod.ext (extendZero_injective r (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext y
  constructor
  · rintro ⟨ht, hs, z, ⟨q, rfl⟩, rfl, hsign⟩
    exact ⟨q.1.1, ⟨ht, hs, q, rfl, hsign⟩, rfl⟩
  · rintro ⟨x, ⟨ht, hs, q, rfl, hsign⟩, rfl⟩
    exact ⟨ht, hs, _, ⟨q, rfl⟩, rfl, hsign⟩

/-- Over a moving height inside an interval the numbers of positive and of negative points of a
family are locally constant. -/
theorem StrSimplex.eventually_ncard_signedPoints {m : ExtSimplex l → ℝ} (hm : Continuous m)
    {j : Fin (k 0 + 1)} (hmj : ∀ s, (σ.I 0).a j s < m s ∧ m s < (σ.I 0).b j s) (b : Bool)
    (s₀ : ExtSimplex l) :
    ∀ᶠ s in 𝓝 s₀, (GraphInf.signedPoints σ.graphInf (m s) s b).ncard =
      (GraphInf.signedPoints σ.graphInf (m s₀) s₀ b).ncard := by
  let A : ExtSimplex l → Set (Total r 1 l) := fun s => {x | x ∈ σ.M ∧ x.2.1 0 = m s ∧ x.2.2 = s}
  let g : ExtSimplex l → ℝ × (Fin l → ℝ) := fun s => (m s, fun i => s.1 (Fin.castSucc i))
  have hg : Continuous g := hm.prodMk (continuous_pi fun i =>
    (continuous_apply _).comp continuous_subtype_val)
  have hgA : ∀ {s : ExtSimplex l} {x : Total r 1 l}, x.2.1 0 = m s → x.2.2 = s →
      heightChart r l x.toAmbient = g s := fun {s x} h1 h2 => by
    subst h2
    exact Prod.ext h1 rfl
  have hA : ∀ {s : ExtSimplex l} {x : Total r 1 l}, x ∈ σ.M →
      heightChart r l x.toAmbient = g s → x ∈ A s := fun {s x} hx h =>
    ⟨hx, congrArg Prod.fst h, ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd h) i⟩
  have hcomp : ∀ N : Set (ExtSimplex l), IsCompact N → IsCompact {x | ∃ s ∈ N, x ∈ A s} := by
    intro N hN
    have hK : IsCompact ((fun s => ((fun _ : Fin 1 => m s), s)) '' N) :=
      hN.image ((continuous_pi fun _ => hm).prodMk continuous_id)
    have h := σ.proper _ (by
      rintro _ ⟨s, -, rfl⟩ i
      rw [Fin.fin_one_eq_zero i]
      exact ⟨((σ.I 0).a_mono 0 j (Fin.zero_le j) s).trans_lt (hmj s).1,
        (hmj s).2.trans_le ((σ.I 0).b_mono j _ (Fin.le_last j) s)⟩) hK
    convert h using 1
    ext x
    constructor
    · rintro ⟨s, hs, hx, hxm, hxs⟩
      refine ⟨hx, s, hs, Prod.ext (funext fun i => ?_) hxs.symm⟩
      rw [Fin.fin_one_eq_zero i]
      exact hxm.symm
    · rintro ⟨hx, s, hs, hxs⟩
      exact ⟨s, hs, hx, congrFun (congrArg Prod.fst hxs).symm 0, (congrArg Prod.snd hxs).symm⟩
  -- near a point of the fibre there is one point over each nearby parameter, of the same sign
  have hloc : ∀ x ∈ A s₀, ∀ O : Set (Total r 1 l), IsOpen O → x ∈ O →
      ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ ∀ᶠ s in 𝓝 s₀, (∃! y, y ∈ W ∧ y ∈ A s) ∧
        ∀ y ∈ W ∩ A s, y ∈ σ.signedFibre (m s) s b ↔ x ∈ σ.signedFibre (m s₀) s₀ b := by
    rintro x ⟨hx, hxm, hxs⟩ O hO hxO
    obtain ⟨V, B, ψ, q, hV, hxV, hB, hPB, hψc, hcv, hq, huniq⟩ := σ.exists_section hx
      (heightChart r l) ((1 : ℝ), 0) (fun h => one_ne_zero (congrArg Prod.fst h))
      (fun e he => congrArg Prod.snd he)
      (σ.exists_bijective_heightChart hx (by rw [hxs, hxm]; exact (hmj s₀).1.le)
        (by rw [hxs, hxm]; exact (hmj s₀).2.le))
    rw [hgA hxm hxs] at hPB
    obtain ⟨O', hO', rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
    refine ⟨Total.toAmbient ⁻¹' (V ∩ O'), (hV.inter hO').preimage Total.continuous_toAmbient,
      ⟨hxV, hxO⟩, fun y hy => hy.2, ?_⟩
    -- the point of the section over a parameter is the point of the fibre
    have hpt : ∀ {s : ExtSimplex l} (hs : g s ∈ B) {z}, z.toAmbient ∈ V → z ∈ A s →
        (q ⟨g s, hs⟩).1.1 = z := fun {s} hs {z} hzV hz => by
      obtain ⟨p, hp⟩ := huniq z hz.1 hzV
      have hp' : p = ⟨g s, hs⟩ :=
        Subtype.ext (by rw [← (hq p).2.2.2.1, ← (hq p).2.1, hp, hgA hz.2.1 hz.2.2])
      rw [← hp', hp]
    have hfib : ∀ (p : B) (t : ℝ) (u : ExtSimplex l), (q p).1.1.2.1 0 = t → (q p).1.1.2.2 = u →
        ((q p).1.1 ∈ σ.signedFibre t u b ↔ HasSign b (σ.lineValue (q p))) := fun p t u h1 h2 =>
      ⟨fun h => (σ.hasSign_product_iff (q p) (congrArg Prod.fst (hq p).2.2.2.2.1) b).1 h.2.2,
        fun h => ⟨h1, h2,
          (σ.hasSign_product_iff (q p) (congrArg Prod.fst (hq p).2.2.2.2.1) b).2 h⟩⟩
    have hsgn : ∀ᶠ p in 𝓝 (⟨g s₀, hPB⟩ : B),
        HasSign b (σ.lineValue (q p)) ↔ HasSign b (σ.lineValue (q ⟨g s₀, hPB⟩)) := by
      rcases lt_or_gt_of_ne (hq ⟨g s₀, hPB⟩).1 with h | h
      · filter_upwards [hcv.continuousAt.eventually (eventually_lt_nhds h)] with p hp
        cases b
        · exact ⟨fun _ => h, fun _ => hp⟩
        · exact ⟨fun h' => absurd h' hp.not_gt, fun h' => absurd h' h.not_gt⟩
      · filter_upwards [hcv.continuousAt.eventually (eventually_gt_nhds h)] with p hp
        cases b
        · exact ⟨fun h' => absurd h' hp.not_gt, fun h' => absurd h' h.not_gt⟩
        · exact ⟨fun _ => h, fun _ => hp⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at hsgn
    have h₀ := hpt hPB hxV ⟨hx, hxm, hxs⟩
    have hψO : ∀ᶠ p in 𝓝 (g s₀), ψ p ∈ O' :=
      (hψc.continuousAt (hB.mem_nhds hPB)).preimage_mem_nhds (by
        rw [← (hq ⟨g s₀, hPB⟩).2.1, h₀]
        exact hO'.mem_nhds hxO)
    filter_upwards [hg.continuousAt.eventually ((hψO.and hsgn).and (hB.mem_nhds hPB))] with s
      ⟨⟨hsO, hss⟩, hsB⟩
    have hyA : (q ⟨g s, hsB⟩).1.1 ∈ A s := hA (q ⟨g s, hsB⟩).2.1
      (by rw [(hq _).2.1, (hq _).2.2.2.1])
    refine ⟨⟨(q ⟨g s, hsB⟩).1.1, ⟨⟨?_, ?_⟩, hyA⟩, fun z hz => (hpt hsB hz.1.1 hz.2).symm⟩, ?_⟩
    · rw [(hq _).2.1]; exact (hq _).2.2.1
    · show (q ⟨g s, hsB⟩).1.1.toAmbient ∈ O'
      rw [(hq _).2.1]; exact hsO
    rintro z ⟨hzW, hzA⟩
    obtain rfl := hpt hsB hzW.1 hzA
    rw [← h₀, hfib ⟨g s, hsB⟩ _ _ hzA.2.1 hzA.2.2,
      hfib ⟨g s₀, hPB⟩ _ _ (h₀.symm ▸ hxm) (h₀.symm ▸ hxs)]
    exact hss ⟨g s, hsB⟩ rfl
  have hA₀ : {x | ∃ s ∈ ({s₀} : Set (ExtSimplex l)), x ∈ A s} = A s₀ := by ext; simp
  have hfin : (A s₀).Finite := by
    have hc : IsCompact (A s₀) := hA₀ ▸ hcomp {s₀} isCompact_singleton
    refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
    intro x hx
    obtain ⟨W, hW, hxW, -, hev⟩ := hloc x hx univ isOpen_univ (mem_univ x)
    rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin]
      with y hyW hyx hyA
    exact hyx (hev.self_of_nhds.1.unique ⟨hyW, hyA⟩ ⟨hxW, hx⟩)
  obtain ⟨D, hD, hDdisj⟩ := hfin.t2_separation
  have hW := fun x (hx : x ∈ A s₀) => hloc x hx (D x) (hD x).2 (hD x).1
  choose! W hWo hxW hWD hWev using hW
  have hfar : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ A s, y ∈ ⋃ x ∈ A s₀, W x := by
    by_contra hcon
    obtain ⟨u, hu, hPu⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    have hc : IsCompact ({x | ∃ s ∈ insert s₀ (range u), x ∈ A s} \ ⋃ x ∈ A s₀, W x) :=
      (hcomp _ hu.isCompact_insert_range).diff (isOpen_biUnion hWo)
    have hcl := (hc.image (continuous_snd.comp continuous_snd)).isClosed
    obtain ⟨y, ⟨⟨s, -, hy, hym, hys'⟩, hyW⟩, hys⟩ := hcl.mem_of_tendsto hu
      (Eventually.of_forall fun i => by
        have h := hPu i
        simp only [not_forall] at h
        obtain ⟨y, hy, hyW⟩ := h
        exact ⟨y, ⟨⟨u i, Or.inr ⟨i, rfl⟩, hy⟩, hyW⟩, hy.2.2⟩)
    have hy₀ : y ∈ A s₀ := by
      have hss : s = s₀ := hys'.symm.trans hys
      exact ⟨hy, hss ▸ hym, hss ▸ hys'⟩
    exact hyW (mem_biUnion hy₀ (hxW y hy₀))
  filter_upwards [hfar, (eventually_all_finite hfin).2 hWev] with s hs hex
  rw [σ.ncard_signedPoints, σ.ncard_signedPoints]
  symm
  have hsA : ∀ {s : ExtSimplex l} {x}, x ∈ σ.signedFibre (m s) s b → x ∈ A s := fun {s x} h => by
    obtain ⟨h1, h2, q, rfl, -⟩ := h
    exact ⟨q.2.1, h1, h2⟩
  refine ncard_congr (fun x hx => (hex x (hsA hx)).1.exists.choose) (fun x hx => ?_)
    (fun x y hx hy hxy => ?_) (fun y hy => ?_)
  · exact ((hex x (hsA hx)).2 _ (hex x (hsA hx)).1.exists.choose_spec).2 hx
  · by_contra hne
    have h1 := hWD x (hsA hx) (hex x (hsA hx)).1.exists.choose_spec.1
    have h2 := hWD y (hsA hy) (hex y (hsA hy)).1.exists.choose_spec.1
    rw [hxy] at h1
    exact disjoint_left.1 (hDdisj (hsA hx) (hsA hy) hne) h1 h2
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs y (hsA hy))
    exact ⟨x, ((hex x hx).2 y ⟨hyx, hsA hy⟩).1 hy,
      (hex x hx).1.unique (hex x hx).1.exists.choose_spec ⟨hyx, hsA hy⟩⟩

/-- The coordinate of the ambient space along the line, as a functional. -/
def ambientHeight (r l : ℕ) : Ambient r 1 l →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin l → ℝ)).comp (heightChart r l)

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin 1))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) r 1 1 k 0)

/-- The vectors that the framing sends to positive numbers, in the ambient space. -/
def StrSimplex.IsPositiveVector (x u : Ambient r 1 0) : Prop :=
  ∃ q : verticalBundle σ.M, q.1.1.toAmbient = x ∧ u = (q.1.2.1, q.1.2.2, 0) ∧ 0 < σ.lineValue q

/-- A vertical vector with a non-zero image is not zero. -/
theorem StrSimplex.ne_zero_of_lineValue_ne_zero {q : verticalBundle σ.M}
    (h : σ.lineValue q ≠ 0) : q.1.2 ≠ 0 := fun h0 => h <| by
  show (σ.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ : EuclideanSpace ℝ (Fin 1)) 0 = 0
  rw [show (⟨q.1.2, q.2.2⟩ : verticalSpace σ.M q.1.1) = 0 from Subtype.ext h0, map_zero]
  rfl

/-- The positive vectors at a point form a ray. -/
theorem StrSimplex.isPositiveVector_ray (x u u' : Ambient r 1 0) (h : σ.IsPositiveVector x u)
    (h' : σ.IsPositiveVector x u') : ∃ a : ℝ, 0 < a ∧ u' = a • u := by
  obtain ⟨q, hq, rfl, hpos⟩ := h
  obtain ⟨q', hq', rfl, hpos'⟩ := h'
  obtain ⟨-, he⟩ := σ.lineValue_ne_zero_and_eq_smul q q'
    (Total.toAmbient_injective (hq'.trans hq.symm)) (σ.ne_zero_of_lineValue_ne_zero hpos.ne')
  refine ⟨_, div_pos hpos' hpos, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact (congrArg Prod.fst he :)
  · exact (congrArg Prod.snd he :)
  · exact (smul_zero _).symm

/-- Around each point a framed one-dimensional bordism is an arc with positive velocities. -/
theorem StrSimplex.nonempty_orientedArcChart (p : Ambient r 1 0)
    (hp : p ∈ Total.toAmbient '' σ.M) :
    Nonempty (OrientedArcChart (Total.toAmbient '' σ.M) σ.IsPositiveVector p) := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨-, c, F, hc, hF, -, -⟩ := σ.submersion x hx
  let T := σ.triv ⟨x, hx⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let q₁ : verticalBundle σ.M := ⟨(x, (T.symm e).1), hx, (T.symm e).2⟩
  have hval : σ.lineValue q₁ = 1 := by
    show (T (T.symm e) : EuclideanSpace ℝ (Fin 1)) 0 = 1
    rw [T.apply_symm_apply]
    simp [e]
  let u₀ : Ambient r 1 0 := (q₁.1.2.1, q₁.1.2.2, 0)
  have hu₀ : fderiv ℝ F x.toAmbient u₀ = 0 := tangentSpace_le_ker hF (T.symm e).2
  have hu₀0 : u₀ ≠ 0 := fun h0 => σ.ne_zero_of_lineValue_ne_zero (q := q₁)
    (by rw [hval]; exact one_ne_zero)
    (Prod.ext (congrArg Prod.fst h0 :) (congrArg (fun v : Ambient r 1 0 => v.2.1) h0 :))
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu₀0
  have hsurj : Function.Surjective ((fderiv ℝ F x.toAmbient).prod L) := by
    rintro ⟨y, τ⟩
    obtain ⟨e₁, rfl⟩ := hF.2.1 y
    exact ⟨e₁ + (τ - L e₁) • u₀, by simp [hu₀, hL]⟩
  have hbij : Function.Bijective ((fderiv ℝ F x.toAmbient).prod L) := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ F x.toAmbient).prod L).toLinearMap) ?_).2 hsurj, hsurj⟩
    rw [← hc]
    simp [Module.finrank_prod]
  obtain ⟨V, B, ψ, q, hV, hxV, hB, hPB, hψc, hcv, hq, huniq⟩ := σ.exists_section hx L (1 : ℝ)
    one_ne_zero (fun _ _ => funext fun i => Fin.elim0 i) ⟨c, F, hF, hbij⟩
  have hcent : (q ⟨L x.toAmbient, hPB⟩).1.1 = x := by
    obtain ⟨g, hg⟩ := huniq x hx hxV
    have : g = ⟨L x.toAmbient, hPB⟩ :=
      Subtype.ext (by rw [← (hq g).2.2.2.1, ← (hq g).2.1, hg])
    rw [← this, hg]
  have hpos₀ : 0 < σ.lineValue (q ⟨L x.toAmbient, hPB⟩) := by
    obtain ⟨-, he⟩ := σ.lineValue_ne_zero_and_eq_smul q₁ (q ⟨L x.toAmbient, hPB⟩) hcent
      (σ.ne_zero_of_lineValue_ne_zero (by rw [hval]; exact one_ne_zero))
    rw [hval, div_one] at he
    have h1 : ((q ⟨L x.toAmbient, hPB⟩).1.2.1, (q ⟨L x.toAmbient, hPB⟩).1.2.2,
        (0 : Fin 1 → ℝ)) = σ.lineValue (q ⟨L x.toAmbient, hPB⟩) • u₀ :=
      Prod.ext (congrArg Prod.fst he :) (Prod.ext (congrArg Prod.snd he :) (smul_zero _).symm)
    have h2 := (hq ⟨L x.toAmbient, hPB⟩).2.2.2.2.1
    rw [h1, map_smul, hL, smul_eq_mul, mul_one] at h2
    rw [h2]; exact one_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hB.isOpenMap_subtype_val _
    (isOpen_lt continuous_const hcv)).mem_nhds ⟨⟨L x.toAmbient, hPB⟩, hpos₀, rfl⟩)
  have hin : ∀ s ∈ Ioo (-δ) δ, ∃ h : L x.toAmbient + s ∈ B,
      0 < σ.lineValue (q ⟨L x.toAmbient + s, h⟩) := fun s hs => by
    have hs' : L x.toAmbient + s ∈ Metric.ball (L x.toAmbient) δ := by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_lt]
      exact hs
    obtain ⟨g, hg, hgs⟩ := hball hs'
    have hgs' : g.1 = L x.toAmbient + s := hgs
    refine ⟨hgs' ▸ g.2, ?_⟩
    have hgg : g = ⟨L x.toAmbient + s, hgs' ▸ g.2⟩ := Subtype.ext hgs'
    exact hgg ▸ hg
  classical
  let v : ℝ → Ambient r 1 0 := fun s => if h : L x.toAmbient + s ∈ B then
    ((q ⟨_, h⟩).1.2.1, (q ⟨_, h⟩).1.2.2, 0) else 0
  refine ⟨{
    δ := δ
    L := L
    α := fun s => ψ (L x.toAmbient + s)
    v := v
    W := V ∩ (fun y => L y - L x.toAmbient) ⁻¹' Ioo (-δ) δ
    δ_pos := hδ
    isOpen_W := hV.inter (isOpen_Ioo.preimage (L.continuous.sub continuous_const))
    mem_W := ⟨hxV, by simpa using hδ⟩
    α_zero := ?_
    hasDerivAt := ?_
    pos := ?_
    α_mem := ?_
    coord_α := ?_
    coord_mem := fun y hy => hy.2.2
    α_coord := ?_ }⟩
  · show ψ (L x.toAmbient + 0) = _
    rw [add_zero, ← (hq ⟨_, hPB⟩).2.1, hcent]
  · intro s hs
    obtain ⟨h, -⟩ := hin s hs
    have hd := (hq ⟨_, h⟩).2.2.2.2.2
    simp only [smul_eq_mul, mul_one] at hd
    rw [show v s = _ from dif_pos h]
    have h2 := HasDerivAt.comp_sub_const s s (by rwa [sub_self])
    simpa [add_assoc] using h2
  · intro s hs
    obtain ⟨h, hp⟩ := hin s hs
    exact ⟨q ⟨_, h⟩, (hq _).2.1, dif_pos h, hp⟩
  · intro s hs
    obtain ⟨h, -⟩ := hin s hs
    refine ⟨⟨(q ⟨_, h⟩).1.1, (q ⟨_, h⟩).2.1, (hq _).2.1⟩, (hq ⟨_, h⟩).2.2.1, ?_⟩
    show L (ψ (L x.toAmbient + s)) - L x.toAmbient ∈ Ioo (-δ) δ
    rw [(hq ⟨_, h⟩).2.2.2.1, add_sub_cancel_left]
    exact hs
  · intro s hs
    exact (hq ⟨_, (hin s hs).1⟩).2.2.2.1
  · rintro _ ⟨⟨y, hy, rfl⟩, hyV, -⟩
    obtain ⟨g, hg⟩ := huniq y hy hyV
    rw [add_sub_cancel, ← hg, (hq g).2.1, (hq g).2.2.2.1]

/-- The points of a sign of a framed one-dimensional bordism are those of the oriented curve. -/
theorem StrSimplex.ncard_signedPoints_eq_ncard_orientedFibre (s : ExtSimplex 0) (t : ℝ)
    (b : Bool) : (GraphInf.signedPoints σ.graphInf t s b).ncard =
      (orientedFibre (Total.toAmbient '' σ.M) (ambientHeight r 0) σ.IsPositiveVector t b).ncard := by
  rw [σ.ncard_signedPoints, ← ncard_image_of_injective _ Total.toAmbient_injective]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨ht, -, q, rfl, hsign⟩, rfl⟩
    refine ⟨⟨q.1.1, q.2.1, rfl⟩, ht, ?_⟩
    have hne : σ.lineValue q ≠ 0 := fun h => by cases b <;> simp [HasSign, h] at hsign
    let q' : verticalBundle σ.M :=
      ⟨(q.1.1, σ.lineValue q • q.1.2), q.2.1, Submodule.smul_mem _ _ q.2.2⟩
    have hv : σ.lineValue q' = σ.lineValue q * σ.lineValue q := by
      show (σ.triv ⟨q.1.1, q.2.1⟩ (σ.lineValue q • ⟨q.1.2, q.2.2⟩) :
        EuclideanSpace ℝ (Fin 1)) 0 = _
      rw [map_smul]
      rfl
    refine ⟨_, ⟨q', rfl, rfl, by rw [hv]; exact mul_self_pos.2 hne⟩, ?_⟩
    have h1 : ambientHeight r 0 (q'.1.2.1, q'.1.2.2, 0) = q.1.2.2 0 * σ.lineValue q :=
      mul_comm _ _
    cases b <;> simpa [HasSign, h1] using hsign
  · rintro ⟨-, ht, u, ⟨q, rfl, rfl, hpos⟩, hsign⟩
    refine ⟨q.1.1, ⟨ht, Subsingleton.elim _ _, q, rfl, ?_⟩, rfl⟩
    have hsign' : if b then 0 < q.1.2.2 0 else q.1.2.2 0 < 0 := hsign
    cases b
    · exact mul_neg_of_neg_of_pos (by simpa using hsign') hpos
    · exact mul_pos (by simpa using hsign') hpos

/-- **The signed number of points is the same at all intervals** of one framed bordism. -/
theorem StrSimplex.signedCount_eq (s : ExtSimplex 0) {j j' : Fin (k 0 + 1)} {t t' : ℝ}
    (ht : (σ.I 0).a j s < t ∧ t < (σ.I 0).b j s)
    (ht' : (σ.I 0).a j' s < t' ∧ t' < (σ.I 0).b j' s) :
    GraphInf.signedCount σ.graphInf t s = GraphInf.signedCount σ.graphInf t' s := by
  simp only [GraphInf.signedCount, σ.ncard_signedPoints_eq_ncard_orientedFibre]
  refine orientedFibreCount_eq σ.isPositiveVector_ray σ.nonempty_orientedArcChart ?_ ?_
  · have hK : IsCompact ((fun t : ℝ => ((fun _ : Fin 1 => t), s)) '' uIcc t t') :=
      isCompact_uIcc.image ((continuous_pi fun _ => continuous_id).prodMk continuous_const)
    have hends : ∀ {i : Fin (k 0 + 1)} {u : ℝ}, (σ.I 0).a i s < u → u < (σ.I 0).b i s →
        u ∈ Ioo ((σ.I 0).a 0 s) ((σ.I 0).b (Fin.last _) s) := fun {i u} h1 h2 =>
      ⟨((σ.I 0).a_mono 0 i (Fin.zero_le i) s).trans_lt h1,
        h2.trans_le ((σ.I 0).b_mono i _ (Fin.le_last i) s)⟩
    have h := σ.proper _ (by
      rintro _ ⟨u, hu, rfl⟩ i
      rw [Fin.fin_one_eq_zero i]
      exact ordConnected_Ioo.uIcc_subset (hends ht.1 ht.2) (hends ht'.1 ht'.2) hu) hK
    suffices hset : {y | y ∈ Total.toAmbient '' σ.M ∧ ambientHeight r 0 y ∈ uIcc t t'} =
        Total.toAmbient ''
          (σ.M ∩ Prod.snd ⁻¹' ((fun u : ℝ => ((fun _ : Fin 1 => u), s)) '' uIcc t t')) by
      rw [hset]
      exact h.image Total.continuous_toAmbient
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, _, hy, Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)⟩, rfl⟩
      rw [Fin.fin_one_eq_zero i]
      rfl
    · rintro ⟨x, ⟨hx, u, hu, hxu⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      show x.2.1 0 ∈ uIcc t t'
      rw [← congrFun (congrArg Prod.fst hxu) 0]
      exact hu
  · rintro _ ⟨x, hx, rfl⟩ hxt
    have hint : ∃ i : Fin (k 0 + 1),
        (σ.I 0).a i x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b i x.2.2 := by
      rw [Subsingleton.elim x.2.2 s]
      rcases hxt with h | h
      · exact ⟨j, (le_of_lt ht.1).trans_eq h.symm, h.trans_le ht.2.le⟩
      · exact ⟨j', (le_of_lt ht'.1).trans_eq h.symm, h.trans_le ht'.2.le⟩
    obtain ⟨i, hi, hi'⟩ := hint
    obtain ⟨V, B, ψ, q, -, hxV, -, -, -, -, hq, huniq⟩ := σ.exists_section hx (heightChart r 0)
      ((1 : ℝ), 0) (fun h => one_ne_zero (congrArg Prod.fst h))
      (fun e he => congrArg Prod.snd he) (σ.exists_bijective_heightChart hx hi hi')
    obtain ⟨p, hp⟩ := huniq x hx hxV
    let q' : verticalBundle σ.M :=
      ⟨((q p).1.1, σ.lineValue (q p) • (q p).1.2), (q p).2.1,
        Submodule.smul_mem _ _ (q p).2.2⟩
    have hv : σ.lineValue q' = σ.lineValue (q p) * σ.lineValue (q p) := by
      show (σ.triv ⟨(q p).1.1, (q p).2.1⟩ (σ.lineValue (q p) • ⟨(q p).1.2, (q p).2.2⟩) :
        EuclideanSpace ℝ (Fin 1)) 0 = _
      rw [map_smul]
      rfl
    refine ⟨_, ⟨q', congrArg Total.toAmbient hp, rfl,
      by rw [hv]; exact mul_self_pos.2 (hq p).1⟩, ?_⟩
    have h1 : (q p).1.2.2 0 = 1 := congrArg Prod.fst (hq p).2.2.2.2.1
    have h2 : ambientHeight r 0 (q'.1.2.1, q'.1.2.2, 0) = σ.lineValue (q p) * (q p).1.2.2 0 := rfl
    rw [h2, h1, mul_one]
    exact (hq p).1

end HigherBord
