/-
The unordered tuples with prescribed numbers of points in two disjoint open sets.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth

/-!
# Blocks of unordered tuples

For disjoint open sets `U`, `W` of a Riemann surface the union of an unordered `a`-tuple of points
of `U` and an unordered `b`-tuple of points of `W` is a biholomorphism of `Sym^a(U) × Sym^b(W)`
onto an open set of `Sym^(a+b)`.  In coordinates it multiplies two monic polynomials; the factor
of the roots in `U` is recovered from the product as the coefficients of the polynomial in which
the other roots are moved to zero, which depend analytically on those of the product.

## Main results

* `FloerAnalysis.Stab.appendTuple`: the union; `FloerAnalysis.Stab.points_appendTuple`.
* `FloerAnalysis.Stab.blockChart`: the open piece, with its values and domain.
* `FloerAnalysis.Stab.contMDiffOn_blockChart`, `FloerAnalysis.Stab.contMDiffOn_blockChart_symm`
  and their forms over the reals: it is holomorphic and smooth both ways.
-/

open Polynomial Topology Set SymmetricProductSpace Filter

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] {a b : ℕ}

/-- The union of two unordered tuples. -/
def appendTuple (p : SymmetricProductSpace S a × SymmetricProductSpace S b) :
    SymmetricProductSpace S (a + b) :=
  mk (Fin.append (Function.surjInv mk_surjective p.1) (Function.surjInv mk_surjective p.2))

/-- The points of a union. -/
theorem points_appendTuple (p : SymmetricProductSpace S a × SymmetricProductSpace S b) :
    points (appendTuple p) = points p.1 + points p.2 := by
  rw [appendTuple, points_mk, List.ofFn_fin_append, ← Multiset.coe_add, ← points_mk, ← points_mk,
    Function.surjInv_eq mk_surjective, Function.surjInv_eq mk_surjective]

/-- The union of the images of ordered tuples is the image of their concatenation. -/
theorem appendTuple_mk (p : Fin a → S) (q : Fin b → S) :
    appendTuple (mk p, mk q) = mk (Fin.append p q) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_appendTuple, points_mk, points_mk, points_mk, List.ofFn_fin_append, Multiset.coe_add]

/-- The union is continuous. -/
theorem continuous_appendTuple : Continuous (appendTuple (S := S) (a := a) (b := b)) := by
  refine ((isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff).1 ?_
  refine (mk.continuous.comp (continuous_pi fun i => ?_)).congr fun p =>
    (appendTuple_mk p.1 p.2).symm
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  · simp only [Fin.append_right]
    exact (continuous_apply i).comp continuous_snd

/-- The union is an open map. -/
theorem isOpenMap_appendTuple : IsOpenMap (appendTuple (S := S) (a := a) (b := b)) := by
  intro V hV
  let e : (Fin a → S) × (Fin b → S) → (Fin (a + b) → S) := fun p => Fin.append p.1 p.2
  have he : IsOpenMap e := IsOpenMap.of_inverse
    (f' := fun q => (fun i => q (Fin.castAdd b i), fun i => q (Fin.natAdd a i)))
    ((continuous_pi fun i => continuous_apply _).prodMk (continuous_pi fun i => continuous_apply _))
    (fun q => Fin.append_castAdd_natAdd) (fun p => by simp [e])
  have hi : appendTuple '' V = mk '' (e '' (Prod.map mk mk ⁻¹' V)) := by
    ext s
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      obtain ⟨p, rfl⟩ := mk_surjective x
      obtain ⟨q, rfl⟩ := mk_surjective y
      exact ⟨e (p, q), ⟨(p, q), h, rfl⟩, (appendTuple_mk p q).symm⟩
    · rintro ⟨-, ⟨⟨p, q⟩, h, rfl⟩, rfl⟩
      exact ⟨(mk p, mk q), h, appendTuple_mk p q⟩
  rw [hi]
  exact isOpenMap_mk _ (he _ (hV.preimage (mk.continuous.prodMap mk.continuous)))

/-- On tuples of points of two disjoint sets the union is injective. -/
theorem injOn_appendTuple {U W : Set S} (h : Disjoint U W) :
    InjOn appendTuple {p : SymmetricProductSpace S a × SymmetricProductSpace S b |
      (∀ x ∈ points p.1, x ∈ U) ∧ ∀ x ∈ points p.2, x ∈ W} := by
  classical
  have key : ∀ p : SymmetricProductSpace S a × SymmetricProductSpace S b,
      (∀ x ∈ points p.1, x ∈ U) → (∀ x ∈ points p.2, x ∈ W) →
      (points (appendTuple p)).filter (· ∈ U) = points p.1 ∧
        (points (appendTuple p)).filter (· ∉ U) = points p.2 := fun p h1 h2 => by
    have h2' : ∀ x ∈ points p.2, x ∉ U := fun x hx hxU => disjoint_left.1 h hxU (h2 x hx)
    rw [points_appendTuple, Multiset.filter_add, Multiset.filter_add]
    refine ⟨?_, ?_⟩
    · rw [Multiset.filter_eq_self.2 h1, Multiset.filter_eq_nil.2 h2', add_zero]
    · rw [Multiset.filter_eq_self.2 h2', Multiset.filter_eq_nil.2 (fun x hx hn => hn (h1 x hx)),
        zero_add]
  intro p hp q hq he
  obtain ⟨p1, p2⟩ := key p hp.1 hp.2
  obtain ⟨q1, q2⟩ := key q hq.1 hq.2
  exact Prod.ext (SymmetricProductSpace.ext (by rw [← p1, ← q1, he]))
    (SymmetricProductSpace.ext (by rw [← p2, ← q2, he]))

variable [Nonempty S] {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)

/-- **The block**: for disjoint open sets the union is a homeomorphism of `Sym^a(U) × Sym^b(W)`
onto an open set. -/
def blockChart : OpenPartialHomeomorph (SymmetricProductSpace S a × SymmetricProductSpace S b)
    (SymmetricProductSpace S (a + b)) :=
  have : Nonempty (SymmetricProductSpace S a × SymmetricProductSpace S b) :=
    ⟨(mk fun _ => Classical.arbitrary S, mk fun _ => Classical.arbitrary S)⟩
  OpenPartialHomeomorph.ofContinuousOpen (injOn_appendTuple hd).toPartialEquiv
    continuous_appendTuple.continuousOn isOpenMap_appendTuple
    ((isOpen_setOf_forall_mem hU).prod (isOpen_setOf_forall_mem hW))

/-- The block is the union. -/
theorem coe_blockChart : ⇑(blockChart (a := a) (b := b) hU hW hd) = appendTuple := rfl

/-- The block is defined on `Sym^a(U) × Sym^b(W)`. -/
theorem mem_blockChart_source {p : SymmetricProductSpace S a × SymmetricProductSpace S b} :
    p ∈ (blockChart hU hW hd).source ↔
      (∀ x ∈ points p.1, x ∈ U) ∧ ∀ x ∈ points p.2, x ∈ W := Iff.rfl

open Classical in
/-- The image of the block: the tuples with exactly `b` points in `W` and the others in `U`. -/
theorem mem_blockChart_target {s : SymmetricProductSpace S (a + b)} :
    s ∈ (blockChart (a := a) (b := b) hU hW hd).target ↔
      (∀ x ∈ points s, x ∈ U ∪ W) ∧ (points s).countP (· ∈ W) = b := by
  constructor
  · intro hs
    obtain ⟨h1, h2⟩ := (mem_blockChart_source hU hW hd).1 ((blockChart hU hW hd).map_target hs)
    have he := (blockChart hU hW hd).right_inv hs
    rw [coe_blockChart] at he
    rw [← he, points_appendTuple, Multiset.countP_add,
      Multiset.countP_eq_zero.2 fun x hx hxW => disjoint_left.1 hd (h1 x hx) hxW,
      Multiset.countP_eq_card.2 h2, card_points, zero_add]
    exact ⟨fun x hx => (Multiset.mem_add.1 hx).imp (h1 x) (h2 x), rfl⟩
  · rintro ⟨hmem, hcount⟩
    have hsplit := Multiset.filter_add_not (· ∈ W) (points s)
    rw [Multiset.countP_eq_card_filter] at hcount
    have hcardU : Multiset.card ((points s).filter (· ∉ W)) = a := by
      have := congrArg Multiset.card hsplit
      rw [Multiset.card_add, card_points, hcount] at this
      omega
    set x : SymmetricProductSpace S a := ⟨(points s).filter (· ∉ W), hcardU⟩
    set y : SymmetricProductSpace S b := ⟨(points s).filter (· ∈ W), hcount⟩
    have hs : appendTuple (x, y) = s := SymmetricProductSpace.ext (by
      rw [points_appendTuple]
      exact (add_comm _ _).trans hsplit)
    refine hs ▸ (blockChart hU hW hd).map_source ((mem_blockChart_source hU hW hd).2
      ⟨fun z hz => ?_, fun z hz => (Multiset.mem_filter.1 hz).2⟩)
    obtain ⟨hzs, hzW⟩ := Multiset.mem_filter.1 hz
    exact (hmem z hzs).resolve_right hzW

/-! ### In coordinates -/

/-- The lower coefficients of the product of the monic polynomials with given lower
coefficients. -/
def mulCoefficients (e : (Fin a → ℂ) × (Fin b → ℂ)) : Fin (a + b) → ℂ :=
  fun i => (monicPolynomial e.1 * monicPolynomial e.2).coeff i

/-- The product has coefficients that are polynomials in those of the factors. -/
theorem contDiff_mulCoefficients {n : ℕ∞ω} :
    ContDiff ℂ n (mulCoefficients (a := a) (b := b)) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [mulCoefficients, coeff_mul]
  refine ContDiff.sum fun x _ => ?_
  simp only [monicPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
  refine (contDiff_const.add (ContDiff.sum fun j _ => ?_)).mul
    (contDiff_const.add (ContDiff.sum fun j _ => ?_)) <;> split_ifs
  exacts [(contDiff_apply ℂ ℂ j).comp contDiff_fst, contDiff_const,
    (contDiff_apply ℂ ℂ j).comp contDiff_snd, contDiff_const]

omit [Nonempty S] in
/-- In coordinates the union is the product. -/
theorem coefficients_appendTuple (f : S → ℂ)
    (p : SymmetricProductSpace S a × SymmetricProductSpace S b) :
    coefficients f (appendTuple p) = mulCoefficients (coefficients f p.1, coefficients f p.2) := by
  funext i
  rw [mulCoefficients, monicPolynomial_coefficients, monicPolynomial_coefficients, coefficients,
    points_appendTuple, Multiset.map_add, Multiset.prod_add]

open Classical in
/-- The coordinate, with the points outside `U` moved to zero. -/
def cutCoordinate (φ : OpenPartialHomeomorph S ℂ) (U : Set S) (z : ℂ) : ℂ :=
  if φ.symm z ∈ U then z else 0

variable (φ : OpenPartialHomeomorph S ℂ)

/-- The coordinates of the points in `U` of the tuple with the coordinates `e`: the upper
coefficients of the polynomial in which the other roots are moved to zero. -/
def partCoefficients (U : Set S) {n : ℕ} (hn : a + b = n) (e : Fin n → ℂ) : Fin a → ℂ :=
  fun i => coefficients (cutCoordinate φ U) (ofCoefficients (fun z => z) e)
    ⟨i + b, hn ▸ Nat.add_lt_add_right i.2 b⟩

omit [Nonempty S] in
include hU hW hd in
/-- They are analytic where all roots are coordinates of points of `U` and `W`. -/
theorem analyticAt_partCoefficients {n : ℕ} (hn : a + b = n) {e : Fin n → ℂ}
    (he : ∀ z ∈ (monicPolynomial e).roots, z ∈ φ.target ∧ φ.symm z ∈ U ∪ W) :
    AnalyticAt ℂ (partCoefficients φ U hn) e := by
  have hO := φ.isOpen_inter_preimage_symm (hU.union hW)
  have hA := analyticAt_coefficients_ofCoefficients_of_sum (h := cutCoordinate φ U) (e₀ := e)
    fun j => analyticAt_sum_roots hO (g := fun z => cutCoordinate φ U z ^ j) (fun z hz => by
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases hz.2 with hzU | hzW
      · refine (differentiableAt_id.pow j).congr_of_eventuallyEq ?_
        filter_upwards [(φ.isOpen_inter_preimage_symm hU).mem_nhds ⟨hz.1, hzU⟩] with w hw
        simp [cutCoordinate, if_pos (show φ.symm w ∈ U from hw.2)]
      · refine (differentiableAt_const ((0 : ℂ) ^ j)).congr_of_eventuallyEq ?_
        filter_upwards [(φ.isOpen_inter_preimage_symm hW).mem_nhds ⟨hz.1, hzW⟩] with w hw
        simp [cutCoordinate, if_neg (disjoint_right.1 hd (show φ.symm w ∈ W from hw.2))]) he
  rw [analyticAt_pi_iff] at hA
  exact analyticAt_pi_iff.2 fun i => hA ⟨i + b, hn ▸ Nat.add_lt_add_right i.2 b⟩

omit [Nonempty S] in
/-- They are the coordinates of the part in `U`. -/
theorem partCoefficients_coefficients {n : ℕ} (hn : a + b = n) {s : SymmetricProductSpace S n}
    {x : SymmetricProductSpace S a} {y : SymmetricProductSpace S b}
    (hs : points s = points x + points y) (hx : ∀ z ∈ points x, z ∈ U)
    (hy : ∀ z ∈ points y, z ∉ U) (hφ : ∀ z ∈ points s, z ∈ φ.source) :
    partCoefficients φ U hn (coefficients φ s) = coefficients φ x := by
  classical
  funext i
  have hval : ∀ z ∈ points s, cutCoordinate φ U (φ z) = if z ∈ U then φ z else 0 := fun z hz => by
    rw [cutCoordinate, φ.left_inv (hφ z hz)]
  show ((((points (ofCoefficients (fun z => z) (coefficients φ s))).map
    fun z => X - C (cutCoordinate φ U z))).prod).coeff (i + b) = _
  rw [points_ofCoefficients, roots_monicPolynomial_coefficients, Multiset.map_map,
    Multiset.map_map]
  rw [hs] at hval ⊢
  have e1 : (points x).map (((fun z => X - C (cutCoordinate φ U z)) ∘ fun z => z) ∘ φ) =
      (points x).map fun z => X - C (φ z) := Multiset.map_congr rfl fun z hz => by
    simp [hval z (Multiset.mem_add.2 (Or.inl hz)), hx z hz]
  have e2 : (points y).map (((fun z => X - C (cutCoordinate φ U z)) ∘ fun z => z) ∘ φ) =
      (points y).map fun _ => (X : ℂ[X]) := Multiset.map_congr rfl fun z hz => by
    simp [hval z (Multiset.mem_add.2 (Or.inr hz)), hy z hz]
  rw [Multiset.map_add, Multiset.prod_add, e1, e2, Multiset.map_const', Multiset.prod_replicate,
    card_points, coeff_mul_X_pow]
  rfl

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- In a chart that holds the points the inverse of the block is analytic. -/
theorem exists_blockChart_symm_inChart {s : SymmetricProductSpace S (a + b)}
    (hs : s ∈ (blockChart (a := a) (b := b) hU hW hd).target) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, s ∈ (chart φ).source ∧
      (blockChart hU hW hd).symm s ∈ ((chart φ).prod (chart φ)).source ∧
      ∃ F : (Fin (a + b) → ℂ) → (Fin a → ℂ) × (Fin b → ℂ), ContDiffAt ℂ ω F (chart φ s) ∧
        ∀ᶠ e in 𝓝 (chart φ s), ((chart φ).prod (chart φ))
          ((blockChart hU hW hd).symm ((chart φ).symm e)) = F e := by
  obtain ⟨φ, hφ, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source s
  have hsplit : ∀ t ∈ (blockChart (a := a) (b := b) hU hW hd).target,
      points t = points ((blockChart hU hW hd).symm t).1 + points ((blockChart hU hW hd).symm t).2 :=
    fun t ht => by
      conv_lhs => rw [← (blockChart hU hW hd).right_inv ht]
      rw [coe_blockChart, points_appendTuple]
  have hmem := (hsplit s hs)
  have hback : ∀ z ∈ (monicPolynomial (chart φ s)).roots,
      z ∈ φ.target ∧ φ.symm z ∈ U ∪ W := by
    intro z hz
    rw [show chart φ s = coefficients φ s from rfl, roots_monicPolynomial_coefficients] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [φ.left_inv (hsrc x hx)]
    exact ⟨φ.map_source (hsrc x hx), ((mem_blockChart_target hU hW hd).1 hs).1 x hx⟩
  refine ⟨φ, hφ, hsrc, ⟨fun x hx => hsrc x (hmem ▸ Multiset.mem_add.2 (Or.inl hx)),
    fun x hx => hsrc x (hmem ▸ Multiset.mem_add.2 (Or.inr hx))⟩,
    fun e => (partCoefficients φ U rfl e, partCoefficients φ W (Nat.add_comm b a) e),
    ((analyticAt_partCoefficients hU hW hd φ rfl hback).prod
      (analyticAt_partCoefficients hW hU hd.symm φ (Nat.add_comm b a)
        fun z hz => ⟨(hback z hz).1, (hback z hz).2.symm⟩)).contDiffAt, ?_⟩
  have hev : (chart φ).target ∩ (chart φ).symm ⁻¹'
      (blockChart (a := a) (b := b) hU hW hd).target ∈ 𝓝 (chart φ s) :=
    inter_mem ((chart φ).open_target.mem_nhds ((chart φ).map_source hsrc))
      (((chart φ).continuousAt_symm ((chart φ).map_source hsrc)).preimage_mem_nhds
        ((blockChart hU hW hd).open_target.mem_nhds (by rwa [(chart φ).left_inv hsrc])))
  filter_upwards [hev] with e ⟨he, het⟩
  set t := (chart φ).symm e with ht
  obtain ⟨h1, h2⟩ := (mem_blockChart_source hU hW hd).1 ((blockChart hU hW hd).map_target het)
  have hte : coefficients φ t = e := (chart φ).right_inv he
  have htsrc : ∀ z ∈ points t, z ∈ φ.source := (chart φ).map_target he
  refine Prod.ext ?_ ?_
  · exact ((by rw [hte] : partCoefficients φ U rfl e = partCoefficients φ U rfl (coefficients φ t)).trans
      (partCoefficients_coefficients φ rfl (hsplit t het) h1
        (fun z hz hzU => disjoint_left.1 hd hzU (h2 z hz)) htsrc)).symm
  · exact ((by rw [hte] : partCoefficients φ W (Nat.add_comm b a) e =
        partCoefficients φ W (Nat.add_comm b a) (coefficients φ t)).trans
      (partCoefficients_coefficients φ (Nat.add_comm b a) ((hsplit t het).trans (add_comm _ _)) h2
        (fun z hz hzW => disjoint_left.1 hd (h1 z hz) hzW) htsrc)).symm

/-- In a chart that holds the points the union is the product of polynomials. -/
theorem exists_appendTuple_inChart (p : SymmetricProductSpace S a × SymmetricProductSpace S b) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, p ∈ ((chart φ).prod (chart φ)).source ∧
      appendTuple p ∈ (chart φ).source ∧ ∀ᶠ e in 𝓝 (((chart φ).prod (chart φ)) p),
        chart φ (appendTuple (((chart φ).prod (chart φ)).symm e)) = mulCoefficients e := by
  obtain ⟨φ, hφ, h⟩ := exists_mem_maximalAtlas_forall_mem_source (appendTuple p)
  have hp : p ∈ ((chart φ).prod (chart φ)).source :=
    ⟨fun x hx => h x (by rw [points_appendTuple]; exact Multiset.mem_add.2 (Or.inl hx)),
      fun x hx => h x (by rw [points_appendTuple]; exact Multiset.mem_add.2 (Or.inr hx))⟩
  refine ⟨φ, hφ, hp, h, ?_⟩
  filter_upwards [((chart φ).prod (chart φ)).open_target.mem_nhds
    (((chart φ).prod (chart φ)).map_source hp)] with e he
  change coefficients φ (appendTuple _) = _
  rw [coefficients_appendTuple]
  exact congrArg mulCoefficients (((chart φ).prod (chart φ)).right_inv he)

/-- The union is holomorphic. -/
theorem contMDiffOn_blockChart :
    ContMDiffOn ((𝓘(ℂ, Fin a → ℂ)).prod 𝓘(ℂ, Fin b → ℂ)) 𝓘(ℂ, Fin (a + b) → ℂ) ω
      (blockChart (a := a) (b := b) hU hW hd) (blockChart (a := a) (b := b) hU hW hd).source := by
  intro p _
  obtain ⟨φ, hφ, hp, hq, hev⟩ := exists_appendTuple_inChart p
  have hc {d : ℕ} := IsManifold.subset_maximalAtlas (n := ω) (I := 𝓘(ℂ, Fin d → ℂ))
    (chart_mem_atlas_symmetricProduct (d := d) hφ)
  refine ((contMDiffAt_iff_of_mem_maximalAtlas (n := ω)
    (IsManifold.mem_maximalAtlas_prod hc hc) hc hp hq).2
    ⟨continuous_appendTuple.continuousAt, ?_⟩).contMDiffWithinAt
  exact (contDiff_mulCoefficients.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The union is smooth over the reals. -/
theorem contMDiffOn_blockChart_real :
    ContMDiffOn ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞
      (blockChart (a := a) (b := b) hU hW hd) (blockChart (a := a) (b := b) hU hW hd).source := by
  intro p _
  obtain ⟨φ, hφ, hp, hq, hev⟩ := exists_appendTuple_inChart p
  have hc {d : ℕ} := IsManifold.subset_maximalAtlas (n := ∞) (I := 𝓘(ℝ, Fin d → ℂ))
    (chart_mem_atlas_symmetricProduct (d := d) hφ)
  refine ((contMDiffAt_iff_of_mem_maximalAtlas (n := ∞)
    (IsManifold.mem_maximalAtlas_prod hc hc) hc hp hq).2
    ⟨continuous_appendTuple.continuousAt, ?_⟩).contMDiffWithinAt
  exact ((contDiff_mulCoefficients.restrict_scalars ℝ).contDiffAt.congr_of_eventuallyEq
    hev).contDiffWithinAt

/-- The inverse of the block is holomorphic. -/
theorem contMDiffOn_blockChart_symm :
    ContMDiffOn 𝓘(ℂ, Fin (a + b) → ℂ) ((𝓘(ℂ, Fin a → ℂ)).prod 𝓘(ℂ, Fin b → ℂ)) ω
      (blockChart (a := a) (b := b) hU hW hd).symm
      (blockChart (a := a) (b := b) hU hW hd).target := by
  intro s hs
  obtain ⟨φ, hφ, hsrc, hp, F, hF, hev⟩ := exists_blockChart_symm_inChart hU hW hd hs
  have hc {d : ℕ} := IsManifold.subset_maximalAtlas (n := ω) (I := 𝓘(ℂ, Fin d → ℂ))
    (chart_mem_atlas_symmetricProduct (d := d) hφ)
  refine ((contMDiffAt_iff_of_mem_maximalAtlas (n := ω) hc
    (IsManifold.mem_maximalAtlas_prod hc hc) hsrc hp).2
    ⟨(blockChart hU hW hd).continuousAt_symm hs, ?_⟩).contMDiffWithinAt
  exact (hF.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The inverse of the block is smooth over the reals. -/
theorem contMDiffOn_blockChart_symm_real :
    ContMDiffOn 𝓘(ℝ, Fin (a + b) → ℂ) ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) ∞
      (blockChart (a := a) (b := b) hU hW hd).symm
      (blockChart (a := a) (b := b) hU hW hd).target := by
  intro s hs
  obtain ⟨φ, hφ, hsrc, hp, F, hF, hev⟩ := exists_blockChart_symm_inChart hU hW hd hs
  have hc {d : ℕ} := IsManifold.subset_maximalAtlas (n := ∞) (I := 𝓘(ℝ, Fin d → ℂ))
    (chart_mem_atlas_symmetricProduct (d := d) hφ)
  refine ((contMDiffAt_iff_of_mem_maximalAtlas (n := ∞) hc
    (IsManifold.mem_maximalAtlas_prod hc hc) hsrc hp).2
    ⟨(blockChart hU hW hd).continuousAt_symm hs, ?_⟩).contMDiffWithinAt
  exact (((hF.restrict_scalars ℝ).of_le le_top).congr_of_eventuallyEq hev).contDiffWithinAt

end FloerAnalysis.Stab
