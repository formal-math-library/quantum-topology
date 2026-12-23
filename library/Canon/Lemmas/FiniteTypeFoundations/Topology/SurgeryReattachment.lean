/-
Surgery along framed solid tori: remove them and attach solid tori again.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian
import Canon.Lemmas.FloerAnalysis.SURG.ExpArg
import Canon.Lemmas.Links3.Topology.SurgeryCaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.SolidTorus

/-!
# Surgery by removing and attaching solid tori

Surgery on a framed link removes a regular neighbourhood of each component and attaches a solid
torus in its place, by any homeomorphism of the boundaries which takes a meridian to the parallel
that gives the framing.  The relations `IsSurgeryRelBoundary` and `Cobordism.IsSurgeryAlong` glue
along open sets by one standard map instead.  The two descriptions agree: two attaching maps with
the same image of a meridian differ by a homeomorphism which extends to the solid torus.

## Main results

* `FiniteTypeFoundations.Cobordism.isSurgeryAlong_iff_exists_isReattachment`: surgery along a framed
  link in a cobordism.
* `FiniteTypeFoundations.isSurgeryRelBoundary_iff_exists_isReattachment`: surgery rel boundary in a
  3-manifold.
-/

open Function Set Metric Topology Clasper SolidTorusExtension
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {ι X M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- What is left when the open solid tori `κ i` are removed. -/
abbrev solidToriExterior (κ : ι → ℝ × ℂ → M) : Set M :=
  (⋃ i, κ i '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))ᶜ

/-- The space `M'` is the space `M` with the open solid tori `κ i` removed and solid tori attached
in their place **so that a meridian of each is identified with the parallel `t ↦ κ i (t, 1)`**: `c`
is the inclusion of what is left of `M`, and `s i` is that of the attached solid torus `D² × S¹`. -/
structure IsReattachment (κ : ι → ℝ × ℂ → M) (c : solidToriExterior κ → M')
    (s : ι → closedBall (0 : ℂ) 1 × Circle → M') : Prop where
  /-- The exterior of the removed solid tori is a closed part of `M'`. -/
  isClosedEmbedding : IsClosedEmbedding c
  /-- The attached solid tori are embedded. -/
  isEmbedding : ∀ i, IsEmbedding (s i)
  /-- The attached solid tori are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (s i)) (range (s j))
  /-- The parts cover `M'`. -/
  cover : range c ∪ ⋃ i, range (s i) = univ
  /-- An attached solid torus meets the exterior in its boundary. -/
  meet : ∀ i, range c ∩ range (s i) = s i '' {z | ‖(z.1 : ℂ)‖ = 1}
  /-- Its boundary is the torus from which the old solid torus was removed. -/
  boundary : ∀ i, s i '' {z | ‖(z.1 : ℂ)‖ = 1} = c '' {p | ∃ t w, ‖w‖ = 1 ∧ κ i (t, w) = p}
  /-- A meridian is identified with the parallel which gives the framing. -/
  meridian : ∀ i, s i '' {z | ‖(z.1 : ℂ)‖ = 1 ∧ z.2 = 1} = c '' {p | ∃ t, κ i (t, 1) = p}

/-- The solid torus without its core. -/
abbrev CorelessTorus : Type :=
  {q : Circle × closedBall (0 : ℂ) 1 // (q.2 : ℂ) ≠ 0}

/-- The polar form of a complex number. -/
theorem norm_mul_exp_arg (w : ℂ) : (‖w‖ : ℂ) * (Circle.exp w.arg : ℂ) = w :=
  (congrArg _ (Circle.coe_exp _)).trans (Complex.norm_mul_exp_arg_mul_I w)

/-- The direction of a multiple of a point of the circle. -/
theorem arg_exp_norm_mul {w : ℂ} (hw : w ≠ 0) (u : Circle) :
    Circle.exp ((‖w‖ : ℂ) * (u : ℂ)).arg = u := by
  have h := norm_mul_exp_arg ((‖w‖ : ℂ) * (u : ℂ))
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm] at h
  exact Circle.coe_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) h)

/-- The direction of a function without zeros is continuous. -/
theorem continuous_exp_arg {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} (hf : Continuous f)
    (h0 : ∀ y, f y ≠ 0) : Continuous fun y => Circle.exp (f y).arg :=
  continuous_iff_continuousAt.2 fun y =>
    (FloerAnalysis.Surgery.continuousAt_exp_arg (h0 y)).comp (f := f) hf.continuousAt

/-- The exchange `(e^{it}, r e^{iθ}) ↦ (r e^{it}, e^{-iθ})` of the two circles of a solid torus
without its core. -/
def exchange : CorelessTorus ≃ₜ {z : closedBall (0 : ℂ) 1 × Circle // (z.1 : ℂ) ≠ 0} where
  toFun q := ⟨(⟨(‖(q.1.2 : ℂ)‖ : ℂ) * (q.1.1 : ℂ), by
      simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 q.1.2.2⟩,
    (Circle.exp (q.1.2 : ℂ).arg)⁻¹), by simpa using q.2⟩
  invFun z := ⟨(Circle.exp (z.1.1 : ℂ).arg, ⟨(‖(z.1.1 : ℂ)‖ : ℂ) * ((z.1.2⁻¹ : Circle) : ℂ), by
      simpa [-Circle.coe_inv, Circle.norm_coe] using mem_closedBall_zero_iff.1 z.1.1.2⟩),
    by simpa using z.2⟩
  left_inv q := by
    obtain ⟨⟨u, w, hw⟩, h0⟩ := q
    refine Subtype.ext (Prod.ext (arg_exp_norm_mul h0 u) (Subtype.ext ?_))
    simp [Circle.norm_coe]
  right_inv z := by
    obtain ⟨⟨⟨v, hv⟩, ζ⟩, h0⟩ := z
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (inv_eq_iff_eq_inv.2 (arg_exp_norm_mul h0 ζ⁻¹)))
    simp [-Circle.coe_inv, Circle.norm_coe]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · fun_prop
    · exact (continuous_exp_arg (by fun_prop) fun q => q.2).inv
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _
    · exact continuous_exp_arg (by fun_prop) fun q => q.2
    · fun_prop

variable {κ : ι → ℝ × ℂ → M}
  {c : solidToriExterior κ → M'}
  {s : ι → closedBall (0 : ℂ) 1 × Circle → M'}

/-- A point of a closed solid torus is in the open solid tori unless it is on the boundary. -/
theorem mem_image_ball {b : ι → C(Circle × closedBall (0 : ℂ) 1, M)}
    (hb : ∀ i t v, b i (Circle.exp t, v) = κ i (t, v))
    (hbi : ∀ i j p q, b i p = b j q → i = j ∧ p = q) (i : ι) (q : Circle × closedBall (0 : ℂ) 1) :
    b i q ∈ ⋃ i, κ i '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) ↔ ‖(q.2 : ℂ)‖ ≠ 1 := by
  obtain ⟨u, w⟩ := q
  constructor
  · intro h
    obtain ⟨j, ⟨t, v⟩, hv, e⟩ := mem_iUnion.1 h
    have hv1 := mem_ball_zero_iff.1 hv.2
    rw [← hb j t ⟨v, mem_closedBall_zero_iff.2 hv1.le⟩] at e
    obtain ⟨-, e⟩ := hbi _ _ _ _ e
    rw [← e]
    exact hv1.ne
  · intro hw
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact mem_iUnion.2 ⟨i, (t, w), ⟨trivial, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 w.2).lt_of_ne hw)⟩, (hb i t w).symm⟩

/-- Solid tori attached by the standard map present the space as a regluing. -/
theorem IsReattachment.exists_isTopologicalRegluing [Finite ι] [T2Space M]
    (hM' : TopManifold.IsTopologicalManifold 3 M')
    {b : ι → C(Circle × closedBall (0 : ℂ) 1, M)}
    (hb : ∀ i t v, b i (Circle.exp t, v) = κ i (t, v))
    (hbi : ∀ i j p q, b i p = b j q → i = j ∧ p = q)
    (hext : IsOpen (⋃ i, κ i '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1)))
    (h : IsReattachment κ c s)
    (hs : ∀ i u ζ p, p.1 = b i (u, circleToDisc ζ⁻¹) → s i (circleToDisc u, ζ) = c p) :
    ∃ φ ν, IsTopologicalRegluing κ φ ν ∧ ∀ p, φ p.1 = c p := by
  have : T2Space M' := hM'.2.1
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hcore (p : M) : p ∈ GraphClasper.tubeCores κ ↔ ∃ i u, b i (u, o) = p := by
    simp only [GraphClasper.tubeCores, mem_iUnion, mem_range]
    refine exists_congr fun i => ⟨fun ⟨t, ht⟩ => ⟨Circle.exp t, (hb i t o).trans ht⟩, ?_⟩
    rintro ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact ⟨t, (hb i t o).symm.trans hu⟩
  let A : Set M := (GraphClasper.tubeCores κ)ᶜ
  let B : Set M' := {y | ∀ i ζ, s i (o, ζ) ≠ y}
  -- the two pieces in each of the two spaces
  let T : ι × Circle × closedBall (0 : ℂ) 1 → M := fun z => b z.1 z.2
  let S : ι × closedBall (0 : ℂ) 1 × Circle → M' := fun z => s z.1 z.2
  have hT : IsClosedEmbedding T :=
    (continuous_prod_of_discrete_left.2 fun i => (b i).continuous).isClosedEmbedding
      fun z z' e => Prod.ext (hbi _ _ _ _ e).1 (hbi _ _ _ _ e).2
  have hS : IsClosedEmbedding S := by
    refine (continuous_prod_of_discrete_left.2 fun i =>
      (h.isEmbedding i).continuous).isClosedEmbedding ?_
    rintro ⟨i, z⟩ ⟨j, z'⟩ (e : s i z = s j z')
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (h.disjoint hij) (mem_range_self z) (e ▸ mem_range_self z')
    rw [(h.isEmbedding i).injective e]
  let a' : ι × CorelessTorus → M := fun z => T (z.1, z.2.1)
  let b' : ι × CorelessTorus → M' := fun z => S (z.1, (exchange z.2).1)
  have ea' : IsEmbedding a' := hT.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have eb' : IsEmbedding b' := hS.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp exchange.isEmbedding))
  have ha : range (Subtype.val : solidToriExterior κ → M) =
      solidToriExterior κ ∩ A := by
    rw [Subtype.range_coe, eq_comm, inter_eq_left]
    intro p hp hpc
    obtain ⟨i, u, rfl⟩ := (hcore p).1 hpc
    exact hp ((mem_image_ball hb hbi i _).2 (by simp [o]))
  have ha' : range a' = range T ∩ A := by
    ext p
    constructor
    · rintro ⟨⟨i, q, hq⟩, rfl⟩
      refine ⟨mem_range_self _, fun hc => ?_⟩
      obtain ⟨j, u, e⟩ := (hcore _).1 hc
      exact hq
        (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) (hbi _ _ _ _ e).2).symm
    · rintro ⟨⟨⟨i, u, w⟩, rfl⟩, hp⟩
      refine ⟨(i, ⟨(u, w), fun hw => hp ((hcore _).2 ⟨i, u, ?_⟩)⟩), rfl⟩
      exact congrArg (fun x => b i (u, x)) (Subtype.ext hw.symm)
  have hb₁ : range c = range c ∩ B := by
    rw [eq_comm, inter_eq_left]
    rintro _ ⟨p, rfl⟩ i ζ e
    obtain ⟨z, hz, e'⟩ := (h.meet i).subset ⟨mem_range_self p, e ▸ mem_range_self _⟩
    rw [← e, (h.isEmbedding i).injective.eq_iff] at e'
    subst e'
    simp [o] at hz
  have hb' : range b' = range S ∩ B := by
    ext y
    constructor
    · rintro ⟨⟨i, q⟩, rfl⟩
      refine ⟨mem_range_self _, fun j ζ e => ?_⟩
      have e' := hS.injective (a₁ := (j, o, ζ)) (a₂ := (i, (exchange q).1)) e
      exact (exchange q).2 (congrArg
        (fun x : ι × closedBall (0 : ℂ) 1 × Circle => (x.2.1 : ℂ)) e').symm
    · rintro ⟨⟨⟨i, v, ζ⟩, rfl⟩, hp⟩
      refine ⟨(i, exchange.symm ⟨(v, ζ), fun hv => hp i ζ ?_⟩), ?_⟩
      · exact congrArg (fun x => s i (x, ζ)) (Subtype.ext hv.symm)
      · show S (i, (exchange (exchange.symm _)).1) = _
        rw [Homeomorph.apply_symm_apply]
  have key (i : ι) (q : CorelessTorus) (hq : ‖(q.1.2 : ℂ)‖ = 1) (p) (hp : p.1 = b i q.1) :
      s i (exchange q).1 = c p := by
    obtain ⟨⟨u, w⟩, hw⟩ := q
    have hq' : (‖(w : ℂ)‖ : ℂ) = 1 := by exact_mod_cast hq
    have h₁ : circleToDisc u = (exchange ⟨(u, w), hw⟩).1.1 :=
      Subtype.ext ((one_mul (u : ℂ)).symm.trans (congrArg (· * (u : ℂ)) hq'.symm))
    have h₂ : w = circleToDisc (Circle.exp (w : ℂ).arg)⁻¹⁻¹ := by
      rw [inv_inv]
      exact Subtype.ext ((norm_mul_exp_arg (w : ℂ)).symm.trans
        ((congrArg (· * _) hq').trans (one_mul _)))
    rw [← hs i u (Circle.exp (w : ℂ).arg)⁻¹ p (hp.trans (congrArg (fun x => b i (u, x)) h₂)), h₁]
    rfl
  have hcovM : solidToriExterior κ ∪ range T = univ := by
    refine eq_univ_of_forall fun p => or_iff_not_imp_left.2 fun hp => ?_
    obtain ⟨i, ⟨t, v⟩, hv, rfl⟩ := mem_iUnion.1 (not_not.1 hp)
    exact ⟨(i, Circle.exp t, ⟨v, ball_subset_closedBall hv.2⟩), hb i t _⟩
  have hcovM' : range c ∪ range S = univ := by
    refine eq_univ_of_forall fun y => (h.cover.ge (mem_univ y)).imp_right fun hy => ?_
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
    exact ⟨(i, z), rfl⟩
  open Published3.SurgeryCaps in
  obtain ⟨e, he, he'⟩ := exists_homeomorph_of_pieces
    (isClosedEmbedding_codRestrict IsEmbedding.subtypeVal hext.isClosed_compl ha)
    (isClosedEmbedding_codRestrict ea' hT.isClosed_range ha')
    (by rw [range_codRestrict_eq ha, range_codRestrict_eq ha', ← preimage_union, hcovM,
      preimage_univ])
    (isClosedEmbedding_codRestrict h.isClosedEmbedding.isEmbedding
      h.isClosedEmbedding.isClosed_range hb₁)
    (isClosedEmbedding_codRestrict eb' hS.isClosed_range hb')
    (by rw [range_codRestrict_eq hb₁, range_codRestrict_eq hb', ← preimage_union, hcovM',
      preimage_univ]) fun p ⟨i, q⟩ => by
    refine (Subtype.ext_iff.trans ?_).trans Subtype.ext_iff.symm
    constructor
    · intro (hp : p.1 = b i q.1)
      refine (key i q ?_ p hp).symm
      exact by_contra fun hq => p.2 (hp ▸ (mem_image_ball hb hbi i _).2 hq)
    · intro (hp : c p = s i (exchange q).1)
      obtain ⟨z, hz, e⟩ := (h.meet i).subset ⟨mem_range_self p, hp ▸ mem_range_self _⟩
      rw [hp, (h.isEmbedding i).injective.eq_iff] at e
      subst e
      have hq : ‖(q.1.2 : ℂ)‖ = 1 := by
        simpa [exchange, Circle.norm_coe] using hz
      show p.1 = b i q.1
      rw [h.isClosedEmbedding.injective (hp.trans (key i q hq
        ⟨b i q.1, fun hm => (mem_image_ball hb hbi i _).1 hm hq⟩ rfl))]
  -- the maps which present the result
  have hne : ∀ p : M, p ∈ GraphClasper.tubeCores κ → Nonempty M' := fun p hp => by
    obtain ⟨i, u, -⟩ := (hcore p).1 hp
    exact ⟨s i (o, u)⟩
  classical
  let φ : M → M' := fun p => if hp : p ∈ A then (e ⟨p, hp⟩).1 else
    (hne p (not_not.1 hp)).some
  have hφ : ∀ p : A, φ p = e p := fun p => dif_pos p.2
  have hmax (v : ℂ) : 0 < max 1 ‖v‖ := lt_max_of_lt_left one_pos
  let r : ℂ → closedBall (0 : ℂ) 1 := fun v => ⟨v / (max 1 ‖v‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hmax v).le,
      div_le_one (hmax v)]
    exact le_max_right _ _⟩
  have hr : ∀ v : closedBall (0 : ℂ) 1, r v = v := fun v => Subtype.ext (by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 v.2)])
  have hrc : Continuous r := Continuous.subtype_mk (continuous_id.div (by fun_prop)
    fun v => Complex.ofReal_ne_zero.2 (hmax v).ne') _
  let ν : ι → ℝ × ℂ → M' := fun i q => s i (r q.2, Circle.exp q.1)
  have hν (i : ι) (t : ℝ) (v : closedBall (0 : ℂ) 1) : ν i (t, v) = s i (v, Circle.exp t) :=
    congrArg (fun x => s i (x, Circle.exp t)) (hr v)
  have hB : IsOpen B := by
    have : B = (range fun z : ι × Circle => S (z.1, o, z.2))ᶜ := by
      ext y
      simp [B, S]
    rw [this]
    exact (isCompact_range (hS.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  refine ⟨φ, ν, ⟨?_, isOpenSolidTori_of_injective ?_ ?_ ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show A.domRestrict φ = Subtype.val ∘ e from funext hφ]
    exact hB.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  · intro p
    rcases hM'.2.2 p with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
    · exact ⟨Φ.trans (EuclideanHalfSpace.expChart 3), by simpa⟩
    · exact ⟨Φ, hΦ⟩
  · exact fun i => ((h.isEmbedding i).continuous.comp (by fun_prop)).continuousOn
  · rintro i j ⟨t, v⟩ hv ⟨t', v'⟩ hv'
    rw [hν i t ⟨v, ball_subset_closedBall hv.2⟩, hν j t' ⟨v', ball_subset_closedBall hv'.2⟩,
      ← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj]
    constructor
    · intro e'
      have := hS.injective (a₁ := (i, _, _)) (a₂ := (j, _, _)) e'
      simpa using this
    · rintro ⟨rfl, rfl, e'⟩
      rw [e']
  · rintro i t ⟨p, hp, e'⟩
    refine (e ⟨p, hp⟩).2 i (Circle.exp t) ?_
    rw [← hφ ⟨p, hp⟩, ← hν]
    exact e'.symm
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ B
    · refine .inl ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [hφ, e.apply_symm_apply]
    · simp only [B, mem_ofPred_eq, not_forall, not_not] at hy
      obtain ⟨i, ζ, rfl⟩ := hy
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      exact .inr (mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, by simp⟩, hν i t o⟩)
  · intro i t θ ρ hρ
    have hn : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le]
    have hn' : ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le]
    let w : closedBall (0 : ℂ) 1 := ⟨(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
      mem_closedBall_zero_iff.2 (hn.trans_le hρ.2.le)⟩
    let v : closedBall (0 : ℂ) 1 := ⟨(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I),
      mem_closedBall_zero_iff.2 (hn'.trans_le hρ.2.le)⟩
    have hw : (w : ℂ) ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne hρ.1.ne')
    have h₁ := congrArg Subtype.val (he' (i, ⟨(Circle.exp t, w), hw⟩))
    have h₂ : (exchange ⟨(Circle.exp t, w), hw⟩).1 = (v, Circle.exp (-θ)) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · show (‖(w : ℂ)‖ : ℂ) * (Circle.exp t : ℂ) = _
        rw [hn, Circle.coe_exp]
      · show (Circle.exp (w : ℂ).arg)⁻¹ = _
        rw [Circle.exp_neg, inv_inj, ← arg_exp_norm_mul hw (Circle.exp θ), hn, Circle.coe_exp]
    rw [show κ i (t, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = a' (i, ⟨(Circle.exp t, w), hw⟩)
      from (hb i t w).symm]
    refine ((hφ ⟨a' (i, ⟨(Circle.exp t, w), hw⟩), _⟩).trans h₁).trans ?_
    refine Eq.trans ?_ (hν i (-θ) v).symm
    exact congrArg (s i) h₂
  · intro p
    exact (hφ ⟨p.1, _⟩).trans (congrArg Subtype.val (he p))

/-- The boundary of the solid torus is a torus. -/
theorem setOf_norm_eq_one : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ = 1} =
    range fun p : Circle × Circle => (circleToDisc p.1, p.2) := by
  ext ⟨v, ζ⟩
  constructor
  · intro hv
    refine ⟨(⟨v, mem_sphere_zero_iff_norm.2 hv⟩, ζ), rfl⟩
  · rintro ⟨p, e⟩
    rw [← e]
    exact Circle.norm_coe p.1

/-- The attaching maps may be taken to be the standard ones: a homeomorphism of the boundary of a
solid torus which preserves the meridian extends to the solid torus. -/
theorem IsReattachment.exists_standard [T2Space M']
    {b : ι → C(Circle × closedBall (0 : ℂ) 1, M)}
    (hb : ∀ i t v, b i (Circle.exp t, v) = κ i (t, v))
    (hbi : ∀ i j p q, b i p = b j q → i = j ∧ p = q)
    (h : IsReattachment κ c s) :
    ∃ s', IsReattachment κ c s' ∧
      ∀ i u ζ p, p.1 = b i (u, circleToDisc ζ⁻¹) → s' i (circleToDisc u, ζ) = c p := by
  have hrim (i : ι) (p : Circle × Circle) : b i (p.1, circleToDisc p.2⁻¹) ∈
      solidToriExterior κ := fun hm =>
    (mem_image_ball hb hbi i _).1 hm (Circle.norm_coe _)
  have hd : Injective circleToDisc := fun u v e =>
    Circle.coe_injective (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) e)
  have hdc : Continuous circleToDisc := Circle.isEmbedding_coe.continuous.subtype_mk _
  let g : ι → Circle × Circle → M' := fun i p => c ⟨_, hrim i p⟩
  let β : ι → Circle × Circle → M' := fun i p => s i (circleToDisc p.1, p.2)
  have hg (i : ι) : IsEmbedding (g i) := by
    refine (Continuous.isClosedEmbedding (h.isClosedEmbedding.continuous.comp
      (Continuous.subtype_mk ((b i).continuous.comp (by fun_prop)) _)) fun p q e => ?_).isEmbedding
    obtain ⟨-, e'⟩ := hbi _ _ _ _ (congrArg Subtype.val (h.isClosedEmbedding.injective e))
    exact Prod.ext (Prod.ext_iff.1 e').1 (inv_injective (hd (Prod.ext_iff.1 e').2))
  have hβ (i : ι) : IsEmbedding (β i) := by
    refine (Continuous.isClosedEmbedding ((h.isEmbedding i).continuous.comp (by fun_prop))
      fun p q e => ?_).isEmbedding
    have e' := (h.isEmbedding i).injective e
    exact Prod.ext (hd (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2
  have hr (i : ι) : range (β i) = range (g i) := by
    have h₁ := h.boundary i
    rw [setOf_norm_eq_one, ← range_comp] at h₁
    refine h₁.trans (Eq.trans (congrArg (c '' ·) ?_) (range_comp c _).symm)
    ext p
    constructor
    · rintro ⟨t, w, hw, e⟩
      have hw' : (Circle.exp w.arg : ℂ) = w := by
        simpa [hw] using norm_mul_exp_arg w
      refine ⟨(Circle.exp t, (Circle.exp w.arg)⁻¹), Subtype.ext ?_⟩
      refine (congrArg (fun x => b i (Circle.exp t, circleToDisc x)) (inv_inv _)).trans ?_
      exact (hb i t _).trans ((congrArg (fun x => κ i (t, x)) hw').trans e)
    · rintro ⟨⟨u, ζ⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨t, (ζ⁻¹ : Circle), Circle.norm_coe _, (hb i t (circleToDisc ζ⁻¹)).symm⟩
  let F (i : ι) : Circle × Circle ≃ₜ Circle × Circle :=
    (hβ i).toHomeomorph.trans ((Homeomorph.setCongr (hr i)).trans (hg i).toHomeomorph.symm)
  have hF (i : ι) (p : Circle × Circle) : g i (F i p) = β i p :=
    congrArg Subtype.val ((hg i).toHomeomorph.apply_symm_apply _)
  have hm (i : ι) (p : Circle × Circle) : p.2 = 1 ↔ (F i p).2 = 1 := by
    have h₁ : β i p ∈ s i '' {z | ‖(z.1 : ℂ)‖ = 1 ∧ z.2 = 1} ↔ p.2 = 1 := by
      rw [(h.isEmbedding i).injective.mem_set_image]
      exact and_iff_right (Circle.norm_coe p.1)
    have h₂ : g i (F i p) ∈ c '' {p | ∃ t, κ i (t, 1) = p} ↔ (F i p).2 = 1 := by
      rw [h.isClosedEmbedding.injective.mem_set_image]
      obtain ⟨⟨u, ζ⟩, hq⟩ : ∃ q, q = F i p := ⟨_, rfl⟩
      rw [← hq]
      constructor
      · rintro ⟨t, e⟩
        have e' := (hbi _ _ _ _ ((hb i t (circleToDisc 1)).trans e)).2
        exact inv_eq_one.1 (hd (Prod.ext_iff.1 e').2).symm
      · rintro (rfl : ζ = 1)
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        refine ⟨t, (hb i t (circleToDisc 1)).symm.trans ?_⟩
        exact congrArg (fun x => b i (Circle.exp t, circleToDisc x)) inv_one.symm
    rw [← h₁, ← h₂, hF, h.meridian]
  choose Φ hΦ using fun i => FurtherTheorems.GraphHQFT.exists_homeomorph_of_image_meridian (F i)
    (fun u => (hm i _).1 rfl) fun u => (hm i _).2 (by rw [Homeomorph.apply_symm_apply])
  have hs (i : ι) (p : Circle × Circle) : s i ((Φ i).symm (circleToDisc p.1, p.2)) = g i p := by
    obtain ⟨q, rfl⟩ := (F i).surjective p
    rw [← hΦ, Homeomorph.symm_apply_apply, hF]
  have hrg (i : ι) : range (s i ∘ (Φ i).symm) = range (s i) := (Φ i).symm.surjective.range_comp _
  have hbd (i : ι) : s i ∘ (Φ i).symm '' {z | ‖(z.1 : ℂ)‖ = 1} = s i '' {z | ‖(z.1 : ℂ)‖ = 1} := by
    rw [setOf_norm_eq_one, ← range_comp, ← range_comp]
    exact (congrArg range (funext (hs i))).trans (hr i).symm
  refine ⟨fun i => s i ∘ (Φ i).symm, ⟨h.isClosedEmbedding,
    fun i => (h.isEmbedding i).comp (Φ i).symm.isEmbedding, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hrg] using h.disjoint
  · simpa only [hrg] using h.cover
  · simpa only [hrg, hbd] using h.meet
  · simpa only [hbd] using h.boundary
  · refine fun i => Eq.trans ?_ (h.meridian i)
    have hc (v : closedBall (0 : ℂ) 1) (hv : ‖(v : ℂ)‖ = 1) : ∃ u, circleToDisc u = v :=
      ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩
    ext y
    constructor
    · rintro ⟨⟨v, ζ⟩, ⟨hv, rfl : ζ = 1⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hc v hv
      obtain ⟨q, hq⟩ := (F i).surjective (u, 1)
      refine ⟨(circleToDisc q.1, q.2), ⟨Circle.norm_coe q.1, (hm i q).2 (by rw [hq])⟩, ?_⟩
      exact (hF i q).symm.trans ((congrArg (g i) hq).trans (hs i (u, 1)).symm)
    · rintro ⟨⟨v, ζ⟩, ⟨hv, rfl : ζ = 1⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hc v hv
      exact ⟨(circleToDisc (F i (u, 1)).1, (F i (u, 1)).2), ⟨Circle.norm_coe _, (hm i _).1 rfl⟩,
        (hs i _).trans (hF i (u, 1))⟩
  · intro i u ζ p hp
    exact (hs i (u, ζ)).trans (congrArg c (Subtype.ext hp.symm))

/-- A space with reglued solid tori is made of the exterior and of closed solid tori. -/
theorem IsTopologicalRegluing.exists_isReattachment [T2Space M']
    {b : ι → C(Circle × closedBall (0 : ℂ) 1, M)}
    (hb : ∀ i t v, b i (Circle.exp t, v) = κ i (t, v))
    (hbi : ∀ i j p q, b i p = b j q → i = j ∧ p = q)
    {φ : M → M'} {ν : ι → ℝ × ℂ → M'} (h : IsTopologicalRegluing κ φ ν) :
    ∃ s, IsReattachment κ (fun p => φ p) s := by
  obtain ⟨hφ, ⟨hνc, hνi⟩, hcore, hcov, hglue⟩ := h
  have htorus (i : ι) (q : CorelessTorus) : b i q.1 ∈ (GraphClasper.tubeCores κ)ᶜ := fun hm => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    have e' := (hbi _ _ _ _ ((hb j t ⟨0, by simp⟩).trans e)).2
    exact q.2 (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) e').symm
  have hinj {p q : M} (hp : p ∈ (GraphClasper.tubeCores κ)ᶜ)
      (hq : q ∈ (GraphClasper.tubeCores κ)ᶜ) (e : φ p = φ q) : p = q :=
    congrArg Subtype.val (hφ.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) e)
  classical
  let s : ι → closedBall (0 : ℂ) 1 × Circle → M' := fun i z =>
    if hz : (z.1 : ℂ) = 0 then ν i ((z.2 : ℂ).arg, 0) else φ (b i (exchange.symm ⟨z, hz⟩).1)
  have hs₁ (i : ι) (q : CorelessTorus) : s i (exchange q).1 = φ (b i q.1) :=
    (dif_neg (exchange q).2).trans
      (congrArg (fun x : CorelessTorus => φ (b i x.1)) (exchange.symm_apply_apply q))
  have hs₂ (i : ι) (t : ℝ) (v : closedBall (0 : ℂ) 1) (hv : ‖(v : ℂ)‖ < 1) :
      s i (v, Circle.exp t) = ν i (t, v) := by
    by_cases h0 : (v : ℂ) = 0
    · refine (dif_pos h0).trans ((hνi i i _ ⟨trivial, by simp⟩ _ ⟨trivial, by simpa⟩).2
        ⟨rfl, h0.symm, ?_⟩)
      exact (exp_arg_eq _).trans (Circle.coe_exp t)
    · have h := hglue i (v : ℂ).arg (-t) ‖(v : ℂ)‖ ⟨norm_pos_iff.2 h0, hv⟩
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h
      refine (dif_neg h0).trans (Eq.trans (congrArg φ ?_) h)
      refine (hb i (v : ℂ).arg _).trans (congrArg (fun x => κ i ((v : ℂ).arg, x)) ?_)
      show (‖(v : ℂ)‖ : ℂ) * (((Circle.exp t)⁻¹ : Circle) : ℂ) = _
      rw [← Circle.exp_neg, Circle.coe_exp]
  have hout (i : ι) (t : ℝ) (q : M) (hq : q ∈ (GraphClasper.tubeCores κ)ᶜ) : ν i (t, 0) ≠ φ q :=
    fun e => hcore i t ⟨q, hq, e.symm⟩
  have hs₃ (i : ι) (z : closedBall (0 : ℂ) 1 × Circle) :
      (∃ t, z = (⟨0, by simp⟩, Circle.exp t) ∧ s i z = ν i (t, 0)) ∨
        ∃ q, z = (exchange q).1 ∧ s i z = φ (b i q.1) := by
    by_cases hz : (z.1 : ℂ) = 0
    · obtain ⟨⟨v, hv⟩, ζ⟩ := z
      obtain rfl : v = 0 := hz
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      exact .inl ⟨t, rfl, hs₂ i t ⟨0, hv⟩ (by simp)⟩
    · refine .inr ⟨exchange.symm ⟨z, hz⟩, ?_, dif_neg hz⟩
      rw [Homeomorph.apply_symm_apply]
  have hsi (i j : ι) (z z') (e : s i z = s j z') : i = j ∧ z = z' := by
    rcases hs₃ i z with ⟨t, rfl, h⟩ | ⟨q, rfl, h⟩ <;>
      rcases hs₃ j z' with ⟨t', rfl, h'⟩ | ⟨q', rfl, h'⟩
    · obtain ⟨hij, -, h3⟩ := (hνi i j _ ⟨trivial, by simp⟩ _ ⟨trivial, by simp⟩).1
        (h.symm.trans (e.trans h'))
      rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj] at h3
      exact ⟨hij, Prod.ext rfl h3⟩
    · exact (hout i t _ (htorus j q') (h.symm.trans (e.trans h'))).elim
    · exact (hout j t' _ (htorus i q) (h'.symm.trans (e.symm.trans h))).elim
    · obtain ⟨hij, hq⟩ := hbi _ _ _ _ (hinj (htorus i q) (htorus j q') (h.symm.trans (e.trans h')))
      exact ⟨hij, by rw [Subtype.ext hq]⟩
  have hsc (i : ι) : Continuous (s i) := by
    have h₁ : ContinuousOn (s i) {z | (z.1 : ℂ) ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun q : CorelessTorus => φ (b i q.1) :=
        hφ.continuous.comp (((b i).continuous.comp continuous_subtype_val).subtype_mk (htorus i))
      refine (hc.comp exchange.symm.continuous).congr fun z => ?_
      obtain ⟨q, rfl⟩ := exchange.surjective z
      exact (congrArg (fun x : CorelessTorus => φ (b i x.1)) (exchange.symm_apply_apply q)).trans
        (hs₁ i q).symm
    have h₂ : ContinuousOn (s i) {z | ‖(z.1 : ℂ)‖ < 1} := by
      have hQ : IsOpenQuotientMap (Prod.map Circle.exp (id : ball (0 : ℂ) 1 → ball (0 : ℂ) 1)) :=
        IsOpenQuotientMap.prodMap
          ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
          IsOpenQuotientMap.id
      have hc : Continuous fun q : Circle × ball (0 : ℂ) 1 =>
          s i (⟨q.2, ball_subset_closedBall q.2.2⟩, q.1) :=
        hQ.isQuotientMap.continuous_iff.2 <| ((hνc i).1.comp_continuous
          (f := fun q : ℝ × ball (0 : ℂ) 1 => (q.1, (q.2 : ℂ))) (by fun_prop)
          fun q => ⟨trivial, q.2.2⟩).congr fun q =>
            (hs₂ i q.1 ⟨q.2, _⟩ (mem_ball_zero_iff.1 q.2.2)).symm
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.comp (f := fun z : ↥{z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} =>
        (z.1.2, (⟨z.1.1, mem_ball_zero_iff.2 z.2⟩ : ball (0 : ℂ) 1))) (by fun_prop)
    rw [← continuousOn_univ]
    refine (h₁.union_of_isOpen h₂ (isOpen_ne_fun (by fun_prop) (by fun_prop))
      (isOpen_lt (by fun_prop) (by fun_prop))).mono fun z _ => ?_
    exact or_iff_not_imp_left.2 fun hz => by simp [not_not.1 hz]
  have hE : solidToriExterior κ ⊆ (GraphClasper.tubeCores κ)ᶜ :=
    compl_subset_compl.2 <| iUnion_mono fun i => by
      rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), ⟨trivial, by simp⟩, rfl⟩
  have hn (q : CorelessTorus) : ‖((exchange q).1.1 : ℂ)‖ = ‖(q.1.2 : ℂ)‖ := by
    simp [exchange, Circle.norm_coe]
  have hne (i : ι) (z : closedBall (0 : ℂ) 1 × Circle) (p : M)
      (hp : p ∈ solidToriExterior κ) (e : φ p = s i z) :
      ∃ q, z = (exchange q).1 ∧ p = b i q.1 ∧ ‖(q.1.2 : ℂ)‖ = 1 := by
    rcases hs₃ i z with ⟨t, -, h⟩ | ⟨q, h, h'⟩
    · exact (hout i t p (hE hp) (h.symm.trans e.symm)).elim
    · obtain rfl := hinj (hE hp) (htorus i q) (e.trans h')
      exact ⟨q, h, rfl, by_contra fun hq => hp ((mem_image_ball hb hbi i _).2 hq)⟩
  have hmem (y : M') : y ∈ range (fun p : solidToriExterior κ => φ p) ∨
      ∃ i z, ‖(z.1 : ℂ)‖ < 1 ∧ s i z = y := by
    rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy
    · by_cases hpE : p ∈ solidToriExterior κ
      · exact .inl ⟨⟨p, hpE⟩, rfl⟩
      · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hpE)
        have hw1 := mem_ball_zero_iff.1 hw.2
        have hw0 : w ≠ 0 := fun h0 => hp (mem_iUnion.2 ⟨i, t, by rw [h0]⟩)
        let q : CorelessTorus := ⟨(Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw1.le⟩), hw0⟩
        exact .inr ⟨i, (exchange q).1, (hn q).trans_lt hw1,
          (hs₁ i q).trans (congrArg φ (hb i t _))⟩
    · obtain ⟨i, ⟨t, v⟩, hv, rfl⟩ := mem_iUnion.1 hy
      have hv := mem_ball_zero_iff.1 hv.2
      exact .inr ⟨i, (⟨v, mem_closedBall_zero_iff.2 hv.le⟩, Circle.exp t), hv, hs₂ i t _ hv⟩
  have hbd (i : ι) (z : closedBall (0 : ℂ) 1 × Circle) (hz : ‖(z.1 : ℂ)‖ = 1) :
      ∃ q, z = (exchange q).1 ∧ s i z = φ (b i q.1) ∧ ‖(q.1.2 : ℂ)‖ = 1 := by
    rcases hs₃ i z with ⟨t, rfl, -⟩ | ⟨q, rfl, h⟩
    · simp at hz
    · exact ⟨q, rfl, h, (hn q).symm.trans hz⟩
  refine ⟨s, ⟨?_, fun i => ((hsc i).isClosedEmbedding fun z z' e => (hsi _ _ _ _ e).2).isEmbedding,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨hφ.isEmbedding.comp (IsEmbedding.inclusion hE), ⟨?_⟩⟩
    convert isOpen_iUnion fun i => (hνc i).2.isOpen_range using 1
    ext y
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨i, ⟨v, ζ⟩, hv, rfl⟩ := (hmem y).resolve_left hy
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨i, ⟨(t, v), ⟨trivial, mem_ball_zero_iff.2 hv⟩⟩, (hs₂ i t v hv).symm⟩
    · rintro ⟨i, ⟨⟨t, v⟩, hv⟩, rfl⟩ ⟨p, e⟩
      have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.2
      let w : closedBall (0 : ℂ) 1 := ⟨v, mem_closedBall_zero_iff.2 hv1.le⟩
      obtain ⟨q, hq, -, h⟩ := hne i (w, Circle.exp t) p p.2 (e.trans (hs₂ i t w hv1).symm)
      rw [← hn q, ← hq] at h
      exact hv1.ne h
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', e⟩
    exact hij (hsi _ _ _ _ e).1.symm
  · refine eq_univ_of_forall fun y => (hmem y).imp_right ?_
    rintro ⟨i, z, -, rfl⟩
    exact mem_iUnion.2 ⟨i, z, rfl⟩
  · refine fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, rfl⟩, z, e⟩
      obtain ⟨q, rfl, -, hq⟩ := hne i z p p.2 e.symm
      exact ⟨_, (hn q).trans hq, e⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, -, h, hq⟩ := hbd i z hz
      exact ⟨⟨⟨b i q.1, fun hm => (mem_image_ball hb hbi i _).1 hm hq⟩, h.symm⟩, mem_range_self _⟩
  · refine fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, -, h, hq⟩ := hbd i z hz
      obtain ⟨t, ht⟩ := Circle.exp_surjective q.1.1
      exact ⟨⟨b i q.1, fun hm => (mem_image_ball hb hbi i _).1 hm hq⟩, ⟨t, q.1.2, hq,
        (hb i t _).symm.trans (congrArg (fun u => b i (u, q.1.2)) ht)⟩, h.symm⟩
    · rintro _ ⟨⟨_, hp⟩, ⟨t, w, hw, rfl⟩, rfl⟩
      let q : CorelessTorus := ⟨(Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩),
        norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)⟩
      exact ⟨(exchange q).1, (hn q).trans hw, (hs₁ i q).trans (congrArg φ (hb i t _))⟩
  · refine fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      obtain ⟨q, rfl, h, hq⟩ := hbd i z hz
      obtain ⟨t, ht⟩ := Circle.exp_surjective q.1.1
      have hw : (q.1.2 : ℂ) = 1 := by
        rw [← norm_mul_exp_arg (q.1.2 : ℂ), hq, inv_eq_one.1 hz']
        simp
      exact ⟨⟨b i q.1, fun hm => (mem_image_ball hb hbi i _).1 hm hq⟩,
        ⟨t, (congrArg (fun x => κ i (t, x)) hw).symm.trans
          ((hb i t _).symm.trans (congrArg (fun u => b i (u, q.1.2)) ht))⟩, h.symm⟩
    · rintro _ ⟨⟨_, hp⟩, ⟨t, rfl⟩, rfl⟩
      let q : CorelessTorus := ⟨(Circle.exp t, ⟨1, by simp⟩), one_ne_zero⟩
      refine ⟨(exchange q).1, ⟨(hn q).trans norm_one, inv_eq_one.2 ?_⟩,
        (hs₁ i q).trans (congrArg φ (hb i t _))⟩
      exact (congrArg Circle.exp Complex.arg_one).trans Circle.exp_zero

/-- **Surgery rel boundary is removing the solid tori and attaching them again so that the meridians
are identified with the parallels.** -/
theorem isSurgeryRelBoundary_iff_exists_isReattachment [Finite ι] [T2Space M]
    (hM' : TopManifold.IsTopologicalManifold 3 M') (ho : IsOpenSolidTori κ)
    (hκ : ∀ i, ContinuousOn (κ i) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hinj : ∀ i j, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ i q = κ j q' ↔ i = j ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    {m : X → M} {m' : X → M'}
    (hm : ∀ x, m x ∈ solidToriExterior κ) :
    IsSurgeryRelBoundary κ m m' ↔
      ∃ c s, IsReattachment κ c s ∧ ∀ x, c ⟨m x, hm x⟩ = m' x := by
  have : T2Space M' := hM'.2.1
  choose b hb using fun i => exists_closedTubeMap (hκ i) fun t t' v hv e =>
    (hinj i i _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2
      ⟨rfl, rfl, e⟩
  have hbi (i j : ι) (p q : Circle × closedBall (0 : ℂ) 1) (e : b i p = b j q) : i = j ∧ p = q := by
    obtain ⟨u, v⟩ := p
    obtain ⟨u', v'⟩ := q
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t', rfl⟩ := Circle.exp_surjective u'
    obtain ⟨hij, hv, ht⟩ := (hinj i j _ ⟨trivial, v.2⟩ _ ⟨trivial, v'.2⟩).1
      ((hb i t v).symm.trans (e.trans (hb j t' v')))
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj] at ht
    exact ⟨hij, Prod.ext ht (Subtype.ext hv)⟩
  constructor
  · rintro ⟨-, -, φ, ν, h, hφ⟩
    obtain ⟨s, hs⟩ := h.exists_isReattachment hb hbi
    exact ⟨_, s, hs, hφ⟩
  · rintro ⟨c, s, h, hc⟩
    obtain ⟨s', h', hs'⟩ := h.exists_standard hb hbi
    obtain ⟨φ, ν, hφ, hφc⟩ := h'.exists_isTopologicalRegluing hM' hb hbi
      (isOpen_iUnion fun i => range_domRestrict (κ i) _ ▸ (ho.1 i).2.isOpen_range) hs'
    refine ⟨ho, fun x hx => hm x ?_, φ, ν, hφ, fun x => (hφc ⟨m x, hm x⟩).trans (hc x)⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, by simp⟩, ht⟩

namespace Cobordism

variable {g f : ℕ} {M N : Cobordism g f} {P : M.InteriorPiece} {κ : ι → ℝ × ℂ → P.space.carrier}

/-- The parametrised boundary of a cobordism misses the solid tori in its interior. -/
theorem param_mem_compl_iUnion (M : Cobordism g f) (P : M.InteriorPiece)
    (κ : ι → ℝ × ℂ → P.space.carrier) (x) :
    M.param x ∈ solidToriExterior fun i => P.map ∘ κ i := fun hm => by
  obtain ⟨i, q, -, e⟩ := mem_iUnion.1 hm
  obtain ⟨-, h, -⟩ := P.isOrientedPiece.2 (κ i q)
  have hb : M.param x ∈ TopManifold.manifoldBoundary 3 M.carrier := M.range_param ▸ mem_range_self x
  rw [← e] at hb
  exact h hb

/-- **Surgery on a cobordism is removing the solid tori and attaching them again so that the
meridians are identified with the parallels which give the framing.** -/
theorem isSurgeryAlong_iff_exists_isReattachment (hκ : IsFramedTubes P.space.orientation κ) :
    M.IsSurgeryAlong P κ N ↔ ∃ c s, IsReattachment (fun i => P.map ∘ κ i) c s ∧
      ∀ x, c ⟨M.param x, M.param_mem_compl_iUnion P κ x⟩ = N.param x := by
  have : Finite ι := hκ.1
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  have hP := P.isOrientedPiece.1
  exact isSurgeryRelBoundary_iff_exists_isReattachment N.isTopologicalManifold
    (isOpenSolidTori_comp_of_isFramedTubes hκ hP)
    (fun i => hP.continuous.comp_continuousOn (hκ.2.1 i).continuousOn)
    (fun i j q hq q' hq' => hP.injective.eq_iff.trans (hκ.2.2.2 i j q hq q' hq')) _

end Cobordism

end FiniteTypeFoundations
