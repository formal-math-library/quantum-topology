/-
Tests of closed two-forms and Hermitian line bundles on the space of connections.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.ChernSimons.CircleAction.TorusTransport
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.ChernSimons.Prequantum.UnitSections
import Canon.Lemmas.ChernSimons.TorusHolonomy
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.ChernSimons.UnitsTorusGauge
import Canon.Lemmas.ChernSimons.Variations
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

/-!
# Tests of forms and line bundles on the space of connections

* The two-form `-2 ∫ ⟨a ∧ b⟩` on the connections of any surface bundle is closed.
* On the torus with the circle the form `c(x₀) dx₀ ∧ dx₁` of two coordinates of connections is
  closed exactly when `c` is smooth, for instance not for the indicator of rational `x₀`, and a
  symmetric form is not. With three coordinates `u₀ du₁ ∧ du₂` is not closed.
* Trivial lines with the standard circle and smooth functions are a smooth Hermitian line bundle;
  rank two, all vectors as unit vectors, all sections as smooth ones, smooth sections that do not
  pull back, and circles of jumping radius give none.
* The lines of invariant sections of a unitary cocycle of transition phases are a smooth Hermitian
  line bundle when the phases are smooth along families, as the Chern–Simons lines are built; so
  are those of the phases `exp (2πi (m - n) x₀)` of trivialisations of winding `n`, `m` on the
  torus, which vary with the connection. With a phase that jumps they are none.
* The Chern–Simons lines of any universal data of a compact group, with their unit vectors and
  smooth sections, are a smooth Hermitian line bundle over the connections of any surface bundle;
  for the circle at the level of the square of the first Chern class their transport around a loop
  moves every unit vector.
* The unit vectors of each line form a circle, smooth sections are closed under sums and smooth
  multiples, and two unit frames differ by a smooth function of norm one.
-/

namespace ChernSimons.ConnectionSpaceSanity

noncomputable section

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

/-- Zero is a closed two-form. -/
theorem isClosedTwoForm_zero : P.IsClosedTwoForm fun _ => 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => contDiff_const, fun _ _ _ _ => by simp⟩⟩

/-- A closed two-form changes sign when its arguments are exchanged. -/
theorem closedTwoForm_swap {Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (h : P.IsClosedTwoForm Ω) (A : P.Connection) (a b : P.Variation) : Ω A a b = -Ω A b a := by
  have e := h.1 A (a + b)
  simp only [map_add, LinearMap.add_apply, h.1] at e
  linarith

omit [IsTopologicalGroup G] in
/-- **The two-form of the source**, `-2 ∫ ⟨a ∧ b⟩`, is closed. -/
theorem isClosedTwoForm_of_isAtiyahBottForm {pol : LieGroup.InvariantQuadraticForm I G}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol w) :
    P.IsClosedTwoForm fun _ => w := by
  have h : IsAtiyahBottForm P pol (-(-w)) := by
    rwa [show -(-w) = w from LinearMap.ext₂ fun a b => neg_neg (w a b)]
  refine ⟨fun _ a => neg_eq_zero.1 (h.apply_self a), fun V _ _ _ γ d hγ hd =>
    ⟨fun x y => ?_, fun v x y z => ?_⟩⟩
  · obtain ⟨d', hd', hs⟩ := SurfaceBundle.exists_hasVariation hγ
    obtain rfl : d = fun v u => d' v u := funext₂ fun v u => (hd v u).unique (hd' v u)
    simpa using (h.contDiff (hs x) (hs y)).neg
  · have := h.cyclic_fderiv_eq_zero hγ hd v x y z
    simp only [LinearMap.neg_apply, fderiv_fun_neg, neg_apply] at this
    linear_combination -this

/-- Trivial lines, the standard circle and smooth functions. -/
theorem isSmoothHermitianLineBundle_trivial :
    P.IsSmoothHermitianLineBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
      (fun V _ _ _ _ σ => ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => σ (c t)) := by
  refine ⟨fun _ => ⟨Module.finrank_self ℂ, 1, one_ne_zero, Set.ext fun z => ?_⟩,
    fun V _ _ _ γ _ => ⟨⟨fun _ => (1 : ℂ), fun _ => by simp, fun f => by simp⟩,
      fun W _ _ _ r hr σ hσ c hc => hσ _ (hr.comp hc)⟩⟩
  exact ⟨fun hz => ⟨⟨z, hz⟩, mul_one z⟩, fun ⟨c, hc⟩ => by simp [← hc, Circle.norm_coe]⟩

section Sections

variable {L : P.Connection → Type} [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : V → P.Connection}

/-- Along a smooth family every choice of vectors is a multiple of a unit frame, and it is smooth
exactly when the coefficient is. -/
theorem exists_coefficient (hb : P.IsSmoothHermitianLineBundle L unit smooth)
    (hγ : P.IsSmoothFamily γ) :
    ∃ e : ∀ v, L (γ v), (∀ v, e v ∈ unit (γ v)) ∧ ∀ σ : ∀ v, L (γ v),
      ∃ f : V → ℂ, (∀ v, σ v = f v • e v) ∧
        (smooth V γ σ ↔ ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) := by
  obtain ⟨e, he, hf⟩ := (hb.2 V γ hγ).1
  refine ⟨e, he, fun σ => ?_⟩
  have h : ∀ v, ∃ z : ℂ, σ v = z • e v := fun v => by
    obtain ⟨h1, u, hu, hU⟩ := hb.1 (γ v)
    obtain ⟨c, hc⟩ := hU ▸ he v
    have hne : e v ≠ 0 := hc ▸ smul_ne_zero (by simp) hu
    exact ((finrank_eq_one_iff_of_nonzero' (e v) hne).1 h1 (σ v)).imp fun z hz => hz.symm
  choose f hfe using h
  exact ⟨f, hfe, (funext hfe : σ = fun v => f v • e v) ▸ hf f⟩

/-- The vectors of norm one of each line form a circle: there is one, and the multiples of one that
have norm one are those by phases. -/
theorem smul_mem_unit_iff (hb : P.IsSmoothHermitianLineBundle L unit smooth) (A : P.Connection) :
    (unit A).Nonempty ∧ ∀ w ∈ unit A, ∀ z : ℂ, z • w ∈ unit A ↔ ‖z‖ = 1 := by
  obtain ⟨-, u, hu, hU⟩ := hb.1 A
  rw [hU]
  refine ⟨⟨_, 1, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl⟩ z
  refine ⟨fun ⟨d, hd⟩ => ?_, fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩ * c, ?_⟩⟩
  · have e : (d : ℂ) = z * c := smul_left_injective ℂ hu (hd.trans (smul_smul _ _ _))
    simpa [Circle.norm_coe] using (congrArg (‖·‖) e).symm
  · exact mul_smul z (c : ℂ) u

/-- The sum of two smooth sections is smooth. -/
theorem smooth_add (hb : P.IsSmoothHermitianLineBundle L unit smooth) (hγ : P.IsSmoothFamily γ)
    {σ τ : ∀ v, L (γ v)} (hσ : smooth V γ σ) (hτ : smooth V γ τ) :
    smooth V γ fun v => σ v + τ v := by
  obtain ⟨e, he, hf⟩ := (hb.2 V γ hγ).1
  obtain ⟨e', he', hall⟩ := exists_coefficient hb hγ
  obtain ⟨f, hfe, hfs⟩ := hall σ
  obtain ⟨g, hge, hgs⟩ := hall τ
  obtain ⟨k, hke, hks⟩ := hall fun v => σ v + τ v
  refine hks.2 fun c hc => ?_
  have hk : ∀ v, k v = f v + g v := fun v => by
    obtain ⟨h1, u, hu, hU⟩ := hb.1 (γ v)
    obtain ⟨z, hz⟩ := hU ▸ he' v
    have hne : e' v ≠ 0 := hz ▸ smul_ne_zero (by simp) hu
    refine smul_left_injective ℂ hne ?_
    show k v • e' v = (f v + g v) • e' v
    rw [add_smul, ← hfe, ← hge, hke]
  simp only [hk]
  exact (hfs.1 hσ c hc).add (hgs.1 hτ c hc)

/-- A smooth multiple of a smooth section is smooth. -/
theorem smooth_smul (hb : P.IsSmoothHermitianLineBundle L unit smooth) (hγ : P.IsSmoothFamily γ)
    {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ) {f : V → ℂ}
    (hf : ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) :
    smooth V γ fun v => f v • σ v := by
  obtain ⟨e, he, hfr⟩ := (hb.2 V γ hγ).1
  obtain ⟨e', he', hall⟩ := exists_coefficient hb hγ
  obtain ⟨g, hge, hgs⟩ := hall σ
  obtain ⟨k, hke, hks⟩ := hall fun v => f v • σ v
  refine hks.2 fun c hc => ?_
  have hk : ∀ v, k v = f v * g v := fun v => by
    obtain ⟨h1, u, hu, hU⟩ := hb.1 (γ v)
    obtain ⟨z, hz⟩ := hU ▸ he' v
    have hne : e' v ≠ 0 := hz ▸ smul_ne_zero (by simp) hu
    refine smul_left_injective ℂ hne ?_
    show k v • e' v = (f v * g v) • e' v
    rw [mul_smul, ← hge, hke]
  simp only [hk]
  exact (hf c hc).mul (hgs.1 hσ c hc)

/-- Two smooth sections of norm one differ by a smooth function of norm one: the transition
functions are smooth. -/
theorem exists_transition (hb : P.IsSmoothHermitianLineBundle L unit smooth)
    (hγ : P.IsSmoothFamily γ) {σ τ : ∀ v, L (γ v)} (hu : ∀ v, σ v ∈ unit (γ v))
    (hu' : ∀ v, τ v ∈ unit (γ v)) (hσ : smooth V γ σ) (hτ : smooth V γ τ) :
    ∃ h : V → ℂ, (∀ v, ‖h v‖ = 1) ∧ (∀ v, τ v = h v • σ v) ∧
      ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => h (c t) := by
  obtain ⟨e, he, hall⟩ := exists_coefficient hb hγ
  obtain ⟨f, hfe, hfs⟩ := hall σ
  obtain ⟨g, hge, hgs⟩ := hall τ
  have hnorm : ∀ {ρ : ∀ v, L (γ v)} {k : V → ℂ}, (∀ v, ρ v ∈ unit (γ v)) →
      (∀ v, ρ v = k v • e v) → ∀ v, ‖k v‖ = 1 := fun {ρ k} hρ hk v => by
    obtain ⟨h1, u, hu0, hU⟩ := hb.1 (γ v)
    obtain ⟨a, ha⟩ := hU ▸ he v
    obtain ⟨b, hb'⟩ := hU ▸ hρ v
    have e1 : (b : ℂ) = k v * a := smul_left_injective ℂ hu0
      (show (b : ℂ) • u = (k v * (a : ℂ)) • u from (hb'.trans (hk v)).trans
        ((congrArg (k v • ·) ha.symm).trans (mul_smul _ _ _).symm))
    simpa [Circle.norm_coe] using (congrArg (‖·‖) e1).symm
  have hf1 := hnorm hu hfe
  have hne : ∀ v, f v ≠ 0 := fun v h => by simpa [h] using hf1 v
  refine ⟨fun v => g v / f v, fun v => by rw [norm_div, hnorm hu' hge v, hf1 v, div_one],
    fun v => by rw [hge, hfe, ← mul_smul, div_mul_cancel₀ _ (hne v)], fun c hc => ?_⟩
  have hd := (hgs.1 hτ c hc).mul ((hfs.1 hσ c hc).inv fun t => hne (c t))
  simp only [div_eq_mul_inv]
  exact hd

end Sections

section InvariantSections

variable {ι : Type}

/-- The invariant sections of the phases `k A i j` between trivialisations: their values in the
trivialisation `j` are the phase times those in `i`. -/
def invariantSections (k : P.Connection → ι → ι → ℂ) (A : P.Connection) :
    Submodule ℂ (ι → ℂ) where
  carrier := {s | ∀ i j, s j = k A i j * s i}
  zero_mem' := fun i j => by simp
  add_mem' := fun {s t} hs ht i j => by simp [hs i j, ht i j, mul_add]
  smul_mem' := fun z s hs i j => by simp [hs i j, mul_left_comm]

/-- For a unitary cocycle that is smooth along families the invariant sections, with the norm of
any of their values and the sections that are smooth in every trivialisation, form a smooth
Hermitian line bundle. -/
theorem isSmoothHermitianLineBundle_invariantSections [Nonempty ι]
    (k : P.Connection → ι → ι → ℂ) (h1 : ∀ A i, k A i i = 1) (hn : ∀ A i j, ‖k A i j‖ = 1)
    (hk : ∀ A i j l, k A j l * k A i j = k A i l)
    (hs : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ → ∀ i j (c : ℝ → V), ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun t => k (γ (c t)) i j) :
    P.IsSmoothHermitianLineBundle (fun A => invariantSections k A)
      (fun _ => {s | ∀ i, ‖s.1 i‖ = 1})
      (fun V _ _ _ _ σ => ∀ i (c : ℝ → V), ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun t => (σ (c t)).1 i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : ∀ A, invariantSections k A := fun A => ⟨k A i₀, fun i j => (hk A i₀ i j).symm⟩
  have hu : ∀ A (s : invariantSections k A), s = s.1 i₀ • u A := fun A s =>
    Subtype.ext (funext fun j => (s.2 i₀ j).trans (mul_comm _ _))
  have hu0 : ∀ A, u A ≠ 0 := fun A h => by
    simpa [u, h1] using congrFun (congrArg Subtype.val h) i₀
  refine ⟨fun A => ⟨finrank_eq_one (u A) (hu0 A) fun s => ⟨s.1 i₀, (hu A s).symm⟩, u A, hu0 A,
    Set.ext fun s => ⟨fun h => ⟨⟨s.1 i₀, mem_sphere_zero_iff_norm.2 (h i₀)⟩, (hu A s).symm⟩, ?_⟩⟩,
    fun V _ _ _ γ hγ => ⟨⟨fun v => u (γ v), fun v j => hn _ _ _, fun f => ⟨fun h c hc => ?_,
      fun h j c hc => (h c hc).mul (hs V γ hγ i₀ j c hc)⟩⟩,
      fun W _ _ _ r hr σ hσ i c hc => hσ i _ (hr.comp hc)⟩⟩
  · rintro ⟨z, rfl⟩ j
    show ‖(z : ℂ) * k A i₀ j‖ = 1
    rw [norm_mul, hn, Circle.norm_coe, one_mul]
  · simpa [u, h1] using h i₀ c hc

end InvariantSections

variable (A : P.Connection)

/-- The vectors of norm one are not all vectors. -/
theorem not_isSmoothHermitianLineBundle_univ (h : Nonempty P.Connection) :
    ¬ P.IsSmoothHermitianLineBundle (fun _ => ℂ) (fun _ => (univ : Set ℂ))
      (fun V _ _ _ _ σ => ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => σ (c t)) :=
  fun hb => by
    obtain ⟨A⟩ := h
    obtain ⟨-, u, hu, he⟩ := hb.1 A
    obtain ⟨c, hc⟩ := (he.symm ▸ mem_univ (0 : ℂ) :
      (0 : ℂ) ∈ range fun c : Circle => (c : ℂ) • u)
    exact hu ((smul_eq_zero.1 hc).resolve_left (by simp))

include A in
/-- Not all sections are smooth. -/
theorem not_isSmoothHermitianLineBundle_all :
    ¬ P.IsSmoothHermitianLineBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
      (fun _ _ _ _ _ _ => True) := fun hb => by
  obtain ⟨e, -, he⟩ := (hb.2 ℝ (fun _ => A) (A.2.contMDiff.comp contMDiff_snd)).1
  have hc := ((he fun t => if t = 0 then 1 else 0).1 trivial id contDiff_id).continuous
  have h0 := hc.ext_on (dense_compl_singleton (0 : ℝ)) (g := fun _ => (0 : ℂ)) continuous_const
    (fun t ht => by simp [show t ≠ 0 from ht])
  simpa using congrFun h0 0

/-- The weight by which the smooth sections of the next test are twisted. -/
abbrev twist (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : ℂ := by
  classical exact if Module.finrank ℝ V = 2 ∧ v = 0 then -1 else 1

end General

section Circle

open CircleTorus

attribute [local instance] torusAction

/-- Rank two gives no line bundle. -/
theorem not_isSmoothHermitianLineBundle_rank_two :
    ¬ torusBundle.IsSmoothHermitianLineBundle (fun _ => ℂ × ℂ)
      (fun _ => range fun c : Circle => (c : ℂ) • ((1 : ℂ), (0 : ℂ)))
      (fun V _ _ _ _ σ => ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => σ (c t)) :=
  fun hb => by
    have := (hb.1 flatConnection).1
    simp at this

/-- Smooth sections that do not pull back make no line bundle. -/
theorem not_isSmoothHermitianLineBundle_twist :
    ¬ torusBundle.IsSmoothHermitianLineBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
      (fun V _ _ _ _ σ => ∀ c : ℝ → V, ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun t => twist V (c t) * σ (c t)) := fun hb => by
  have hr : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have h := (hb.2 (ℝ × ℝ) (fun _ => flatConnection)
    (flatConnection.2.contMDiff.comp contMDiff_snd)).2 ℝ _ hr
    (fun v => twist (ℝ × ℝ) v)
    (fun c _ => by
      convert (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℂ)) using 2 with t
      by_cases h : c t = 0 <;> simp [twist, h])
    id contDiff_id
  have h0 := h.continuous.ext_on (dense_compl_singleton (0 : ℝ)) (g := fun _ => (1 : ℂ))
    continuous_const (fun t ht => by simp [twist, show t ≠ 0 from ht])
  have := congrFun h0 0
  norm_num [twist] at this

/-- The symmetric square of a coordinate is not a two-form. -/
theorem not_isClosedTwoForm_symmetric :
    ¬ torusBundle.IsClosedTwoForm fun _ => (varCoord 0).smulRight (varCoord 0) := fun h => by
  have e := h.1 flatConnection (coordVariation 0)
  have hv : varCoord 0 (coordVariation 0) = 1 := by
    show scalarForm (coordVariation 0) _ _ = 1
    rw [scalarForm_coordVariation]
    simp
  simp [hv] at e

/-- The pullback of `c(x₀) dx₀ ∧ dx₁` by two smooth functions is smooth and closed for smooth
`c`. -/
theorem cyclic_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {F : V → V → V → ℝ} (hF : ∀ x y, F x y = fun v => c (f v) *
      (fderiv ℝ f v x * fderiv ℝ g v y - fderiv ℝ g v x * fderiv ℝ f v y)) :
    (∀ x y, ContDiff ℝ ∞ (F x y)) ∧ ∀ v x y z, fderiv ℝ (F y z) v x + fderiv ℝ (F z x) v y +
      fderiv ℝ (F x y) v z = 0 := by
  have hf1 : ∀ x, ContDiff ℝ ∞ fun v => fderiv ℝ f v x := fun x =>
    ((contDiff_infty_iff_fderiv.1 hf).2).clm_apply contDiff_const
  have hg1 : ∀ x, ContDiff ℝ ∞ fun v => fderiv ℝ g v x := fun x =>
    ((contDiff_infty_iff_fderiv.1 hg).2).clm_apply contDiff_const
  simp only [hF]
  refine ⟨fun x y => (hc.comp hf).mul
    (((hf1 x).mul (hg1 y)).sub ((hg1 x).mul (hf1 y))), fun v x y z => ?_⟩
  have d1 : ∀ {h : V → ℝ}, ContDiff ℝ ∞ h → DifferentiableAt ℝ h v := fun hh =>
    hh.differentiable (by simp) v
  have h2 : ∀ {h : V → ℝ}, ContDiff ℝ ∞ h → ∀ p u,
      fderiv ℝ (fun v => fderiv ℝ h v p) v u = fderiv ℝ (fderiv ℝ h) v u p := fun hh p u => by
    rw [fderiv_clm_apply (((contDiff_infty_iff_fderiv.1 hh).2).differentiable (by simp) v)
      (differentiableAt_const p)]
    simp
  have sf := (hf.contDiffAt (x := v)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have sg := (hg.contDiffAt (x := v)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hcf : HasFDerivAt (fun v => c (f v)) (deriv c (f v) • fderiv ℝ f v) v :=
    (hc.differentiable (by simp) (f v)).hasDerivAt.comp_hasFDerivAt v (d1 hf).hasFDerivAt
  have key : ∀ p q u, fderiv ℝ (fun v => c (f v) *
      (fderiv ℝ f v p * fderiv ℝ g v q - fderiv ℝ g v p * fderiv ℝ f v q)) v u =
      deriv c (f v) * fderiv ℝ f v u *
        (fderiv ℝ f v p * fderiv ℝ g v q - fderiv ℝ g v p * fderiv ℝ f v q) +
      c (f v) *
        (fderiv ℝ (fderiv ℝ f) v u p * fderiv ℝ g v q +
          fderiv ℝ f v p * fderiv ℝ (fderiv ℝ g) v u q -
          (fderiv ℝ (fderiv ℝ g) v u p * fderiv ℝ f v q +
            fderiv ℝ g v p * fderiv ℝ (fderiv ℝ f) v u q)) := fun p q u => by
    rw [fderiv_fun_mul hcf.differentiableAt
        (((d1 (hf1 p)).fun_mul (d1 (hg1 q))).fun_sub ((d1 (hg1 p)).fun_mul (d1 (hf1 q)))),
      hcf.fderiv,
      fderiv_fun_sub ((d1 (hf1 p)).fun_mul (d1 (hg1 q))) ((d1 (hg1 p)).fun_mul (d1 (hf1 q))),
      fderiv_fun_mul (d1 (hf1 p)) (d1 (hg1 q)), fderiv_fun_mul (d1 (hg1 p)) (d1 (hf1 q))]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, h2 hf, h2 hg]
    ring
  rw [key, key, key, sf y x, sf z x, sf z y, sg y x, sg z x, sg z y]
  ring

/-- A multiple of a bilinear form on two vectors. -/
theorem smul_apply₂ {M : Type} [AddCommGroup M] [Module ℝ M] (c : ℝ) (T : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (a b : M) : (c • T) a b = c * T a b :=
  rfl

/-- The first coordinate grows by a quarter along a square in the coordinate directions. -/
theorem coord_square {Γ : ℝ × ℝ → torusBundle.Connection} (hΓ : torusBundle.IsSmoothFamily Γ)
    (hd : ∀ z, torusBundle.HasVariation Γ z (1, 0) ((1 / 4 : ℝ) • coordVariation 0)) (s : ℝ) :
    coord 0 (Γ (s, 0)) = s / 4 + coord 0 (Γ (0, 0)) := by
  have hs : ∀ s : ℝ, HasDerivAt (fun t => coord 0 (Γ (t, (0 : ℝ)))) (1 / 4) s := fun s => by
    have hc0 := (contDiff_coord hΓ 0).differentiable (by simp) (s, 0)
    have h1 := hc0.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
    refine h1.congr_deriv ?_
    rw [fderiv_coord hΓ (hd (s, 0)) 0, map_smul]
    show (1 / 4 : ℝ) • scalarForm (coordVariation 0) _ _ = (1 / 4 : ℝ)
    rw [scalarForm_coordVariation]
    simp
  have hk : ∀ x, HasDerivAt (fun t => coord 0 (Γ (t, (0 : ℝ))) - t / 4) 0 x := fun x => by
    simpa using (hs x).fun_sub ((hasDerivAt_id x).div_const 4)
  have := is_const_of_deriv_eq_zero (fun x => (hk x).differentiableAt) (fun x => (hk x).deriv) s 0
  simp at this
  linarith

/-- **The form `c(x₀) dx₀ ∧ dx₁` is closed exactly when the function `c` is smooth.** -/
theorem isClosedTwoForm_comp_smul_iff (c : ℝ → ℝ) :
    torusBundle.IsClosedTwoForm (fun A => c (coord 0 A) • coordTwoForm) ↔ ContDiff ℝ ∞ c := by
  refine ⟨fun h => ?_, fun hc => ⟨fun A a => ?_, fun V _ _ _ γ d hγ hd => ?_⟩⟩
  · obtain ⟨Γ, hΓ, hd, hw⟩ := exists_square
    obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation hΓ
    have e : ∀ z, (L z (1, 0) = (1 / 4 : ℝ) • coordVariation 0) ∧ L z (0, 1) = coordVariation 1 :=
      fun z => ⟨(hL z _).unique (hd z).1, (hL z _).unique (hd z).2⟩
    have hs : ContDiff ℝ ∞ fun x : ℝ => (4 * (x - coord 0 (Γ (0, 0))), (0 : ℝ)) := by fun_prop
    have h' := ((h.2 _ Γ (fun z u => L z u) hΓ hL).1 (1, 0) (0, 1)).comp hs
    simp only [Function.comp_def, e, LinearMap.smul_apply, smul_eq_mul, hw] at h'
    have hx : c = fun x => 4 * (c (coord 0 (Γ (4 * (x - coord 0 (Γ (0, 0))), 0))) * (1 / 4)) :=
      funext fun x => by rw [coord_square hΓ fun z => (hd z).1]; ring_nf
    rw [hx]
    exact contDiff_const.mul h'
  · show c (coord 0 A) * (varCoord 0 a * varCoord 1 a - varCoord 1 a * varCoord 0 a) = 0
    ring
  · have hval : ∀ x y, (fun v => (c (coord 0 (γ v)) • coordTwoForm) (d v x) (d v y)) =
        fun v => c (coord 0 (γ v)) *
          (fderiv ℝ (fun v => coord 0 (γ v)) v x * fderiv ℝ (fun v => coord 1 (γ v)) v y -
            fderiv ℝ (fun v => coord 1 (γ v)) v x * fderiv ℝ (fun v => coord 0 (γ v)) v y) :=
      fun x y => funext fun v =>
        ((smul_apply₂ (c (coord 0 (γ v))) coordTwoForm (d v x) (d v y)).trans
          (congrArg (fun r => c (coord 0 (γ v)) * r)
            ((coordTwoForm_apply (d v x) (d v y)).trans
              (congrArg₂ (fun p q : ℝ => p - q)
                (congrArg₂ (fun p q : ℝ => p * q) (fderiv_coord hγ (hd v x) 0).symm
                  (fderiv_coord hγ (hd v y) 1).symm)
                (congrArg₂ (fun p q : ℝ => p * q) (fderiv_coord hγ (hd v x) 1).symm
                  (fderiv_coord hγ (hd v y) 0).symm)))))
    exact cyclic_comp (contDiff_coord hγ 0) (contDiff_coord hγ 1) hc
      (F := fun x y v => (c (coord 0 (γ v)) • coordTwoForm) (d v x) (d v y)) hval

/-- The form `dx₀ ∧ dx₁` is closed. -/
theorem isClosedTwoForm_coordTwoForm : torusBundle.IsClosedTwoForm fun _ => coordTwoForm := by
  simpa using (isClosedTwoForm_comp_smul_iff fun _ => 1).2 contDiff_const

/-- The form `x₀ dx₀ ∧ dx₁` is closed. -/
theorem isClosedTwoForm_coord_smul :
    torusBundle.IsClosedTwoForm fun A => coord 0 A • coordTwoForm :=
  (isClosedTwoForm_comp_smul_iff fun x => x).2 contDiff_id

/-- The indicator of the connections with rational first coordinate. -/
abbrev rationalCoord (A : torusBundle.Connection) : ℝ := by
  classical exact if Irrational (coord 0 A) then 0 else 1

/-- Along a square in the coordinate directions the indicator is not continuous. -/
theorem not_continuous_rationalCoord {Γ : ℝ × ℝ → torusBundle.Connection}
    (hΓ : torusBundle.IsSmoothFamily Γ)
    (hd : ∀ z, torusBundle.HasVariation Γ z (1, 0) ((1 / 4 : ℝ) • coordVariation 0)) :
    ¬ Continuous fun s : ℝ => rationalCoord (Γ (s, 0)) := fun hc => by
  have hlin := coord_square hΓ hd
  have h' := hc.comp ((continuous_const (y := (4 : ℝ))).mul
    (continuous_id.sub (continuous_const (y := coord 0 (Γ (0, 0))))))
  have hval : ∀ x : ℝ, coord 0 (Γ (4 * (x - coord 0 (Γ (0, 0))), (0 : ℝ))) = x := fun x => by
    rw [hlin]; ring
  have h0 := h'.ext_on dense_irrational (g := fun _ => (0 : ℝ)) continuous_const
    fun x hx => if_pos ((hval x).symm ▸ hx)
  have h1 := congrFun h0 0
  have e : rationalCoord (Γ (4 * (0 - coord 0 (Γ (0, 0))), (0 : ℝ))) = 1 :=
    if_neg (by rw [hval]; exact not_irrational_zero)
  exact one_ne_zero (e.symm.trans h1)

/-- With a coefficient that is not smooth the form is not closed. -/
theorem not_isClosedTwoForm_rational :
    ¬ torusBundle.IsClosedTwoForm fun A => rationalCoord A • coordTwoForm := fun h => by
  obtain ⟨Γ, hΓ, hd, hw⟩ := exists_square
  obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation hΓ
  have hc := ((h.2 _ Γ (fun z u => L z u) hΓ hL).1 (1, 0) (0, 1)).continuous.comp
    (Continuous.prodMk continuous_id (continuous_const (y := (0 : ℝ))))
  have e : ∀ z, (L z (1, 0) = (1 / 4 : ℝ) • coordVariation 0) ∧ L z (0, 1) = coordVariation 1 :=
    fun z => ⟨(hL z _).unique (hd z).1, (hL z _).unique (hd z).2⟩
  simp only [Function.comp_def, id_eq, e, LinearMap.smul_apply, smul_eq_mul, hw] at hc
  exact not_continuous_rationalCoord hΓ (fun z => (hd z).1)
    ((hc.mul (continuous_const (y := (4 : ℝ)))).congr fun x => by rw [Pi.mul_apply]; ring)

/-- Circles whose radius jumps with the connection make no smooth line bundle. -/
theorem not_isSmoothHermitianLineBundle_jump :
    ¬ torusBundle.IsSmoothHermitianLineBundle (fun _ => ℂ)
      (fun A => Metric.sphere 0 (1 + rationalCoord A))
      (fun V _ _ _ _ σ => ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => σ (c t)) :=
  fun hb => by
    obtain ⟨Γ, hΓ, hd, -⟩ := exists_square
    obtain ⟨e, he, hf⟩ := (hb.2 _ Γ hΓ).1
    have hes := ((hf fun _ => 1).2 fun c _ => contDiff_const) (fun t => (t, (0 : ℝ)))
      (contDiff_id.prodMk contDiff_const)
    simp only [one_smul] at hes
    have hn : ∀ z, ‖e z‖ = 1 + rationalCoord (Γ z) := fun z => by simpa using he z
    exact not_continuous_rationalCoord hΓ (fun z => (hd z).1)
      ((hes.continuous.norm.sub (continuous_const (y := (1 : ℝ)))).congr fun t => by
        rw [Pi.sub_apply, hn]; ring)

/-- The phase between the trivialisations of windings `n` and `m` at a connection. -/
abbrev windingPhase (A : torusBundle.Connection) (n m : ℤ) : ℂ :=
  Circle.exp (2 * Real.pi * ((m - n : ℤ) * coord 0 A))

/-- The lines of the winding trivialisations of the torus are a smooth Hermitian line bundle. -/
theorem isSmoothHermitianLineBundle_windingPhase :
    torusBundle.IsSmoothHermitianLineBundle (fun A => invariantSections windingPhase A)
      (fun _ => {s | ∀ i, ‖s.1 i‖ = 1})
      (fun V _ _ _ _ σ => ∀ i (c : ℝ → V), ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun t => (σ (c t)).1 i) := by
  refine isSmoothHermitianLineBundle_invariantSections windingPhase (fun A n => by simp)
    (fun A n m => Circle.norm_coe _) (fun A n m l => ?_) fun V _ _ _ γ hγ n m c hc => ?_
  · rw [windingPhase, windingPhase, windingPhase, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    push_cast
    ring
  · have h : ContDiff ℝ ∞ fun t : ℝ => coord 0 (γ (c t)) := (contDiff_coord hγ 0).comp hc
    simp only [windingPhase, Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.mul h))).mul contDiff_const).cexp

/-- The transition phases of these lines vary with the connection. -/
theorem exists_windingPhase_ne :
    ∃ A A' : torusBundle.Connection, windingPhase A 0 1 ≠ windingPhase A' 0 1 := by
  obtain ⟨Γ, hΓ, hd, -⟩ := exists_square
  have hc : HasDerivAt (fun t => coord 0 (Γ (t, (0 : ℝ)))) (1 / 4) 0 := by
    refine (((contDiff_coord hΓ 0).differentiable (by simp) ((0 : ℝ), (0 : ℝ))).hasFDerivAt
      |>.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ)))).congr_deriv ?_
    rw [fderiv_coord hΓ (hd (0, 0)).1 0, map_smul]
    show (1 / 4 : ℝ) • scalarForm (coordVariation 0) _ _ = (1 / 4 : ℝ)
    rw [scalarForm_coordVariation]
    simp
  by_contra h
  push Not at h
  have he : ∀ t : ℝ, (windingPhase (Γ (t, 0)) 0 1 : ℂ) = windingPhase (Γ (0, 0)) 0 1 :=
    fun t => h _ _
  have hd' := (((hc.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp).congr_of_eventuallyEq
    (f₁ := fun _ => (windingPhase (Γ (0, 0)) 0 1 : ℂ)) (Filter.Eventually.of_forall fun t =>
      (he t).symm.trans (by simp [windingPhase, Circle.coe_exp]))
  have h0 := hd'.unique (hasDerivAt_const _ _)
  simp [Real.pi_ne_zero] at h0

/-- A sign that jumps with the connection. -/
abbrev jumpingPhase (A : torusBundle.Connection) (i j : Bool) : ℂ :=
  if i = j then 1 else 1 - 2 * rationalCoord A

/-- With a transition phase that jumps the invariant sections are no smooth line bundle. -/
theorem not_isSmoothHermitianLineBundle_jumpingPhase :
    ¬ torusBundle.IsSmoothHermitianLineBundle (fun A => invariantSections jumpingPhase A)
      (fun _ => {s | ∀ i, ‖s.1 i‖ = 1})
      (fun V _ _ _ _ σ => ∀ i (c : ℝ → V), ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun t => (σ (c t)).1 i) := fun hb => by
  obtain ⟨Γ, hΓ, hd, -⟩ := exists_square
  obtain ⟨e, he, hf⟩ := (hb.2 _ Γ hΓ).1
  have hes := (hf fun _ => 1).2 fun c _ => contDiff_const
  simp only [one_smul] at hes
  have hline : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hne : ∀ t : ℝ, (e (t, 0)).1 true ≠ 0 := fun t h => by
    simpa [h] using he (t, 0) true
  have hq := (hes false _ hline).continuous.div (hes true _ hline).continuous hne
  refine not_continuous_rationalCoord hΓ (fun z => (hd z).1)
    ((((continuous_const (y := (1 : ℝ))).sub (Complex.continuous_re.comp hq)).mul
      (continuous_const (y := (1 / 2 : ℝ)))).congr fun t => ?_)
  have h2 := (e (t, 0)).2 true false
  simp only [jumpingPhase, Bool.true_eq_false, ↓reduceIte] at h2
  simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
  show (1 - ((e (t, 0)).1 false / (e (t, 0)).1 true).re) * (1 / 2) = _
  rw [h2, mul_div_cancel_right₀ _ (hne t)]
  simp

end Circle

section ChernSimonsLines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The Chern–Simons lines, built from the cocycle of the phases between classifying maps, are a
smooth Hermitian line bundle over the connections. -/
theorem isSmoothHermitianLineBundle_chernSimons (D : UniversalData I G ξ lam)
    (P : SurfaceBundle I G) :
    P.IsSmoothHermitianLineBundle (fun A => D.line (P.field A).surface.orientation
        (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation
          (P.field A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) :=
  isSmoothHermitianLineBundle_lines D P

end ChernSimonsLines

section CircleLines

open CircleTorus CircleAction

attribute [local instance] torusAction

set_option maxSynthPendingDepth 3

/-- Universal data of the circle with the form of the square of the first Chern class exist. -/
theorem exists_circleData :
    ∃ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)),
      D.form = CircleLevel.levelForm :=
  let ⟨D⟩ := Universal.nonempty_universalData (𝓡 1) CircleLevel.isUniversalPrincipalBundle_circle _
  ⟨D, form_eq_levelForm D⟩

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : UniversalData (𝓡 1) Circle ξ lam)

/-- For such data this bundle over the circle connections of the torus does not come with the
transport of the trivial lines: around a loop it moves every unit vector. -/
theorem isSmoothHermitianLineBundle_torus (hD : D.form = CircleLevel.levelForm) :
    torusBundle.IsSmoothHermitianLineBundle
        (fun A => D.line (torusBundle.field A).surface.orientation (torusBundle.field A).connection)
        (fun A => {u : D.line (torusBundle.field A).surface.orientation
          (torusBundle.field A).connection | IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) ∧
      ∃ T, IsTransport D torusBundle quarterLoop 0 1 T ∧
        ∀ σ (F : PrincipalBundle.connectionMaps D.connection (quarterLoop 0).1)
          (y : Manifold.SmoothFundamentalCycle torusBundle.surface.orientation 2),
          IsUnitVector D σ → (T σ).1 ⟨F.1, mem_connectionMaps_one F⟩ y ≠ σ.1 F y := by
  obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) isSmoothFamily_quarterLoop 0 1
  exact ⟨isSmoothHermitianLineBundle_lines D torusBundle, T, hT,
    fun σ F y hσ => transport_quarterLoop_ne hD hT hσ F y⟩

end CircleLines

section Units

open UnitsGauge UnitsTorus
open Manifold (FlatTorus)

attribute [local instance] PrincipalBundle.rightMulAction

/-- The three coordinate potentials: `dx`, `i dx` and `dy`. -/
abbrev potential (k : Fin 3) : Plane →L[ℝ] ℂ :=
  (![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (0 : Fin 2),
    EuclideanSpace.proj (1 : Fin 2)] k : Plane →L[ℝ] ℝ).smulRight (![1, Complex.I, 1] k)

/-- The variations of the three potentials. -/
abbrev direction (k : Fin 3) : (torusUnits ℂ).Variation :=
  ⟨form (fun _ => potential k) - form fun _ => 0,
    form_sub_mem_direction contMDiff_const contMDiff_const⟩

/-- The horizontal vectors at the base point that read the three coordinates. -/
abbrev reading (k : Fin 3) : TangentBundle (torusUnits ℂ).IQ (torusUnits ℂ).bundle.E :=
  ⟨((FlatTorus.proj 0, 1) : (torusUnits ℂ).bundle.E),
    ((EuclideanSpace.single (![0, 0, 1] k) 1, 0) : Plane × ℂ)⟩

/-- The part that is read: real, imaginary, real. -/
abbrev part (k : Fin 3) : ℂ →ₗ[ℝ] ℝ :=
  (![Complex.reCLM, Complex.imCLM, Complex.reCLM] k : ℂ →L[ℝ] ℝ).toLinearMap

/-- The three coordinates of a variation. -/
def varU (k : Fin 3) : (torusUnits ℂ).Variation →ₗ[ℝ] ℝ where
  toFun a := part k (@id ℂ (a.1 (reading k).1 (reading k).2))
  map_add' _ _ := map_add (part k) _ _
  map_smul' _ _ := map_smul (part k) _ _

/-- The first coordinate of a connection. -/
def coordU (A : (torusUnits ℂ).Connection) : ℝ :=
  part 0 (@id ℂ (A.1 (reading 0).1 (reading 0).2))

/-- The coordinates of the three directions. -/
theorem varU_direction (k j : Fin 3) : varU k (direction j) = if k = j then 1 else 0 := by
  show part k (@id ℂ ((direction j).1 (reading k).1 (reading k).2)) = _
  refine (congrArg (part k) (form_sub_apply _ _ _ _)).trans ?_
  fin_cases k <;> fin_cases j <;> simp [part, potential, reading]

/-- A linear map on a combination of three vectors. -/
theorem linear_three {M : Type} [AddCommGroup M] [Module ℝ M] (L : M →ₗ[ℝ] ℝ) (a b c : ℝ)
    (x y z : M) : L (a • x + b • y + c • z) = a * L x + b * L y + c * L z := by
  simp

/-- The combination of the three directions with coefficients `z`. -/
abbrev combination (z : ℝ × ℝ × ℝ) : (torusUnits ℂ).Variation :=
  z.1 • direction 0 + z.2.1 • direction 1 + z.2.2 • direction 2

/-- The affine family of connections in the three directions. -/
def family (z : ℝ × ℝ × ℝ) : (torusUnits ℂ).Connection :=
  ⟨(combination z).1 +ᵥ (UnitsGauge.zero ℂ).1,
    AffineSubspace.vadd_mem_of_mem_direction (combination z).2 (UnitsGauge.zero ℂ).2⟩

/-- The affine family is smooth. -/
theorem isSmoothFamily_family : (torusUnits ℂ).IsSmoothFamily family := by
  have h : ∀ k, _ := fun k =>
    (SurfaceBundle.variation_contMDiff (direction k)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ))
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 := contDiff_snd.comp contDiff_snd
  exact (((contDiff_fst.contMDiff.comp contMDiff_fst).smul (h 0)).add
    ((h1.contMDiff.comp contMDiff_fst).smul (h 1))).add
      ((h2.contMDiff.comp contMDiff_fst).smul (h 2)) |>.add
        ((UnitsGauge.zero ℂ).2.contMDiff.comp contMDiff_snd)

/-- The derivatives of the affine family. -/
theorem hasVariation_family (z u : ℝ × ℝ × ℝ) :
    (torusUnits ℂ).HasVariation family z u (combination u) := fun q x => by
  have d : ∀ c e : ℝ, HasDerivAt (fun t : ℝ => c + t * e) e 0 := fun c e => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add c
  exact ((((d z.1 u.1).smul_const (@id ℂ ((direction 0).1 q x))).fun_add
    ((d z.2.1 u.2.1).smul_const (@id ℂ ((direction 1).1 q x)))).fun_add
    ((d z.2.2 u.2.2).smul_const (@id ℂ ((direction 2).1 q x)))).add_const
      (@id ℂ ((UnitsGauge.zero ℂ).1 q x))

/-- The coordinates of a combination. -/
theorem varU_combination (k : Fin 3) (z : ℝ × ℝ × ℝ) :
    varU k (combination z) = ![z.1, z.2.1, z.2.2] k := by
  refine (linear_three (varU k) _ _ _ _ _ _).trans ?_
  rw [varU_direction, varU_direction, varU_direction]
  fin_cases k <;> simp

/-- The first coordinate along the affine family is the first parameter. -/
theorem coordU_family (z : ℝ × ℝ × ℝ) : coordU (family z) = z.1 := by
  have hz : ∀ (q : (product ℂ).E) (e : Plane),
      @id ℂ (form (fun _ => (0 : Plane →L[ℝ] ℂ)) q ((e, 0) : Plane × ℂ)) = 0 := fun q e => by
    rw [form_apply]
    simp
  have h0 : part 0 (@id ℂ ((UnitsGauge.zero ℂ).1 (reading 0).1 (reading 0).2)) = 0 :=
    (congrArg (part 0) (hz (reading 0).1 (EuclideanSpace.single (![0, 0, 1] (0 : Fin 3)) 1))).trans
      (map_zero _)
  calc coordU (family z)
      = varU 0 (combination z) +
        part 0 (@id ℂ ((UnitsGauge.zero ℂ).1 (reading 0).1 (reading 0).2)) := map_add (part 0) _ _
    _ = z.1 := by rw [h0, varU_combination, add_zero]; rfl

/-- The form `u₀ du₁ ∧ du₂`. -/
abbrev threeCoordForm (A : (torusUnits ℂ).Connection) :
    (torusUnits ℂ).Variation →ₗ[ℝ] (torusUnits ℂ).Variation →ₗ[ℝ] ℝ :=
  coordU A • ((varU 1).smulRight (varU 2) - (varU 2).smulRight (varU 1))

/-- The form `u₀ du₁ ∧ du₂` is not closed. -/
theorem not_isClosedTwoForm_threeCoordForm :
    ¬ (torusUnits ℂ).IsClosedTwoForm threeCoordForm := fun h => by
  have hc := (h.2 _ family (fun _ u => combination u) isSmoothFamily_family hasVariation_family).2
    0 (1, 0, 0) (0, 1, 0) (0, 0, 1)
  have e : ∀ x y : ℝ × ℝ × ℝ,
      (fun z => threeCoordForm (family z) (combination x) (combination y)) =
        fun z => z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) := fun x y => funext fun z => by
    exact (smul_apply₂ (coordU (family z)) _ _ _).trans
      (congrArg₂ (fun p q : ℝ => p * q) (coordU_family z) (congrArg₂ (fun p q : ℝ => p - q)
        (congrArg₂ (fun p q : ℝ => p * q) (varU_combination 1 x) (varU_combination 2 y))
        (congrArg₂ (fun p q : ℝ => p * q) (varU_combination 2 x) (varU_combination 1 y))))
  simp only [e] at hc
  have hd : ∀ c : ℝ, fderiv ℝ (fun z : ℝ × ℝ × ℝ => z.1 * c) 0 =
      c • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) := fun c =>
    (hasFDerivAt_fst.mul_const c).fderiv
  rw [hd, hd, hd] at hc
  norm_num at hc

end Units

end

end ChernSimons.ConnectionSpaceSanity
