/-
Plane isotopy of diagrams as ambient isotopy of decorated plane graphs.
-/
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Knot.OrientedImage

/-!
# Diagrams as decorated plane graphs

The curves of a link diagram form a graph in the plane. Its vertices are the crossings, each with an
over strand, and the diagram of an oriented link gives directions to the edges. Two diagrams are
regarded as the same if an ambient isotopy of the plane carries the graph of one, with its over
strands and directions, onto that of the other.

`Diagram.PlaneDiagram.PlaneIsotopic` speaks of parametrised curves instead. This file shows that the
two relations agree, with directions (`planeIsotopic_iff`) and without
(`unorientedPlaneIsotopic_iff`): a diagram is determined by its decorated graph up to the numbering
and the parameters of its curves.
-/

open Set Filter Asymptotics Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.DecoratedGraph

variable {n : ℕ}

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The graph of a diagram: the union of its curves. -/
def graph (D : PlaneDiagram n) : Set Plane :=
  {p | ∃ i t, D i t = p}

/-- The over strands: the pairs of a crossing and a nonzero vector along its over strand. -/
def overStrands (D : PlaneDiagram n) : Set (Plane × Plane) :=
  {x | ∃ i t, D.IsOver i t ∧ ∃ c : ℝ, c ≠ 0 ∧ x = (D i t, c • deriv (D i) t)}

/-- The directions of the edges: the pairs of a point of the graph and a vector that points forward
along an edge through this point. -/
def directions (D : PlaneDiagram n) : Set (Plane × Plane) :=
  {x | ∃ i t, ∃ c : ℝ, 0 < c ∧ x = (D i t, c • deriv (D i) t)}

/-- The action of a map of the plane on the pairs of a point and a tangent vector there. -/
def push (g : Plane → Plane) (x : Plane × Plane) : Plane × Plane :=
  (g x.1, fderiv ℝ g x.1 x.2)

/-- A smooth family of diffeomorphisms of the plane that starts at the identity. -/
def IsAmbientIsotopy (ψ : ℝ → Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) ∞ (fun p : ℝ × Plane => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞

/-! ### Tangent lines of the graph -/

/-- A differentiable curve on the graph of a diagram is tangent to one of the branches through each
of its points. -/
theorem exists_tangent (D : PlaneDiagram n) {γ : ℝ → Plane} {t₀ : ℝ} {v : Plane}
    (hγ : HasDerivAt γ v t₀) (h : ∀ t, γ t ∈ graph D) :
    ∃ j s, D j s = γ t₀ ∧ planeDet (deriv (D j) s) v = 0 := by
  have h' : ∀ t, ∃ x : Fin n × ℝ, x.2 ∈ Icc 0 (2 * Real.pi) ∧ D x.1 x.2 = γ t := fun t => by
    obtain ⟨j, s, hs⟩ := h t
    obtain ⟨y, hy, hs'⟩ := (D.periodic j).exists_mem_Ico₀ Real.two_pi_pos s
    exact ⟨(j, y), Ico_subset_Icc_self hy, hs'.symm.trans hs⟩
  choose x hx hxγ using h'
  -- a limit of the parameters of the points near `γ t₀`
  set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] t₀)
  have hU : (U : Filter ℝ) ≤ 𝓝[≠] t₀ := Ultrafilter.of_le _
  have hU0 : (U : Filter ℝ) ≤ 𝓝 t₀ := hU.trans nhdsWithin_le_nhds
  obtain ⟨⟨j, s⟩, -, hjs⟩ := (isCompact_univ.prod isCompact_Icc).ultrafilter_le_nhds (U.map x)
    (s := (univ : Set (Fin n)) ×ˢ Icc 0 (2 * Real.pi))
    (le_principal_iff.2 (show x ⁻¹' _ ∈ (U : Filter ℝ) from univ_mem' fun t => ⟨mem_univ _, hx t⟩))
  have hlim : Tendsto x U (𝓝 (j, s)) := hjs
  have hj : ∀ᶠ t in (U : Filter ℝ), (x t).1 = j :=
    (continuous_fst.continuousAt.tendsto.comp hlim).eventually
      ((isOpen_discrete {j}).mem_nhds rfl)
  have hs : Tendsto (fun t => (x t).2) U (𝓝 s) := continuous_snd.continuousAt.tendsto.comp hlim
  have heq : (fun t => D j (x t).2) =ᶠ[U] γ := hj.mono fun t ht => by
    show D j (x t).2 = γ t
    rw [← ht, hxγ]
  have hd : HasDerivAt (D j) (deriv (D j) s) s :=
    ((D.contDiff j).differentiable (by simp) s).hasDerivAt
  have h0 : D j s = γ t₀ := tendsto_nhds_unique
    (((D.contDiff j).continuous.tendsto s).comp hs)
    ((hγ.continuousAt.tendsto.mono_left hU0).congr' heq.symm)
  refine ⟨j, s, h0, ?_⟩
  have e1 : (fun t => D j (x t).2 - D j s - ((x t).2 - s) • deriv (D j) s) =o[U]
      fun t => (x t).2 - s := (hasDerivAt_iff_isLittleO.1 hd).comp_tendsto hs
  have e2 : (fun t => γ t - γ t₀ - (t - t₀) • v) =o[U] fun t => t - t₀ :=
    (hasDerivAt_iff_isLittleO.1 hγ).mono hU0
  have e3 : (fun t => (x t).2 - s) =O[U] fun t => t - t₀ := by
    have h1 : (fun t => (x t).2 - s) =O[U] fun t => D j (x t).2 - D j s :=
      (HasDerivAtFilter.isTheta_sub hd (D.deriv_ne_zero j s)).isBigO_symm.comp_tendsto
        (hs.prodMk (tendsto_pure.2 (Eventually.of_forall fun _ => rfl)))
    refine h1.trans (((hγ.isBigO_sub).mono hU0).congr' ?_ EventuallyEq.rfl)
    filter_upwards [heq] with t ht
    rw [h0, ← ht]
  have e4 : (fun t => (t - t₀) * planeDet (deriv (D j) s) v) =o[U] fun t => t - t₀ := by
    have h1 : (fun t => (t - t₀) • v - ((x t).2 - s) • deriv (D j) s) =o[U] fun t => t - t₀ := by
      refine ((e1.trans_isBigO e3).sub e2).congr' ?_ EventuallyEq.rfl
      filter_upwards [heq] with t ht
      rw [h0, ← ht]
      abel
    have h2 : ∀ i, (fun t => ((t - t₀) • v - ((x t).2 - s) • deriv (D j) s) i) =o[U]
        fun t => t - t₀ := fun i =>
      (IsBigO.of_norm_le fun t => PiLp.norm_apply_le _ i).trans_isLittleO h1.norm_left
    refine (((h2 1).const_mul_left (deriv (D j) s 0)).sub
      ((h2 0).const_mul_left (deriv (D j) s 1))).congr_left fun t => ?_
    simp only [planeDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  by_contra hne
  have e5 : (fun t => t - t₀) =o[U] fun t => t - t₀ := by
    have := e4.const_mul_left (planeDet (deriv (D j) s) v)⁻¹
    refine this.congr_left fun t => ?_
    field_simp
  refine isLittleO_irrefl ?_ e5
  have hne' : ∀ᶠ t in (U : Filter ℝ), t ≠ t₀ := hU self_mem_nhdsWithin
  exact (hne'.mono fun t ht => sub_ne_zero.2 ht).frequently

/-! ### The lift of a diagram to the lines of the plane -/

/-- The line through `0` and the nonzero vector `v`, as the point `z / conj z` of the unit circle
with `z = v 0 + v 1 * I`. -/
def line (v : Plane) : ℂ :=
  (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ ⟨v 0, v 1⟩)⁻¹

/-- A nonzero vector is not `0` as a complex number. -/
theorem mk_ne_zero {v : Plane} (hv : v ≠ 0) : starRingEnd ℂ ⟨v 0, v 1⟩ ≠ 0 := by
  refine (map_ne_zero _).2 fun h => hv ?_
  ext i
  fin_cases i
  exacts [congrArg Complex.re h, congrArg Complex.im h]

/-- Two nonzero vectors span one line exactly when their determinant vanishes. -/
theorem line_eq_iff {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    line v = line w ↔ planeDet v w = 0 := by
  rw [line, line, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (mk_ne_zero hv) (mk_ne_zero hw), Complex.ext_iff]
  simp only [planeDet, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The tangent line of a curve of a diagram depends smoothly on the parameter. -/
theorem contDiff_line (D : PlaneDiagram n) (i : Fin n) :
    ContDiff ℝ ∞ fun t => line (deriv (D i) t) := by
  have hd : ContDiff ℝ ∞ (deriv (D i)) := (contDiff_infty_iff_deriv.1 (D.contDiff i)).2
  have hz : ContDiff ℝ ∞ fun t => (⟨deriv (D i) t 0, deriv (D i) t 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_euclidean.1 hd 0).prodMk (contDiff_euclidean.1 hd 1))
  exact hz.mul ((Complex.conjCLE.contDiff.comp hz).inv fun t => mk_ne_zero (D.deriv_ne_zero i t))

/-- The curves of a diagram with their tangent lines form a link: at a crossing the two branches
have different tangent lines. -/
def lift (D : PlaneDiagram n) : Knot.Link 𝓘(ℝ, Plane × ℂ) (Plane × ℂ) n :=
  Knot.Link.ofContDiff (fun i t => (D i t, line (deriv (D i) t)))
    (fun i => (D.contDiff i).prodMk (contDiff_line D i))
    (fun i t => Prod.ext (D.periodic i t)
      (congrArg line (Knot.Link.deriv_periodic_of_periodic (D.periodic i) t)))
    (fun i t h0 => D.deriv_ne_zero i t (by
      have h := (((D.contDiff i).prodMk (contDiff_line D i)).differentiable (by simp) t).hasDerivAt
      rw [h0] at h
      exact ((ContinuousLinearMap.fst ℝ Plane ℂ).hasFDerivAt.comp_hasDerivAt t h).deriv))
    (fun i j s t h => by
      by_contra hne
      exact D.planeDet_deriv_ne_zero (congrArg Prod.fst h) hne
        ((line_eq_iff (D.deriv_ne_zero i s) (D.deriv_ne_zero j t)).1 (congrArg Prod.snd h)))

/-- The underlying set of the lift of a diagram depends only on its graph. -/
theorem carrier_lift_subset {D D' : PlaneDiagram n} (h : graph D' ⊆ graph D) :
    (lift D').carrier ⊆ (lift D).carrier := by
  rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
  obtain ⟨j, s, hs, hd⟩ := exists_tangent D
    ((D'.contDiff i).differentiable (by simp) t).hasDerivAt fun t => h ⟨i, t, rfl⟩
  exact mem_iUnion.2 ⟨j, s, Prod.ext hs
    ((line_eq_iff (D.deriv_ne_zero j s) (D'.deriv_ne_zero i t)).2 hd)⟩

/-- **Diagrams with the same graph** differ by the numbering, the directions and the parameters of
their curves. -/
theorem exists_reparam {D D' : PlaneDiagram n} (h : graph D = graph D') :
    ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (φ : Fin n → ℝ → ℝ),
      (∀ i, IsCircleReparam (φ i)) ∧
      ∀ i t, D' i t = D (σ i) (PlaneDiagram.flipParam (ε i) (φ i t)) := by
  obtain ⟨σ, hσ⟩ := (lift D).exists_perm_range_subset_of_carrier_eq (lift D')
    ((carrier_lift_subset h.le).antisymm (carrier_lift_subset h.ge))
  have key : ∀ i, ∃ (b : Bool) (φ : ℝ → ℝ), IsCircleReparam φ ∧
      ∀ t, D' i t = D (σ i) (PlaneDiagram.flipParam b (φ t)) := fun i => by
    obtain ⟨u, c, hu, hc, hcd⟩ := Knot.Link.exists_ne_zero_smul_deriv_of_range_subset
      ((lift D).contDiff (σ i)) ((lift D).periodic _) ((lift D).deriv_ne_zero _)
      (fun _ _ h => ((lift D).injective h).2) ((lift D').contDiff i) (hσ i)
      ((lift D').deriv_ne_zero i 0)
    obtain ⟨b, hb⟩ : ∃ b : Bool, 0 < (bif b then -1 else 1) * c := by
      rcases lt_or_gt_of_ne hc with h | h
      exacts [⟨true, by simpa using h⟩, ⟨false, by simpa using h⟩]
    set L := (lift D).reorient fun _ => b
    have hL : ∀ t, L (σ i) t = lift D (σ i) (PlaneDiagram.flipParam b t) := fun t => rfl
    have hLd : deriv (L (σ i)) (PlaneDiagram.flipParam b u) =
        (bif b then (-1 : ℝ) else 1) • deriv (lift D (σ i)) u := by
      cases b
      · exact (one_smul ℝ _).symm
      · show deriv (fun t => lift D (σ i) (-t)) (-u) = (-1 : ℝ) • _
        rw [deriv_comp_neg, neg_neg, neg_one_smul]
    obtain ⟨φ, hφ, hφ', hper, hφL⟩ := Knot.Link.exists_reparam_of_range_subset
      (L.contDiff (σ i)) (L.periodic _) (L.deriv_ne_zero _) (fun _ _ h => (L.injective h).2)
      ((lift D').contDiff i) ((lift D').periodic i) ((lift D').deriv_ne_zero i)
      (fun _ _ h => ((lift D').injective h).2)
      (fun x hx => by
        obtain ⟨t, rfl⟩ := hσ i hx
        exact ⟨PlaneDiagram.flipParam b t, by rw [hL, PlaneDiagram.flipParam_involutive]⟩)
      ⟨0, PlaneDiagram.flipParam b u, by rw [hL, PlaneDiagram.flipParam_involutive, hu],
        (bif b then -1 else 1) * c, hb, by
          rw [hcd, hLd, smul_smul]
          congr 1
          cases b <;> simp⟩
    exact ⟨b, φ, ⟨hφ, hper, hφ'⟩, fun t => congrArg Prod.fst (hφL t)⟩
  choose ε φ hφ hφD using key
  exact ⟨σ, ε, φ, hφ, hφD⟩

/-! ### Over strands and directions -/

/-- Two parameters of one point with parallel velocities are equal on the circles. -/
theorem sameParam_of_smul (D : PlaneDiagram n) {i j : Fin n} {s t c d : ℝ} (h : D i s = D j t)
    (hc : c ≠ 0) (hd : c • deriv (D i) s = d • deriv (D j) t) :
    i = j ∧ deriv (D i) s = deriv (D j) t ∧ (D.IsOver i s ↔ D.IsOver j t) := by
  have h0 : planeDet (deriv (D i) s) (deriv (D j) t) = 0 := by
    have h1 := congrArg (fun v : Plane => v 0) hd
    have h2 := congrArg (fun v : Plane => v 1) hd
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2
    refine (mul_eq_zero.1 ?_).resolve_left hc
    rw [planeDet]
    linear_combination deriv (D j) t 1 * h1 - deriv (D j) t 0 * h2
  by_cases hst : SameParam i j s t
  · obtain ⟨rfl, k, hk⟩ := hst
    obtain rfl : s = t + k * (2 * Real.pi) := by linarith
    refine ⟨rfl, (Knot.Link.deriv_periodic_of_periodic (D.periodic i)).int_mul k t, ?_⟩
    have hp : Function.Periodic (D.IsOver i) (2 * Real.pi) := fun t =>
      propext (D.isOver_periodic i t)
    rw [hp.int_mul k t]
  · exact absurd h0 (D.planeDet_deriv_ne_zero h hst)

/-- The over strands know which branches pass over. -/
theorem mem_overStrands (D : PlaneDiagram n) {i : Fin n} {t c : ℝ} (hc : c ≠ 0) :
    (D i t, c • deriv (D i) t) ∈ overStrands D ↔ D.IsOver i t := by
  refine ⟨?_, fun h => ⟨i, t, h, c, hc, rfl⟩⟩
  rintro ⟨j, s, ho, d, -, h⟩
  exact (sameParam_of_smul D (congrArg Prod.fst h) hc (congrArg Prod.snd h)).2.2.2 ho

/-- The directions of the edges know the directions of the curves. -/
theorem mem_directions (D : PlaneDiagram n) {i : Fin n} {t c : ℝ} (hc : c ≠ 0) :
    (D i t, c • deriv (D i) t) ∈ directions D ↔ 0 < c := by
  refine ⟨?_, fun h => ⟨i, t, c, h, rfl⟩⟩
  rintro ⟨j, s, d, hd, h⟩
  have h' : c • deriv (D i) t = d • deriv (D j) s := congrArg Prod.snd h
  rw [(sameParam_of_smul D (congrArg Prod.fst h) hc h').2.1] at h'
  rwa [smul_left_injective ℝ (D.deriv_ne_zero j s) h']

/-! ### Reparametrised diagrams -/

section Reparam

variable {D D' : PlaneDiagram n} {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {φ : Fin n → ℝ → ℝ}

/-- The sign of a change of direction. -/
theorem sign_ne_zero (b : Bool) : (bif b then (-1 : ℝ) else 1) ≠ 0 := by
  cases b <;> simp

/-- The velocity of a curve with a new parameter. -/
theorem deriv_reparam (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, D' i t = D (σ i) (PlaneDiagram.flipParam (ε i) (φ i t))) (i : Fin n) (t : ℝ) :
    deriv (D' i) t = (deriv (φ i) t * bif ε i then (-1 : ℝ) else 1) •
      deriv (D (σ i)) (PlaneDiagram.flipParam (ε i) (φ i t)) := by
  rw [mul_smul, ← PlaneDiagram.deriv_comp_flipParam, show D' i = _ from funext (h i)]
  exact (((D.contDiff_reorient (fun _ => ε i) (σ i)).differentiable (by simp) _).hasDerivAt.scomp t
    ((hφ i).1.differentiable (by simp) t).hasDerivAt).deriv

/-- Every parameter is the image of a new parameter. -/
theorem exists_param (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (hφ : ∀ i, IsCircleReparam (φ i))
    (j : Fin n) (s : ℝ) : ∃ i t, j = σ i ∧ s = PlaneDiagram.flipParam (ε i) (φ i t) := by
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨t, ht⟩ := (hφ i).surjective (PlaneDiagram.flipParam (ε i) s)
  exact ⟨i, t, rfl, by rw [ht, PlaneDiagram.flipParam_involutive]⟩

/-- Diagrams that differ by the numbering, the directions and the parameters of their curves have
the same graph. -/
theorem graph_eq (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, D' i t = D (σ i) (PlaneDiagram.flipParam (ε i) (φ i t))) : graph D = graph D' := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j, s, rfl⟩
    obtain ⟨i, t, rfl, rfl⟩ := exists_param σ ε hφ j s
    exact ⟨i, t, h i t⟩
  · rintro _ ⟨i, t, rfl⟩
    exact ⟨σ i, _, (h i t).symm⟩

/-- They have the same over strands if the overcrossings correspond. -/
theorem overStrands_eq_iff (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, D' i t = D (σ i) (PlaneDiagram.flipParam (ε i) (φ i t))) :
    overStrands D = overStrands D' ↔
      ∀ i t, D'.IsOver i t ↔ D.IsOver (σ i) (PlaneDiagram.flipParam (ε i) (φ i t)) := by
  have hm : ∀ i t, (deriv (φ i) t * bif ε i then (-1 : ℝ) else 1) ≠ 0 := fun i t =>
    mul_ne_zero ((hφ i).2.2 t).ne' (sign_ne_zero _)
  have key : ∀ i t, (D' i t, deriv (D' i) t) ∈ overStrands D ↔
      D.IsOver (σ i) (PlaneDiagram.flipParam (ε i) (φ i t)) := fun i t => by
    rw [h, deriv_reparam hφ h, mem_overStrands D (hm i t)]
  have key' : ∀ i t, (D' i t, deriv (D' i) t) ∈ overStrands D' ↔ D'.IsOver i t := fun i t => by
    have := mem_overStrands D' (i := i) (t := t) one_ne_zero
    rwa [one_smul] at this
  refine ⟨fun ho i t => by rw [← key, ← key', ho], fun ho => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨j, s, hs, c, hc, rfl⟩
    obtain ⟨i, t, rfl, rfl⟩ := exists_param σ ε hφ j s
    refine ⟨i, t, (ho i t).2 hs, c / (deriv (φ i) t * bif ε i then (-1 : ℝ) else 1),
      div_ne_zero hc (hm i t), Prod.ext (h i t).symm ?_⟩
    rw [deriv_reparam hφ h, smul_smul, div_mul_cancel₀ _ (hm i t)]
  · rintro _ ⟨i, t, ht, c, hc, rfl⟩
    refine ⟨σ i, _, (ho i t).1 ht, _, mul_ne_zero hc (hm i t), Prod.ext (h i t) ?_⟩
    rw [deriv_reparam hφ h, smul_smul]

/-- They have the same directions exactly if no curve is reversed. -/
theorem directions_eq_iff (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, D' i t = D (σ i) (PlaneDiagram.flipParam (ε i) (φ i t))) :
    directions D = directions D' ↔ ∀ i, ε i = false := by
  have hm : ∀ i t, (deriv (φ i) t * bif ε i then (-1 : ℝ) else 1) ≠ 0 := fun i t =>
    mul_ne_zero ((hφ i).2.2 t).ne' (sign_ne_zero _)
  have key : ∀ i t, (D' i t, deriv (D' i) t) ∈ directions D ↔
      0 < deriv (φ i) t * bif ε i then (-1 : ℝ) else 1 := fun i t => by
    rw [h, deriv_reparam hφ h, mem_directions D (hm i t)]
  refine ⟨fun hd i => ?_, fun hε => Subset.antisymm ?_ ?_⟩
  · have h1 := (key i 0).1 (hd ▸ ⟨i, 0, 1, one_pos, by rw [one_smul]⟩)
    have h2 := (hφ i).2.2 0
    cases hb : ε i
    · rfl
    · rw [hb] at h1
      simp only [cond_true, mul_neg, mul_one, Left.neg_pos_iff] at h1
      exact absurd h1 h2.le.not_gt
  · rintro _ ⟨j, s, c, hc, rfl⟩
    obtain ⟨i, t, rfl, rfl⟩ := exists_param σ ε hφ j s
    refine ⟨i, t, c / deriv (φ i) t, div_pos hc ((hφ i).2.2 t), Prod.ext (h i t).symm ?_⟩
    rw [deriv_reparam hφ h, smul_smul, hε, cond_false, mul_one,
      div_mul_cancel₀ _ ((hφ i).2.2 t).ne']
  · rintro _ ⟨i, t, c, hc, rfl⟩
    refine ⟨σ i, _, _, mul_pos hc ((hφ i).2.2 t), Prod.ext (h i t) ?_⟩
    rw [deriv_reparam hφ h, smul_smul, hε, cond_false, mul_one]

end Reparam

/-! ### Images under diffeomorphisms of the plane -/

section Image

variable (D : PlaneDiagram n) (g : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)

/-- The action of a diffeomorphism on a multiple of the velocity of a curve. -/
theorem push_smul (i : Fin n) (t c : ℝ) :
    push g (D i t, c • deriv (D i) t) = (D.mapDiffeo g i t, c • deriv (D.mapDiffeo g i) t) := by
  have h : deriv (D.mapDiffeo g i) t = fderiv ℝ g (D i t) (deriv (D i) t) :=
    ((g.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  rw [push, map_smul, h]
  rfl

/-- The graph of the image of a diagram. -/
theorem image_graph : g '' graph D = graph (D.mapDiffeo g) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩
  · rintro _ ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, rfl⟩

/-- The over strands of the image of a diagram. -/
theorem image_overStrands : push g '' overStrands D = overStrands (D.mapDiffeo g) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, t, h, c, hc, rfl⟩, rfl⟩
    exact ⟨i, t, h, c, hc, push_smul D g i t c⟩
  · rintro _ ⟨i, t, h, c, hc, rfl⟩
    exact ⟨_, ⟨i, t, h, c, hc, rfl⟩, push_smul D g i t c⟩

/-- The directions of the image of a diagram. -/
theorem image_directions : push g '' directions D = directions (D.mapDiffeo g) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, t, c, hc, rfl⟩, rfl⟩
    exact ⟨i, t, c, hc, push_smul D g i t c⟩
  · rintro _ ⟨i, t, c, hc, rfl⟩
    exact ⟨_, ⟨i, t, c, hc, rfl⟩, push_smul D g i t c⟩

end Image

/-- The directions of a diagram lie over its graph. -/
theorem image_fst_directions (D : PlaneDiagram n) : Prod.fst '' directions D = graph D := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, t, c, hc, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩
  · rintro _ ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-! ### Ambient isotopy of decorated graphs -/

/-- **Diagrams with directions.** Two diagrams are plane isotopic exactly if an ambient isotopy of
the plane carries the directed graph of the first, with its over strands, onto that of the
second. -/
theorem planeIsotopic_iff {D D' : PlaneDiagram n} :
    D.PlaneIsotopic D' ↔ ∃ ψ, IsAmbientIsotopy ψ ∧
      push (ψ 1) '' directions D = directions D' ∧
      push (ψ 1) '' overStrands D = overStrands D' := by
  constructor
  · rintro ⟨σ, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, ho⟩
    have h : ∀ i t, D' i t = D.mapDiffeo (ψ 1) (σ i) (PlaneDiagram.flipParam false (φ i t)) :=
      fun i t => (congrFun hψ1 (i, t)).symm
    refine ⟨ψ, ⟨hψ, hψ0⟩, ?_, ?_⟩
    · rw [image_directions]
      exact (directions_eq_iff hφ h).2 fun _ => rfl
    · rw [image_overStrands]
      exact (overStrands_eq_iff hφ h).2 ho
  · rintro ⟨ψ, ⟨hψ, hψ0⟩, hd, ho⟩
    rw [image_directions] at hd
    rw [image_overStrands] at ho
    obtain ⟨σ, ε, φ, hφ, h⟩ := exists_reparam (D := D.mapDiffeo (ψ 1)) (D' := D')
      (by rw [← image_fst_directions, hd, image_fst_directions])
    have hε := (directions_eq_iff hφ h).1 hd
    have ho' := (overStrands_eq_iff hφ h).1 ho
    simp only [hε] at h ho'
    exact ⟨σ, φ, hφ, ⟨inferInstance, inferInstance, ψ, hψ, hψ0,
      funext fun x => (h x.1 x.2).symm⟩, ho'⟩

/-- **Diagrams without directions.** Two diagrams are plane isotopic as diagrams without directions
exactly if an ambient isotopy of the plane carries the graph of the first, with its over strands,
onto that of the second. -/
theorem unorientedPlaneIsotopic_iff {D D' : PlaneDiagram n} :
    D.UnorientedPlaneIsotopic D' ↔ ∃ ψ, IsAmbientIsotopy ψ ∧ ψ 1 '' graph D = graph D' ∧
      push (ψ 1) '' overStrands D = overStrands D' := by
  constructor
  · rintro ⟨ε, σ, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, ho⟩
    have h : ∀ i t, D' i t =
        D.mapDiffeo (ψ 1) (σ i) (PlaneDiagram.flipParam (ε (σ i)) (φ i t)) :=
      fun i t => (congrFun hψ1 (i, t)).symm
    refine ⟨ψ, ⟨hψ, hψ0⟩, ?_, ?_⟩
    · rw [image_graph]
      exact graph_eq hφ h
    · rw [image_overStrands]
      exact (overStrands_eq_iff hφ h).2 ho
  · rintro ⟨ψ, ⟨hψ, hψ0⟩, hg, ho⟩
    rw [image_graph] at hg
    rw [image_overStrands] at ho
    obtain ⟨σ, ε, φ, hφ, h⟩ := exists_reparam hg
    have ho' := (overStrands_eq_iff hφ h).1 ho
    refine ⟨fun j => ε (σ.symm j), σ, φ, hφ, ⟨inferInstance, inferInstance, ψ, hψ, hψ0,
      funext fun x => ?_⟩, fun i t => ?_⟩
    · rw [h]
      show ψ 1 (D (σ x.1) (PlaneDiagram.flipParam (ε (σ.symm (σ x.1))) (φ x.1 x.2))) = _
      rw [σ.symm_apply_apply]
      rfl
    · rw [ho']
      show _ ↔ D.IsOver (σ i) (PlaneDiagram.flipParam (ε (σ.symm (σ i))) (φ i t))
      rw [σ.symm_apply_apply]
      rfl

end Checks.DecoratedGraph
