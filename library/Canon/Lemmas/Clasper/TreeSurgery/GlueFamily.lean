/-
Curves moved by one isotopy inside a closed set and by another one outside it, and the
unfoldings with one more double point made in this way.
-/
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Clasper.VassilievBridge
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Two isotopies glued along curves

Let `U` be a closed set and let `A`, `B` be supported isotopies, `B` supported in `U`, both
stationary near the allowed frontier points of `U`.  On the allowed points the map which is the
end of `B` in `U` and the end of `A` outside is a local diffeomorphism; it is not injective, and
where a point outside meets a point inside, curves carried by it cross.  Followed outside by one
more isotopy that separates such a crossing it turns an unfolding into an unfolding with one more
double point.

## Main results

* `Clasper.TreeSurgery.Gluing.curveHomotopic`: the carried curves are homotopic to the curves.
* `Clasper.TreeSurgery.Gluing.isUnfolding`: one more double point.
* `Clasper.TreeSurgery.Gluing.isStatic_family`: where the new family moves.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c k : ℕ}

/-- Curve systems which agree near a parameter have the same velocity there. -/
theorem velocity_congr {S S' : CurveParam a c → M} {x : CurveParam a c} (h : S =ᶠ[𝓝 x] S') :
    velocity I S x = velocity I S' x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · have hc : Continuous fun t : Icc (0 : ℝ) 1 => (Sum.inl (i, t) : CurveParam a c) := by fun_prop
    have h' : (fun t => S (Sum.inl (i, t))) =ᶠ[𝓝 t] fun t => S' (Sum.inl (i, t)) :=
      hc.continuousAt.eventually h
    rw [velocity_inl, velocity_inl, h'.mfderiv_eq]
    rfl
  · have hc : Continuous fun s : ℝ => (Sum.inr (j, s) : CurveParam a c) := by fun_prop
    have h' : (fun s => S (Sum.inr (j, s))) =ᶠ[𝓝 s] fun s => S' (Sum.inr (j, s)) :=
      hc.continuousAt.eventually h
    rw [velocity_inr, velocity_inr, h'.mfderiv_eq]
    rfl

namespace TreeSurgery

/-- A family of curve systems moves only inside a closed set that misses `R`. -/
def IsStatic (F : (Fin k → ℝ) → CurveParam a c → M) (R : Set M) : Prop :=
  ∃ D : Set M, IsClosed D ∧ Disjoint D R ∧ ∀ u x, F u x ≠ F 0 x → F u x ∈ D ∧ F 0 x ∈ D

variable (I M) in
/-- Two supported isotopies, the second inside a closed set `U`, with the set of allowed points
on which they are to be glued along the frontier of `U`, and a closed set `R` containing `U` and
both supports. -/
structure Gluing where
  /-- The closed set in which the second isotopy acts. -/
  U : Set M
  /-- The closed set outside of which nothing happens. -/
  R : Set M
  /-- The allowed points. -/
  Ω : Set M
  /-- The isotopy which acts outside `U`. -/
  A : SupportedIsotopy I M
  /-- The isotopy which acts in `U`. -/
  B : SupportedIsotopy I M
  isClosed_U : IsClosed U
  isClosed_R : IsClosed R
  U_subset : U ⊆ R
  support_A_subset : A.support ⊆ R
  support_B_subset : B.support ⊆ U
  frontier_notMem : ∀ p ∈ Ω, p ∈ frontier U → p ∉ A.support ∧ p ∉ B.support

namespace Gluing

variable (d : Gluing I M)

open Classical in
/-- The glued map: `B` in `U`, and outside `A` followed by `ρ` at the time `w`. -/
def map (ρ : SupportedIsotopy I M) (t w : ℝ) (p : M) : M :=
  if p ∈ d.U then d.B.toFun t p else ρ.toFun w (d.A.toFun t p)

/-- In `U` the glued map is the second isotopy. -/
theorem map_of_mem (ρ : SupportedIsotopy I M) (t w : ℝ) {p : M} (hp : p ∈ d.U) :
    d.map ρ t w p = d.B.toFun t p := if_pos hp

/-- Outside `U` the glued map is the first isotopy followed by the separation. -/
theorem map_of_notMem_U (ρ : SupportedIsotopy I M) (t w : ℝ) {p : M} (hp : p ∉ d.U) :
    d.map ρ t w p = ρ.toFun w (d.A.toFun t p) := if_neg hp

/-- Outside `R` the glued map is the identity, if the separating isotopy is supported in `R`. -/
theorem map_of_notMem {ρ : SupportedIsotopy I M} (hρ : ρ.support ⊆ d.R) (t w : ℝ) {p : M}
    (hp : p ∉ d.R) : d.map ρ t w p = p := by
  rw [map, if_neg fun h => hp (d.U_subset h), d.A.fixed t p fun h => hp (d.support_A_subset h),
    ρ.fixed w p fun h => hp (hρ h)]

/-- Near an allowed point the glued map is one of the two isotopies, for all times at once. -/
theorem eventually_map [T2Space M] {ρ : SupportedIsotopy I M}
    (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support) {p : M} (hp : p ∈ d.Ω) :
    (p ∈ d.U ∧ ∀ᶠ q in 𝓝 p, ∀ t w, d.map ρ t w q = d.B.toFun t q) ∨
      (p ∉ d.U ∧ ∀ᶠ q in 𝓝 p, ∀ t w, d.map ρ t w q = ρ.toFun w (d.A.toFun t q)) := by
  classical
  by_cases hU : p ∈ d.U
  · refine Or.inl ⟨hU, ?_⟩
    by_cases hi : p ∈ interior d.U
    · filter_upwards [isOpen_interior.mem_nhds hi] with q hq t w
      rw [map, if_pos (interior_subset hq)]
    · have hf : p ∈ frontier d.U := ⟨subset_closure hU, hi⟩
      obtain ⟨hA, hB⟩ := d.frontier_notMem p hp hf
      filter_upwards [d.A.isCompact_support.isClosed.isOpen_compl.mem_nhds hA,
        d.B.isCompact_support.isClosed.isOpen_compl.mem_nhds hB,
        ρ.isCompact_support.isClosed.isOpen_compl.mem_nhds (hρ p hp hf)] with q h1 h2 h3 t w
      rw [map, d.A.fixed t q h1, d.B.fixed t q h2, ρ.fixed w q h3, ite_self]
  · refine Or.inr ⟨hU, ?_⟩
    filter_upwards [d.isClosed_U.isOpen_compl.mem_nhds hU] with q hq t w
    exact if_neg hq

/-- The glued map is smooth in the times and the allowed point together. -/
theorem contMDiffAt_map [T2Space M] {ρ : SupportedIsotopy I M}
    (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support) (t w : ℝ) {p : M} (hp : p ∈ d.Ω) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞
      (fun q : ℝ × ℝ × M => d.map ρ q.1 q.2.1 q.2.2) (t, w, p) := by
  have hev : Tendsto (fun q : ℝ × ℝ × M => q.2.2) (𝓝 (t, w, p)) (𝓝 p) :=
    (continuous_snd.comp continuous_snd).continuousAt
  rcases d.eventually_map hρ hp with ⟨-, h⟩ | ⟨-, h⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞
        fun q : ℝ × ℝ × M => d.B.toFun q.1 q.2.2 :=
      d.B.contMDiff_toFun.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
    exact h1.contMDiffAt.congr_of_eventuallyEq ((hev.eventually h).mono fun q hq => hq _ _)
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞
        fun q : ℝ × ℝ × M => ρ.toFun q.2.1 (d.A.toFun q.1 q.2.2) :=
      ρ.contMDiff_toFun.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        (d.A.contMDiff_toFun.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
    exact h1.contMDiffAt.congr_of_eventuallyEq ((hev.eventually h).mono fun q hq => hq _ _)

/-- At an allowed point the glued map preserves orientation. -/
theorem preservesAt_map [T2Space M] [IsManifold I 1 M] [FiniteDimensional ℝ E]
    (o : Manifold.Orientation I M) {ρ : SupportedIsotopy I M}
    (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support) (t w : ℝ) {p : M} (hp : p ∈ d.Ω) :
    o.PreservesAt o (d.map ρ t w) p := by
  rcases d.eventually_map hρ hp with ⟨-, h⟩ | ⟨-, h⟩
  · exact (d.B.preservesAt o t p).congr_of_eventuallyEq (h.mono fun q hq => (hq t w).symm)
  · exact (Manifold.Orientation.PreservesAt.comp (ρ.preservesAt o w _) (d.A.preservesAt o t p)
      ((ρ.contMDiff w).mdifferentiableAt (by simp))
      ((d.A.contMDiff t).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (h.mono fun q hq => (hq t w).symm)

/-- The glued map fixes the boundary and is the identity near its allowed points. -/
theorem map_eventuallyEq_id [T2Space M] {ρ : SupportedIsotopy I M}
    (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support) (t w : ℝ) {p : M} (hp : p ∈ d.Ω)
    (hb : p ∈ I.boundary M) : d.map ρ t w =ᶠ[𝓝 p] id := by
  rcases d.eventually_map hρ hp with ⟨-, h⟩ | ⟨-, h⟩
  · exact EventuallyEq.trans (h.mono fun q hq => hq t w) (d.B.eventuallyEq_id t hb)
  · refine EventuallyEq.trans (h.mono fun q hq => hq t w) ?_
    filter_upwards [d.A.eventuallyEq_id t hb, ρ.eventuallyEq_id w hb] with q h1 h2
    simp only [id] at h1 h2
    rw [h1, h2]
    rfl

/-- **Allowed curves carried by the glued map are homotopic to the curves.** -/
theorem curveHomotopic [T2Space M] {S : CurveParam a c → M} (hS : Continuous S)
    (hsame : ∀ x y, SameParam x y → S x = S y)
    (hb : ∀ i : Fin a, S (Sum.inl (i, 0)) ∈ I.boundary M ∧ S (Sum.inl (i, 1)) ∈ I.boundary M)
    {ρ : SupportedIsotopy I M} (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support)
    (hΩ : ∀ x, S x ∈ d.Ω) : CurveHomotopic S (d.map ρ 1 0 ∘ S) := by
  refine ⟨fun t x => d.map ρ t 0 (S x), ?_, ?_, rfl, fun t i =>
    ⟨(d.map_eventuallyEq_id hρ t 0 (hΩ _) (hb i).1).self_of_nhds,
      (d.map_eventuallyEq_id hρ t 0 (hΩ _) (hb i).2).self_of_nhds⟩, fun t x y h => ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 := (d.contMDiffAt_map hρ q.1 0 (hΩ q.2)).continuousAt
    exact ContinuousAt.comp_of_eq (g := fun r : ℝ × ℝ × M => d.map ρ r.1 r.2.1 r.2.2)
      (f := fun r : ℝ × CurveParam a c => (r.1, (0 : ℝ), S r.2)) h1
      (continuous_fst.prodMk (continuous_const.prodMk (hS.comp continuous_snd))).continuousAt rfl
  · funext x
    simp only [map, d.B.map_zero, d.A.map_zero, ρ.map_zero, ite_self]
  · exact congrArg _ (hsame x y h)

section Unfolding

variable [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {F : (Fin k → ℝ) → CurveParam a c → M} {A₀ B₀ : Fin k → CurveParam a c}

omit d in
/-- The double points of a static unfolding lie in the set in which it moves. -/
theorem doublePoint_mem [T2Space M] (hF : Link.vassilievFiltration.IsUnfolding o F A₀ B₀)
    {D : Set M} (hD : IsClosed D) (hmove : ∀ u x, F u x ≠ F 0 x → F u x ∈ D ∧ F 0 x ∈ D)
    {u : Fin k → ℝ} {l : Fin k} (hl : u l = 0) : F u (A₀ l) ∈ D := by
  by_contra hA
  obtain ⟨-, -, -, hinj, hframe⟩ := hF.2.2 u
  have hAB : F u (B₀ l) = F u (A₀ l) :=
    (hinj _ _).2 (Or.inr ⟨l, hl, Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩)
  have hzero : ∀ x, F u x ∉ D → drift I F u l x = 0 := by
    intro x hx
    have hc : Continuous fun s => F (update u l s) x := by
      have hF' : Continuous fun p : (Fin k → ℝ) × CurveParam a c => F p.1 p.2 :=
        continuous_prod_curveParam (fun i => (hF.1 i).continuous) fun j => (hF.2.1 j).continuous
      exact hF'.comp (((contDiff_update (𝕜 := ℝ) 0 u l).continuous).prodMk continuous_const)
    have hev : (fun s => F (update u l s) x) =ᶠ[𝓝 (u l)] fun _ => F 0 x := by
      have : (fun s => F (update u l s) x) ⁻¹' Dᶜ ∈ 𝓝 (u l) :=
        hc.continuousAt.preimage_mem_nhds (hD.isOpen_compl.mem_nhds (by rwa [update_eq_self]))
      filter_upwards [this] with s hs
      by_contra hne
      exact hs (hmove _ _ hne).1
    have h0 : mfderiv 𝓘(ℝ, ℝ) I (fun s => F (update u l s) x) (u l) = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h0
  have h := (hframe l hl).linearIndependent.ne_zero 2
  apply h
  show drift I F u l (A₀ l) - drift I F u l (B₀ l) = 0
  rw [hzero _ hA, hzero _ (hAB ▸ hA), sub_zero]

omit [IsManifold I 1 M] [TopologicalSpace M] d in
/-- In a static family the side of a marked parameter, and of the parameters standing for the same
point, does not change. -/
theorem mem_iff_of_sameParam {D R U : Set M} (hD : Disjoint D R)
    (hmove : ∀ u x, F u x ≠ F 0 x → F u x ∈ D ∧ F 0 x ∈ D) (hUR : U ⊆ R) {v : Fin k → ℝ}
    {Q : CurveParam a c → CurveParam a c → Prop}
    (hinj : ∀ x y, F v x = F v y ↔ SameParam x y ∨ Q x y) {x z : CurveParam a c}
    (h : SameParam x z) : F v x ∈ U ↔ F 0 z ∈ U := by
  rw [(hinj _ _).2 (Or.inl h)]
  constructor <;> intro hz
  · rwa [← by_contra fun hne => disjoint_left.1 hD (hmove v z hne).1 (hUR hz)]
  · rwa [by_contra fun hne => disjoint_left.1 hD (hmove v z hne).2 (hUR hz)]

/-- The family made from an unfolding by the glued map, with the separation as one more
parameter. -/
def family (ρ : SupportedIsotopy I M) (F : (Fin k → ℝ) → CurveParam a c → M)
    (u : Fin (k + 1) → ℝ) : CurveParam a c → M :=
  d.map ρ 1 (u (Fin.last k)) ∘ F (Fin.init u)

omit [IsManifold I 1 M] in
/-- The new family moves only where the old one moves and where the separation acts. -/
theorem isStatic_family {ρ : SupportedIsotopy I M} (hρ : ρ.support ⊆ d.R) {D : Set M}
    (hD : Disjoint D d.R) (hmove : ∀ u x, F u x ≠ F 0 x → F u x ∈ D ∧ F 0 x ∈ D)
    (u : Fin (k + 1) → ℝ) (x : CurveParam a c) (h : d.family ρ F u x ≠ d.family ρ F 0 x) :
    d.family ρ F u x ∈ D ∪ ρ.support ∧ d.family ρ F 0 x ∈ D ∪ ρ.support := by
  classical
  have h00 : Fin.init (0 : Fin (k + 1) → ℝ) = 0 := rfl
  simp only [family, comp_apply, h00, Pi.zero_apply] at h ⊢
  by_cases he : F (Fin.init u) x = F 0 x
  · rw [he] at h ⊢
    by_cases hU : F 0 x ∈ d.U
    · simp only [map, if_pos hU, ne_eq, not_true_eq_false] at h
    · simp only [map, if_neg hU, ρ.map_zero] at h ⊢
      have hs : d.A.toFun 1 (F 0 x) ∈ ρ.support := (by_contra fun hn => h (ρ.fixed _ _ hn))
      exact ⟨Or.inr (ρ.mapsTo_support _ hs), Or.inr hs⟩
  · obtain ⟨h1, h2⟩ := hmove _ _ he
    rw [d.map_of_notMem hρ _ _ (disjoint_left.1 hD h1),
      d.map_of_notMem hρ _ _ (disjoint_left.1 hD h2)]
    exact ⟨Or.inl h1, Or.inl h2⟩

/-- **One more double point.**  Let the static unfolding `F` lie in the allowed points and let a
point outside `U` meet a point in `U` under the glued map only at one pair of parameters, and
there only at the time `0` of the separation, in a positive frame.  Then the glued family is an
unfolding with that pair as its last double point. -/
theorem isUnfolding [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E]
    (hF : Link.vassilievFiltration.IsUnfolding o F A₀ B₀) {D : Set M} (hDc : IsClosed D)
    (hD : Disjoint D d.R) (hmove : ∀ u x, F u x ≠ F 0 x → F u x ∈ D ∧ F 0 x ∈ D)
    (hΩ : ∀ u x, F u x ∈ d.Ω) {ρ : SupportedIsotopy I M} (hρR : ρ.support ⊆ d.R)
    (hρ : ∀ p ∈ d.Ω, p ∈ frontier d.U → p ∉ ρ.support)
    {x₀ y₀ : CurveParam a c} (hx₀ : F 0 x₀ ∉ d.U) (hy₀ : F 0 y₀ ∈ d.U)
    (hmeet : ∀ (w : ℝ) (x y : CurveParam a c), F 0 x ∉ d.U → F 0 y ∈ d.U →
      (ρ.toFun w (d.A.toFun 1 (F 0 x)) = d.B.toFun 1 (F 0 y) ↔
        w = 0 ∧ SameParam x x₀ ∧ SameParam y y₀))
    (hframe : IsPositiveFrame o (d.B.toFun 1 (F 0 y₀))
      ![velocity I (d.A.toFun 1 ∘ F 0) x₀, velocity I (d.B.toFun 1 ∘ F 0) y₀,
        mfderiv 𝓘(ℝ, ℝ) I (fun w => ρ.toFun w (d.A.toFun 1 (F 0 x₀))) 0 (1 : ℝ)]) :
    Link.vassilievFiltration.IsUnfolding o (d.family ρ F)
      (Fin.snoc (α := fun _ => CurveParam a c) A₀ x₀)
      (Fin.snoc (α := fun _ => CurveParam a c) B₀ y₀) := by
  classical
  have hcont : Continuous fun p : (Fin k → ℝ) × CurveParam a c => F p.1 p.2 :=
    continuous_prod_curveParam (fun i => (hF.1 i).continuous) fun j => (hF.2.1 j).continuous
  have hinit : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      fun u : Fin (k + 1) → ℝ => Fin.init u :=
    (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ _).contMDiff
  have hlast : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, ℝ) ∞
      fun u : Fin (k + 1) → ℝ => u (Fin.last k) := (contDiff_apply ℝ ℝ _).contMDiff
  -- the meeting of an inside and an outside point of any member
  have hcross : ∀ (u : Fin k → ℝ) (w : ℝ) (x y : CurveParam a c), F u x ∉ d.U → F u y ∈ d.U →
      (ρ.toFun w (d.A.toFun 1 (F u x)) = d.B.toFun 1 (F u y) ↔
        w = 0 ∧ SameParam x x₀ ∧ SameParam y y₀) := by
    intro u w x y hx hy
    have hyR : F u y = F 0 y :=
      by_contra fun h => disjoint_left.1 hD (hmove u y h).1 (d.U_subset hy)
    have key : ∀ z, F u z ∉ d.U → F 0 z ∉ d.U := fun z hz h0 => by
      have hz' : F u z = F 0 z :=
        by_contra fun h => disjoint_left.1 hD (hmove u z h).2 (d.U_subset h0)
      exact hz (hz'.symm ▸ h0)
    rw [hyR] at hy ⊢
    constructor
    · intro h
      have hBU : d.B.toFun 1 (F 0 y) ∈ d.U := by
        by_cases hs : F 0 y ∈ d.B.support
        · exact d.support_B_subset (d.B.mapsTo_support 1 hs)
        · rwa [d.B.fixed 1 _ hs]
      have hxR : F u x ∈ d.R := by
        by_contra hn
        rw [d.A.fixed 1 _ fun hh => hn (d.support_A_subset hh),
          ρ.fixed w _ fun hh => hn (hρR hh)] at h
        exact hx (h ▸ hBU)
      have hxe : F u x = F 0 x :=
        by_contra fun hne => disjoint_left.1 hD (hmove u x hne).1 hxR
      rw [hxe] at hx h
      exact (hmeet w x y hx hy).1 h
    · rintro ⟨hω, hxx, hyy⟩
      have h := (hmeet w x y (key x hx) hy).2 ⟨hω, hxx, hyy⟩
      have hxR : F 0 x ∈ d.R := by
        by_contra hn
        rw [d.A.fixed 1 _ fun hh => hn (d.support_A_subset hh),
          ρ.fixed w _ fun hh => hn (hρR hh)] at h
        have hBU : d.B.toFun 1 (F 0 y) ∈ d.U := by
          by_cases hs : F 0 y ∈ d.B.support
          · exact d.support_B_subset (d.B.mapsTo_support 1 hs)
          · rwa [d.B.fixed 1 _ hs]
        exact key x hx (h ▸ hBU)
      rwa [by_contra fun hne => disjoint_left.1 hD (hmove u x hne).2 hxR]
  have hfam : ∀ (u : Fin (k + 1) → ℝ) x, d.family ρ F u x =
      d.map ρ 1 (u (Fin.last k)) (F (Fin.init u) x) := fun _ _ => rfl
  have hmap : ∀ w p, p ∈ d.Ω →
      ContMDiffAt I I ∞ (d.map ρ 1 w) p := fun w p hp =>
    (d.contMDiffAt_map hρ 1 w hp).comp p
      (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))
  refine ⟨fun i q => ?_, fun j q => ?_, fun u => ?_⟩
  · exact ContMDiffAt.comp q
      (g := fun r : ℝ × ℝ × M => d.map ρ r.1 r.2.1 r.2.2) (d.contMDiffAt_map hρ 1 _ (hΩ _ _))
      (contMDiffAt_const.prodMk ((hlast.comp contMDiff_fst q).prodMk
        (((hF.1 i).comp ((hinit.comp contMDiff_fst).prodMk contMDiff_snd)) q)))
  · exact ContMDiffAt.comp q
      (g := fun r : ℝ × ℝ × M => d.map ρ r.1 r.2.1 r.2.2) (d.contMDiffAt_map hρ 1 _ (hΩ _ _))
      (contMDiffAt_const.prodMk ((hlast.comp contMDiff_fst q).prodMk
        (((hF.2.1 j).comp ((hinit.comp contMDiff_fst).prodMk contMDiff_snd)) q)))
  set w := u (Fin.last k) with hω
  set v := Fin.init u with hv
  obtain ⟨hvel, hproper, hends, hinj, hfr⟩ := hF.2.2 v
  have ha : ∀ i, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => F v (Sum.inl (i, t)) :=
    fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => F v (Sum.inr (j, s)) :=
    fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun x h => ?_, ⟨fun i t => ?_, fun i t ht => ?_, fun j s => ?_⟩, fun i => ?_,
    fun x y => ?_, fun l hl => ?_⟩
  · change velocity I (d.map ρ 1 w ∘ F v) x = 0 at h
    rw [velocity_comp x rfl ((hmap w _ (hΩ v x)).mdifferentiableAt (by simp))
      (fun i t => (ha i).mdifferentiableAt (by simp))
      (fun j s => (hc j).mdifferentiableAt (by simp))] at h
    obtain ⟨e, he, -⟩ := d.preservesAt_map o hρ 1 w (hΩ v x)
    exact hvel x (e.injective ((he _).trans (h.trans (map_zero e).symm)))
  · have hpi := hproper.1 i t
    rw [hfam, ← hpi]
    refine ⟨fun h => by_contra fun hb => ?_, fun h => ?_⟩
    · obtain ⟨e, he, -⟩ := d.preservesAt_map o hρ 1 w (hΩ v (Sum.inl (i, t)))
      exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
        ⟨((hmap w _ (hΩ v _)).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
          (funext he ▸ e.surjective) (show F v (Sum.inl (i, t)) ∈ I.interior M by
            rwa [← ModelWithCorners.compl_boundary]), h⟩
    · rwa [(d.map_eventuallyEq_id hρ 1 w (hΩ v _) h).self_of_nhds]
  · obtain ⟨f, hf, hf0, hfd⟩ := hproper.2.1 i t ht
    refine ⟨f, hf, hf0, ?_⟩
    have hev : (fun s => f (d.family ρ F u (Sum.inl (i, s)))) =ᶠ[𝓝 t]
        fun s => f (F v (Sum.inl (i, s))) := by
      filter_upwards [(ha i).continuous.continuousAt.eventually
        (d.map_eventuallyEq_id hρ 1 w (hΩ v _) ((hproper.1 i t).2 ht))] with s hs
      exact congrArg f hs
    rw [hev.mfderiv_eq]
    exact hfd
  · have hpi := hproper.2.2 j s
    obtain ⟨e, he, -⟩ := d.preservesAt_map o hρ 1 w (hΩ v (Sum.inr (j, s)))
    exact ((hmap w _ (hΩ v _)).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (funext he ▸ e.surjective) hpi
  · have hfix : ∀ (w : Fin (k + 1) → ℝ) (t : Icc (0 : ℝ) 1), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
        d.family ρ F w (Sum.inl (i, t)) = F (Fin.init w) (Sum.inl (i, t)) := fun w t ht =>
      (d.map_eventuallyEq_id hρ 1 _ (hΩ _ _)
        (((hF.2.2 _).2.1.1 i t).2 ht)).self_of_nhds
    rw [hfix u _ (Or.inl rfl), hfix u _ (Or.inr rfl), hfix 0 _ (Or.inl rfl),
      hfix 0 _ (Or.inr rfl)]
    exact hends i
  · rw [hfam, hfam, ← hv, ← hω]
    by_cases hxU : F v x ∈ d.U <;> by_cases hyU : F v y ∈ d.U
    · simp only [d.map_of_mem _ _ _ hxU, d.map_of_mem _ _ _ hyU,
          (LeftInverse.injective (d.B.left_inv 1)).eq_iff,
        hinj x y]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨l, hl, h⟩
        exact ⟨l.castSucc, hl, by simpa using h⟩
      · rintro ⟨l, hl, h⟩
        induction l using Fin.lastCases with
        | last =>
          exfalso
          simp only [Fin.snoc_last] at h
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩
          · exact hx₀ ((mem_iff_of_sameParam hD hmove d.U_subset hinj h1).1 hxU)
          · exact hx₀ ((mem_iff_of_sameParam hD hmove d.U_subset hinj h1).1 hyU)
        | cast l => exact ⟨l, hl, by simpa using h⟩
    · simp only [d.map_of_mem _ _ _ hxU, d.map_of_notMem_U _ _ _ hyU, eq_comm (a := d.B.toFun 1 _),
          hcross v _ y x hyU hxU]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Or.inr ⟨Fin.last k, h1, Or.inr ⟨by simpa using h3, by simpa using h2⟩⟩
      · rintro (h | ⟨l, hl, h⟩)
        · exact absurd (((hinj x y).2 (Or.inl h)) ▸ hxU) hyU
        · induction l using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last] at h
            rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
            · exact absurd hxU fun hh => hx₀ ((mem_iff_of_sameParam hD hmove d.U_subset hinj
                  h1).1 hh)
            · exact ⟨hl, h2, h1⟩
          | cast l =>
            refine absurd ?_ hyU
            have e : F v x = F v y := (hinj x y).2 (Or.inr ⟨l, hl, by simpa using h⟩)
            exact e ▸ hxU
    · simp only [d.map_of_notMem_U _ _ _ hxU, d.map_of_mem _ _ _ hyU, hcross v _ x y hxU hyU]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Or.inr ⟨Fin.last k, h1, Or.inl ⟨by simpa using h2, by simpa using h3⟩⟩
      · rintro (h | ⟨l, hl, h⟩)
        · exact absurd (((hinj x y).2 (Or.inl h)).symm ▸ hyU) hxU
        · induction l using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last] at h
            rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩
            · exact ⟨hl, h1, h2⟩
            · exact absurd hyU fun hh => hx₀ ((mem_iff_of_sameParam hD hmove d.U_subset hinj
                  h2).1 hh)
          | cast l =>
            refine absurd ?_ hxU
            have e : F v x = F v y := (hinj x y).2 (Or.inr ⟨l, hl, by simpa using h⟩)
            exact e.symm ▸ hyU
    · simp only [d.map_of_notMem_U _ _ _ hxU, d.map_of_notMem_U _ _ _ hyU,
          (LeftInverse.injective (ρ.left_inv _)).eq_iff,
        (LeftInverse.injective (d.A.left_inv 1)).eq_iff, hinj x y]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨l, hl, h⟩
        exact ⟨l.castSucc, hl, by simpa using h⟩
      · rintro ⟨l, hl, h⟩
        induction l using Fin.lastCases with
        | last =>
          exfalso
          simp only [Fin.snoc_last] at h
          rcases h with ⟨-, h1⟩ | ⟨h1, -⟩
          · exact hyU ((mem_iff_of_sameParam hD hmove d.U_subset hinj h1).2 hy₀)
          · exact hxU ((mem_iff_of_sameParam hD hmove d.U_subset hinj h1).2 hy₀)
        | cast l => exact ⟨l, hl, by simpa using h⟩
  · have hmd : ∀ x, MDifferentiableAt I I (d.map ρ 1 w) (F v x) := fun x =>
      (hmap w _ (hΩ v x)).mdifferentiableAt (by simp)
    induction l using Fin.lastCases with
    | cast l =>
      have hl' : v l = 0 := hl
      have hp : F v (A₀ l) ∉ d.R := disjoint_left.1 hD (doublePoint_mem hF hDc hmove hl')
      have hAB : F v (B₀ l) = F v (A₀ l) :=
        (hinj _ _).2 (Or.inr ⟨l, hl', Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩)
      have hid : ∀ w', d.map ρ 1 w' =ᶠ[𝓝 (F v (A₀ l))] id := fun w' =>
        eventually_of_mem (d.isClosed_R.isOpen_compl.mem_nhds hp)
          fun q hq => d.map_of_notMem hρR 1 w' hq
      have hv1 : ∀ x, F v x = F v (A₀ l) →
          velocity I (d.family ρ F u) x = velocity I (F v) x := by
        intro x hx
        refine velocity_congr ?_
        have hcx : ContinuousAt (F v) x :=
          (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt
        filter_upwards [hcx.eventually (hx.symm ▸ hid w)] with q hq
        exact hq
      have hd1 : ∀ x, F v x = F v (A₀ l) →
          drift I (d.family ρ F) u l.castSucc x = drift I F v l x := by
        intro x hx
        have hupd : ∀ s, Fin.init (update u l.castSucc s) = update v l s :=
          fun s => Fin.init_update_castSucc u l s
        have hlast' : ∀ s, update u l.castSucc s (Fin.last k) = w := fun s =>
          update_of_ne (Fin.castSucc_lt_last l).ne' _ _
        have hsx : ContinuousAt (fun s => F (update v l s) x) (u l.castSucc) :=
          (hcont.comp (((contDiff_update (𝕜 := ℝ) 0 v l).continuous).prodMk
              continuous_const)).continuousAt
        have e : F (update v l (u l.castSucc)) x = F v x := by
          rw [show u l.castSucc = v l from rfl, update_eq_self]
        have hev : (fun s => d.family ρ F (update u l.castSucc s) x) =ᶠ[𝓝 (u l.castSucc)]
            fun s => F (update v l s) x := by
          filter_upwards [hsx.eventually ((e.trans hx).symm ▸ hid w)] with s hs
          rw [hfam, hupd, hlast']
          exact hs
        show mfderiv 𝓘(ℝ, ℝ) I (fun s => d.family ρ F (update u l.castSucc s) x)
          (u l.castSucc) (1 : ℝ) = _
        rw [hev.mfderiv_eq]
        rfl
      simp only [Fin.snoc_castSucc]
      rw [hfam, ← hv, ← hω, (hid w).self_of_nhds, hv1 _ rfl, hv1 _ hAB, hd1 _ rfl, hd1 _ hAB]
      exact hfr l hl'
    | last =>
      have hω0 : w = 0 := hl
      have hstill : ∀ x, F 0 x ∈ d.R → F v =ᶠ[𝓝 x] F 0 := by
        intro x hx
        have hcx : ContinuousAt (F 0) x :=
          (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt
        filter_upwards [hcx.preimage_mem_nhds
          (hDc.isOpen_compl.mem_nhds fun h => disjoint_left.1 hD h hx)] with q hq
        by_contra h
        exact hq (hmove v q h).2
      have hx₀R : F 0 x₀ ∈ d.R := by
        by_contra hn
        have h1 := (hmeet 0 x₀ y₀ hx₀ hy₀).2 ⟨rfl, SameParam.refl _, SameParam.refl _⟩
        rw [ρ.map_zero, d.A.fixed 1 _ fun h => hn (d.support_A_subset h)] at h1
        refine hx₀ (h1 ▸ ?_)
        by_cases hs : F 0 y₀ ∈ d.B.support
        · exact d.support_B_subset (d.B.mapsTo_support 1 hs)
        · rwa [d.B.fixed 1 _ hs]
      have ey : F v y₀ = F 0 y₀ := (hstill _ (d.U_subset hy₀)).self_of_nhds
      have ex : F v x₀ = F 0 x₀ := (hstill _ hx₀R).self_of_nhds
      have hc0 : ∀ x, ContinuousAt (F 0) x := fun x =>
        (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt
      have vy : velocity I (d.family ρ F u) y₀ = velocity I (d.B.toFun 1 ∘ F 0) y₀ := by
        refine velocity_congr ?_
        rcases d.eventually_map hρ (hΩ 0 y₀) with ⟨-, h⟩ | ⟨h, -⟩
        · filter_upwards [(hc0 y₀).eventually h, hstill _ (d.U_subset hy₀)] with q hq hq'
          rw [hfam, ← hv, hq', hq]
          rfl
        · exact absurd hy₀ h
      have vx : velocity I (d.family ρ F u) x₀ = velocity I (d.A.toFun 1 ∘ F 0) x₀ := by
        refine velocity_congr ?_
        rcases d.eventually_map hρ (hΩ 0 x₀) with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hx₀
        · filter_upwards [(hc0 x₀).eventually h, hstill _ hx₀R] with q hq hq'
          rw [hfam, ← hv, ← hω, hq', hq, hω0, ρ.map_zero]
          rfl
      have hupd : ∀ s, d.family ρ F (update u (Fin.last k) s) =
          d.map ρ 1 s ∘ F v := fun s => by
        rw [family, update_self, Fin.init_update_last]
      have dx : drift I (d.family ρ F) u (Fin.last k) x₀ =
          mfderiv 𝓘(ℝ, ℝ) I (fun w => ρ.toFun w (d.A.toFun 1 (F 0 x₀))) 0 (1 : ℝ) := by
        have e : (fun s => d.family ρ F (update u (Fin.last k) s) x₀) =
            fun s => ρ.toFun s (d.A.toFun 1 (F 0 x₀)) := funext fun s => by
          rw [hupd, comp_apply, ex, d.map_of_notMem_U _ _ _ hx₀]
        rw [drift, e, ← hω, hω0]
        rfl
      have dy : drift I (d.family ρ F) u (Fin.last k) y₀ = 0 := by
        have e : (fun s => d.family ρ F (update u (Fin.last k) s) y₀) =
            fun _ => d.B.toFun 1 (F 0 y₀) := funext fun s => by
          rw [hupd, comp_apply, ey, d.map_of_mem _ _ _ hy₀]
        rw [drift, e, mfderiv_const]
        rfl
      have hpt : d.family ρ F u x₀ = d.B.toFun 1 (F 0 y₀) := by
        have h1 := (hmeet 0 x₀ y₀ hx₀ hy₀).2 ⟨rfl, SameParam.refl _, SameParam.refl _⟩
        simp only [hfam, ← hv, ← hω, hω0, ex, d.map_of_notMem_U _ _ _ hx₀]
        exact h1
      simp only [Fin.snoc_last]
      rw [hpt, vx, vy, dx, dy]
      convert hframe using 4
      exact congrArg (fun z : E => ![z]) (@sub_zero E _ _)

end Unfolding

end Gluing

end TreeSurgery

end Clasper
