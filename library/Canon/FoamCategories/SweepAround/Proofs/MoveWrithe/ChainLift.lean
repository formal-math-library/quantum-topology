/-
The lifts of segments and chains of a drawing: existence and where they meet.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.SegmentLift

/-!
# Paths in a link over chains of segments

A drawing has lifted segments, and the lift of a chain of segments is a path in the link over the
path of the chain.  Over extended arcs these paths are simple and disjoint, since at a crossing the
two lifts have different heights.  Over a short piece next to an end of a segment the link has one
point, so drawings that agree outside a disc of links that do have one lift there.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_isSegmentLift`: lifted segments exist.
* `FloerLinks.OnePigment.MoveWrithe.IsSegmentLift.chainLift_time`: the lifted chain on each
  segment.
* `FloerLinks.OnePigment.MoveWrithe.IsSegmentLift.injOn_chainLift`, `IsSegmentLift.chainLift_ne`:
  lifted
  extended arcs are simple and apart.
* `FloerLinks.OnePigment.MoveWrithe.segmentLift_eq_of_agree`: the lifts outside are one.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold
open FloerLinks.MovePlacement (EdgeChain)
open FloerLinks.SameLink (point overParam underParam overParam_mem underParam_mem point_eq_cases
  point_injective point_overParam)

namespace FloerLinks.OnePigment.MoveWrithe

variable {n : ℕ} {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {ε : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Every drawing has lifted segments.** -/
theorem exists_isSegmentLift (hD : Draws D L h) : ∃ γ, IsSegmentLift D L h γ := by
  obtain ⟨-, -, comp, u, hu, hjoin, hall, hover⟩ := hD
  refine ⟨fun e s => L (comp e) (u e s),
    ⟨fun e => (L.contMDiff (comp e)).continuous.comp_continuousOn (hu e).1,
      fun e s _ => mem_iUnion.2 ⟨comp e, u e s, rfl⟩, fun e s hs => (hu e).2.2 s hs, hjoin,
      fun x hx => ?_, fun c => hover c _ (Ioo_subset_Icc_self (overParam_mem c)) _
        (Ioo_subset_Icc_self (underParam_mem c)) (point_overParam c)⟩⟩
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨e, s, hs, he⟩ := hall i θ
  exact ⟨e, s, hs, he.symm⟩

/-- A parameter cut to the range of a segment of a chain is one of the segment. -/
theorem lo_add_mul_mem (C : EdgeChain D) {j : ℕ} (hj : j < C.length) (q : ℝ) :
    C.lo j + max 0 (min 1 q) * (C.hi j - C.lo j) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := C.lo_lt_hi hj
  have hq₀ : 0 ≤ max 0 (min 1 q) := le_max_left _ _
  have hq₁ : max 0 (min 1 q) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> nlinarith

namespace IsSegmentLift

variable (hg : IsSegmentLift D L h γ)
include hg

/-- A lifted chain is continuous. -/
theorem continuousOn_chainLift (C : EdgeChain D) :
    ContinuousOn (chainLift γ C) (Icc 0 1) := by
  unfold chainLift
  refine continuousOn_const.add (continuousOn_finsetSum _ fun j hj =>
    ((hg.continuousOn _).comp (Continuous.continuousOn (by fun_prop)) fun u _ =>
      lo_add_mul_mem C (Finset.mem_range.1 hj) _).sub continuousOn_const)

/-- On each segment the lifted chain is the lifted segment. -/
theorem chainLift_time (C : EdgeChain D) {j : ℕ} (hj : j < C.length) {τ : ℝ}
    (hτ : τ ∈ Icc (C.lo j) (C.hi j)) : chainLift γ C (C.time j τ) = γ (C.edge j) τ := by
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
  have hd := sub_pos.2 hlt
  set q := (τ - C.lo j) / (C.hi j - C.lo j) with hq
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.2 hτ.1) hd.le
  have hq₁ : q ≤ 1 := (div_le_one hd).2 (by linarith [hτ.2])
  have hqτ : C.lo j + q * (C.hi j - C.lo j) = τ := by
    rw [hq, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have hL : (C.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.length_pos.ne'
  have htime : C.time j τ * C.length = j + q := div_mul_cancel₀ _ hL
  let f : ℕ → EuclideanSpace ℝ (Fin 3) := fun i => γ (C.edge i) (C.lo i)
  have hterm : ∀ i ∈ Finset.range C.length,
      γ (C.edge i) (C.lo i + max 0 (min 1 (C.time j τ * C.length - i)) * (C.hi i - C.lo i)) -
          γ (C.edge i) (C.lo i) =
        (if i < j then f (i + 1) - f i else 0) + if i = j then γ (C.edge j) τ - f j else 0 := by
    intro i hi
    rw [htime]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h₁ : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have hnext : i + 1 < C.length := by omega
      obtain ⟨-, hhi, hlo⟩ := C.time_next hnext
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, add_sub_cancel, hhi,
        if_pos hij, if_neg hij.ne, add_zero]
      simp only [f, hlo, hg.join _ _ (C.next i hnext)]
    · rw [add_sub_cancel_left, min_eq_right hq₁, max_eq_right hq₀, hqτ, if_neg (lt_irrefl _),
        if_pos rfl, zero_add]
    · have h₁ : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      rw [max_eq_left (min_le_of_right_le (by linarith)), zero_mul, add_zero, sub_self,
        if_neg hij.asymm, if_neg hij.ne', add_zero]
  have hfilter : (Finset.range C.length).filter (fun i => i < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [chainLift, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hj), ← Finset.sum_filter, hfilter, Finset.sum_range_sub]
  simp only [f]
  abel

/-- A point of a lifted chain is one of a lifted segment. -/
theorem exists_chainLift_eq (C : EdgeChain D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ j < C.length, ∃ τ ∈ Icc (C.lo j) (C.hi j), τ ∈ Icc (0 : ℝ) 1 ∧ C.time j τ = u ∧
      chainLift γ C u = γ (C.edge j) τ := by
  obtain ⟨j, hj, τ, hτ, rfl⟩ := C.exists_time hu
  obtain ⟨h₀, -, h₂⟩ := C.lo_lt_hi hj
  exact ⟨j, hj, τ, hτ, ⟨h₀.trans hτ.1, hτ.2.trans h₂⟩, rfl, hg.chainLift_time C hj hτ⟩

/-- A lifted chain is in the link. -/
theorem chainLift_mem (C : EdgeChain D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    chainLift γ C u ∈ L.carrier := by
  obtain ⟨j, -, τ, -, hτ, -, he⟩ := hg.exists_chainLift_eq C hu
  exact he ▸ hg.mem _ _ hτ

/-- A lifted chain is over the path of the chain. -/
theorem planeProj_chainLift (C : EdgeChain D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    planeProj (chainLift γ C u) = h (C.path u) := by
  obtain ⟨j, hj, τ, hτ, hτ', rfl, he⟩ := hg.exists_chainLift_eq C hu
  rw [he, hg.proj _ _ hτ', C.path_time hj hτ]
  rfl

/-- Two lifted extended arcs meet only at one time of one arc. -/
theorem chainLift_cases {C C' : EdgeChain D} (hA : IsExtendedArc D U ε C)
    (hA' : IsExtendedArc D U ε C') (hcut : IsCut D ε) (hU : StrictConvex ℝ U)
    (hfit : FitsDisc D U m) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (he : chainLift γ C u = chainLift γ C' v) : C.edge 1 = C'.edge 1 ∧ (C = C' → u = v) := by
  obtain ⟨j, hj, τ, hτ, hτ', rfl, e⟩ := hg.exists_chainLift_eq C hu
  obtain ⟨l, hl, σ, hσ, hσ', rfl, e'⟩ := hg.exists_chainLift_eq C' hv
  rw [e, e'] at he
  have hp : point D (C.edge j) τ = point D (C'.edge l) σ :=
    h.injective (by rw [← hg.proj _ _ hτ', ← hg.proj _ _ hσ', he])
  rcases hA.runs_cases hA' hcut hU hfit hj hτ hl hσ hp with
    hsame | ⟨c, -, -, -, ⟨e₁, e₂, rfl, rfl⟩ | ⟨e₁, e₂, rfl, rfl⟩⟩
  · exact hsame
  · rw [e₁, e₂] at he
    exact absurd (congrArg (fun x => x 2) he.symm) (hg.over c).ne
  · rw [e₁, e₂] at he
    exact absurd (congrArg (fun x => x 2) he) (hg.over c).ne

/-- **A lifted extended arc is simple.** -/
theorem injOn_chainLift {C : EdgeChain D} (hA : IsExtendedArc D U ε C) (hcut : IsCut D ε)
    (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) : InjOn (chainLift γ C) (Icc 0 1) :=
  fun _ hu _ hv he => (hg.chainLift_cases hA hA hcut hU hfit hu hv he).2 rfl

/-- **Lifted extended arcs of two arcs are apart.** -/
theorem chainLift_ne {C C' : EdgeChain D} (hA : IsExtendedArc D U ε C)
    (hA' : IsExtendedArc D U ε C') (hcut : IsCut D ε) (hU : StrictConvex ℝ U)
    (hfit : FitsDisc D U m) (hne : C.edge 1 ≠ C'.edge 1) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : chainLift γ C u ≠ chainLift γ C' v := fun he =>
  hne (hg.chainLift_cases hA hA' hcut hU hfit hu hv he).1

/-- Over a piece of a segment next to an end the link has the lifted point alone. -/
theorem eq_of_proj_eq_outer (hcut : IsCut D ε) {e : Fin D.numEdges} {s : ℝ}
    (hs : s ∈ Ioc 0 ε ∨ s ∈ Ico (1 - ε) 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier)
    (hp : planeProj x = h (point D e s)) : x = γ e s := by
  obtain ⟨hε₀, hε₁, hfar⟩ := hcut
  have hs₀ : 0 < s ∧ s < 1 := by
    rcases hs with hs | hs
    exacts [⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], hs.2⟩]
  obtain ⟨f, r, hr, rfl⟩ := hg.cover x hx
  have hpt : point D f r = point D e s := h.injective ((hg.proj f r hr).symm.trans hp)
  rcases eq_or_ne f e with rfl | hne
  · rw [point_injective f hpt]
  rcases point_eq_cases hne hr ⟨hs₀.1.le, hs₀.2.le⟩ hpt with ⟨-, hend⟩ | ⟨c, hc⟩
  · rcases hend with rfl | rfl
    exacts [absurd hs₀.1 (lt_irrefl _), absurd hs₀.2 (lt_irrefl _)]
  · rcases hc with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      rcases hs with hs | hs <;>
      linarith [(hfar c).1.1, (hfar c).1.2, (hfar c).2.1, (hfar c).2.2, hs.1, hs.2]

end IsSegmentLift

/-- **The lifts outside are one**: of drawings that agree off a disc of links that agree over its
complement, over the short pieces of the segments there. -/
theorem segmentLift_eq_of_agree {n' : ℕ} {D' : DrawnDiagram}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ' : Fin D'.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsSegmentLift D L h γ) (hg' : IsSegmentLift D' L' h' γ') (hcut : IsCut D ε)
    (hEq : EqOn h h' (interior U)ᶜ)
    (hrest : ∀ x, planeProj x ∉ h '' U → (x ∈ L'.carrier ↔ x ∈ L.carrier))
    {e : Fin D.numEdges} {e' : Fin D'.numEdges} (htail : D'.tail e' = D.tail e)
    (hhead : D'.head e' = D.head e) {s : ℝ} (hs : s ∈ Ioc 0 ε ∨ s ∈ Ico (1 - ε) 1)
    (hout : point D e s ∉ U) : γ' e' s = γ e s := by
  have hs₀ : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with hs | hs
    exacts [⟨hs.1.le, by linarith [hs.2, hcut.2.1]⟩, ⟨by linarith [hs.1, hcut.2.1], hs.2.le⟩]
  have hp : planeProj (γ' e' s) = h (point D e s) := by
    rw [hg'.proj e' s hs₀, show point D' e' s = point D e s by rw [point, point, htail, hhead]]
    exact (hEq fun hi => hout (interior_subset hi)).symm
  refine hg.eq_of_proj_eq_outer hcut hs ((hrest _ ?_).1 (hg'.mem e' s hs₀)) hp
  rw [hp, h.injective.mem_set_image]
  exact hout

end FloerLinks.OnePigment.MoveWrithe

end
