/-
Flat bundles over the complement of smooth images of codimension at least three.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.FlatSection
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Lowering
import Canon.Lemmas.FurtherProofs.LaszloCone.AvoidingImages
import Mathlib.Analysis.Convex.Contractible

/-!
# Flat bundles over complements

Let `U` be a closed subset of a finite-dimensional real vector space which lies in the union of
countably many images of differentiable maps from spaces whose dimension is smaller by at least
three.  Then flat bundles over the complement of `U` are trivial.  The complement is covered by the
stars of its points: the points that are seen from a given one.  Flat bundles over a star are
trivial, and finitely many stars have a connected intersection.

## Main definition

* `HitchinSingular.visible`: the points that are seen from a given one.

## Main results

* `HitchinSingular.isFlatAcyclic_of_simplyConnected`: flat bundles over simply connected spaces.
* `HitchinSingular.isFlatAcyclic_compl`: flat bundles over the complement.
-/

open Filter Module Set Topology FurtherTheory.Faithful LaszloCone
open scoped unitInterval

noncomputable section

namespace HitchinSingular

section Frames

variable {X A : Type*} [TopologicalSpace X] [CommGroup A] {c : X → X → A} {S : Set X} {b b' : X → A}

variable (X A) in
/-- Flat bundles over a simply connected space are trivial. -/
theorem isFlatAcyclic_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    IsFlatAcyclic A (univ : Set X) := fun _ hc =>
  have h : HasLowering (univ : Set X) := fun O hO hRO => ⟨O, hO, hRO, Subset.rfl, fun H =>
    ⟨H, fun _ => hRO (mem_univ _), fun _ _ => rfl⟩⟩
  h.exists_isFlatFrame isOpen_univ Subset.rfl hc

/-- A constant multiple of a trivialisation is one. -/
theorem mul_isFlatFrame (hb : IsFlatFrame c S b) (k : A) : IsFlatFrame c S fun x => b x * k :=
  fun x hx => let ⟨O, hO, h⟩ := hb x hx
  ⟨O, hO, fun p hp q hq => by rw [mul_right_comm, h p hp q hq]⟩

/-- Two trivialisations of a flat bundle over a connected set differ by a constant. -/
theorem div_eq_of_isFlatFrame (hS : IsPreconnected S) (hb : IsFlatFrame c S b)
    (hb' : IsFlatFrame c S b') {x y : X} (hx : x ∈ S) (hy : y ∈ S) : b x / b' x = b y / b' y := by
  refine eq_of_isPreconnected hS (φ := fun z => b z / b' z) (fun z hz => ?_) hx hy
  obtain ⟨O, hO, h⟩ := hb z hz
  obtain ⟨O', hO', h'⟩ := hb' z hz
  refine ⟨O ∩ O', inter_mem hO hO', fun p hp => ?_⟩
  rw [← h z (mem_of_mem_nhdsWithin hz hO) p hp.1, ← h' z (mem_of_mem_nhdsWithin hz hO') p hp.2,
    mul_div_mul_right_eq_div]

end Frames

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {x y : V}

/-- The points that are seen from `x` outside `U`. -/
def visible (U : Set V) (x : V) : Set V := {z | segment ℝ x z ⊆ Uᶜ}

/-- A point outside `U` sees itself. -/
theorem mem_visible_self (hx : x ∉ U) : x ∈ visible U x := by
  show segment ℝ x x ⊆ Uᶜ
  rw [segment_same]
  exact singleton_subset_iff.2 hx

/-- The points that are seen form a star. -/
theorem starConvex_visible : StarConvex ℝ x (visible U x) :=
  starConvex_iff_segment_subset.2 fun z hz _ hw =>
    ((convex_segment x z).segment_subset (left_mem_segment ℝ x z) hw).trans hz

/-- The points that are seen form an open set when `U` is closed. -/
theorem isOpen_visible (hU : IsClosed U) : IsOpen (visible U x) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p : V × ℝ in 𝓝 (z, t), x + p.2 • (p.1 - x) ∈ Uᶜ :=
    fun t ht => ContinuousAt.eventually_mem (f := fun p : V × ℝ => x + p.2 • (p.1 - x))
      (Continuous.continuousAt (by fun_prop)) (hU.isOpen_compl.mem_nhds (hz (by
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩)))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun w t => x + t • (w - x) ∈ Uᶜ) h1] with w hw
  show segment ℝ x w ⊆ Uᶜ
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact hw t ht

/-- Flat bundles over the points that are seen from a point are trivial. -/
theorem exists_isFlatFrame_visible {A : Type*} [CommGroup A] {c : V → V → A} (hU : IsClosed U)
    (hc : IsFlatCocycle c Uᶜ) (hx : x ∉ U) : ∃ b, IsFlatFrame c (visible U x) b := by
  have := starConvex_visible (U := U) (x := x) |>.contractibleSpace ⟨x, mem_visible_self hx⟩
  have := (isOpen_visible (x := x) hU).locallyPathConnectedSpace
  obtain ⟨b, hb⟩ := isFlatAcyclic_of_simplyConnected (visible U x) A (fun p q => c p q)
    (hc.comp continuous_subtype_val.continuousOn fun p _ => p.2 (right_mem_segment ℝ x _))
  exact exists_isFlatFrame_of_subtype hb

variable [FiniteDimensional ℝ V] {ι : Type*} {E : ι → Type*} [Countable ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- The points that are seen from each of countably many points form a path connected set. -/
theorem isPathConnected_iInter_visible {f : ∀ i, E i → V} (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hdim : ∀ i, finrank ℝ (E i) + 2 < finrank ℝ V) (hU : U ⊆ ⋃ i, range (f i)) {κ : Type*}
    [Countable κ] {p : κ → V} (hp : ∀ k, p k ∉ U) : IsPathConnected (⋂ k, visible U (p k)) := by
  rw [← compl_compl (⋂ k, visible U (p k)), compl_iInter]
  refine isPathConnected_compl_of_subset_iUnion_range (ι := κ × ι) (E := fun k => ℝ × E k.2)
    (f := fun k e => p k.1 + e.1 • (f k.2 e.2 - p k.1)) (fun k => ?_) (fun k => ?_)
    (iUnion_subset fun k z hz => ?_)
  · exact contDiff_const.add (contDiff_fst.smul (((hf k.2).comp contDiff_snd).sub contDiff_const))
  · rw [finrank_prod, finrank_self]
    have := hdim k.2
    omega
  · by_contra h1
    refine hz (segment_subset_compl hU (hp k) fun h2 => h1 ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨(k, i), hi⟩

/-- **Flat bundles over the complement** of smooth images of codimension at least three are
trivial. -/
theorem isFlatAcyclic_compl {A : Type*} [CommGroup A] {f : ∀ i, E i → V}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hdim : ∀ i, finrank ℝ (E i) + 2 < finrank ℝ V)
    (hU : U ⊆ ⋃ i, range (f i)) (hUc : IsClosed U) : IsFlatAcyclic A Uᶜ := by
  intro c hc
  rcases (Uᶜ).eq_empty_or_nonempty with h | ⟨m, hm⟩
  · exact ⟨fun _ => 1, fun x hx => (h.subset hx).elim⟩
  choose! b hb using fun x (hx : x ∉ U) => exists_isFlatFrame_visible hUc hc hx
  have hcon (x y : V) (hx : x ∉ U) (hy : y ∉ U) :
      IsPathConnected (visible U x ∩ visible U y) := by
    rw [inter_eq_iInter]
    convert isPathConnected_iInter_visible hf hdim hU (p := fun k : Bool => cond k x y)
      (by rintro (_ | _) <;> assumption) using 3 with k
    cases k <;> rfl
  choose! q hq using fun x (hx : x ∉ U) => (hcon m x hm hx).nonempty
  -- the trivialisations are normalised by that over the star of `m`
  let B : V → V → A := fun x z => b x z * (b m (q x) / b x (q x))
  have hB : ∀ x ∉ U, IsFlatFrame c (visible U x) (B x) := fun x hx => mul_isFlatFrame (hb x hx) _
  have hBm : ∀ x ∉ U, ∀ z ∈ visible U m ∩ visible U x, B x z = b m z := fun x hx z hz => by
    have h1 := div_eq_of_isFlatFrame (hcon m x hm hx).isConnected.isPreconnected
      ((hb m hm).mono inter_subset_left) ((hb x hx).mono inter_subset_right) (hq x hx) hz
    show b x z * _ = _
    rw [h1, mul_div_cancel]
  have hBB : ∀ x ∉ U, ∀ y ∉ U, ∀ z ∈ visible U x ∩ visible U y, B x z = B y z :=
    fun x hx y hy z hz => by
      obtain ⟨w, hw⟩ := (isPathConnected_iInter_visible hf hdim hU (p := ![m, x, y]) (fun k => by
        fin_cases k <;> assumption)).nonempty
      rw [mem_iInter] at hw
      have h1 := div_eq_of_isFlatFrame (hcon x y hx hy).isConnected.isPreconnected
        ((hB x hx).mono inter_subset_left) ((hB y hy).mono inter_subset_right) hz ⟨hw 1, hw 2⟩
      rwa [hBm x hx w ⟨hw 0, hw 1⟩, hBm y hy w ⟨hw 0, hw 2⟩, div_self', div_eq_one] at h1
  refine ⟨fun z => B z z, fun x hx => ?_⟩
  obtain ⟨O, hO, h⟩ := hB x hx x (mem_visible_self hx)
  have hx' := (isOpen_visible hUc).mem_nhds (mem_visible_self hx)
  rw [nhdsWithin_eq_nhds.2 hx'] at hO
  refine ⟨O ∩ visible U x ∩ Uᶜ, inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hO hx'))
    self_mem_nhdsWithin, fun p hp q hq => ?_⟩
  have h1 : ∀ p ∈ O ∩ visible U x ∩ Uᶜ, B p p = B x p := fun p hp =>
    hBB p hp.2 x hx p ⟨mem_visible_self hp.2, hp.1.2⟩
  simp only [h1 p hp, h1 q hq, h p hp.1.1 q hq.1.1]

end HitchinSingular

end
