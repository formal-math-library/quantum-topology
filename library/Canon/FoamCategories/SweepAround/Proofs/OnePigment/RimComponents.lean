/-
The components of the graph on the boundary of a piece, counted by colourings.
-/
import Canon.Lemmas.FloerLinks.RootValue.RimGraph

/-!
# Components of the graph on the boundary

A colouring of the segments inside of two webs of thickness one that is constant along both webs
and across the ends on the rim is constant on each component of the graph on the boundary of a
piece between them.  If every such colouring factors through it, it tells the components apart, so
there are as many as colours.

## Main definitions

* `FloerLinks.OnePigment.IsRimColouring`: such a colouring.

## Main results

* `FloerLinks.OnePigment.rimCount_eq_card`: **the count of components.**
-/

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine FloerLinks.RootValue

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {κ α : Type}

/-- The segment lies in the set. -/
def IsInner (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (e : Fin Γ.numEdges) : Prop :=
  Γ.tail e ∈ U ∧ Γ.head e ∈ U

/-- The colours are constant along both webs and across the ends on the rim. -/
structure IsRimColouring (U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) (col : Fin Γ.numEdges → κ)
    (col' : Fin Γ'.numEdges → κ) : Prop where
  /-- Along the lower web. -/
  follow : ∀ e f, IsInner U Γ e → IsInner U Γ f → Γ.tail f = Γ.head e → col f = col e
  /-- Along the upper web. -/
  followTop : ∀ e f, IsInner U Γ' e → IsInner U Γ' f → Γ'.tail f = Γ'.head e → col' f = col' e
  /-- Across the ends on the rim. -/
  across : ∀ p ∈ rimEnds U Γ, ∀ e ∈ innerAt U Γ p, ∀ e' ∈ innerAt U Γ' p, col e = col' e'

/-- The points of one colour. -/
def colourSet (U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) (col : Fin Γ.numEdges → κ)
    (col' : Fin Γ'.numEdges → κ) (x : κ) : Set Trace.Space :=
  (⋃ e ∈ {e | IsInner U Γ e ∧ col e = x}, segment ℝ (Γ.tail e) (Γ.head e)) ×ˢ {0} ∪
    (⋃ e ∈ {e | IsInner U Γ' e ∧ col' e = x}, segment ℝ (Γ'.tail e) (Γ'.head e)) ×ˢ {1} ∪
    {p | p ∈ rimEnds U Γ ∧ ∃ e ∈ innerAt U Γ p, col e = x} ×ˢ Icc (0 : ℝ) 1

variable {col : Fin Γ.numEdges → κ} {col' : Fin Γ'.numEdges → κ}

/-- Two segments of one thin web with a common point have one colour. -/
theorem colour_eq_of_meet (h1 : ∀ e, Γ.thickness e = 1)
    (hfol : ∀ e f, IsInner U Γ e → IsInner U Γ f → Γ.tail f = Γ.head e → col f = col e)
    {e f : Fin Γ.numEdges} (he : IsInner U Γ e) (hf : IsInner U Γ f) {q : ℝ × ℝ}
    (hqe : q ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hqf : q ∈ segment ℝ (Γ.tail f) (Γ.head f)) :
    col e = col f := by
  rcases eq_or_ne e f with rfl | hne
  · rfl
  obtain ⟨ht, hh⟩ := Locality.ends_injective_of_thin h1
  obtain ⟨a | a, b | b⟩ := Γ.meet e f hne ⟨hqe, hqf⟩
  · exact absurd (ht (a.symm.trans b)) hne
  · exact hfol f e hf he (a.symm.trans b)
  · exact (hfol e f he hf (b.symm.trans a)).symm
  · exact absurd (hh (a.symm.trans b)) hne

/-- A segment inside with an end on the rim is the one there. -/
theorem mem_innerAt_of_rimEnd {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) {e : Fin Γ.numEdges}
    (he : IsInner U Γ e) (hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) : e ∈ innerAt U Γ p := by
  classical
  obtain ⟨-, f, hf⟩ := hp
  by_cases hef : e = f
  · simp [hf, hef]
  obtain ⟨hfp, -⟩ := Finset.mem_filter.1 (show f ∈ innerAt U Γ p by simp [hf])
  have hpf : p ∈ segment ℝ (Γ.tail f) (Γ.head f) := by
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  exact Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2
    ((Γ.meet e f hef ⟨hpe, hpf⟩).1.imp Eq.symm Eq.symm), he⟩

/-- At an end on the rim all segments inside are one. -/
theorem eq_of_mem_innerAt {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) {e f : Fin Γ.numEdges}
    (he : e ∈ innerAt U Γ p) (hf : f ∈ innerAt U Γ p) : e = f := by
  obtain ⟨-, g, hg⟩ := hp
  rw [hg, Finset.mem_singleton] at he hf
  exact he.trans hf.symm

/-- An end of a segment inside lies on it. -/
theorem mem_segment_of_innerAt {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ innerAt U Γ p) :
    IsInner U Γ e ∧ p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  classical
  obtain ⟨hep, hin⟩ := Finset.mem_filter.1 he
  refine ⟨hin, ?_⟩
  rcases PlaneWeb.mem_segmentsThrough.1 hep with h | h <;> rw [← h]
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- **The components are counted by a colouring through which all others factor.** -/
theorem rimCount_eq_card [Fintype κ] (h1 : ∀ e, Γ.thickness e = 1)
    (h1' : ∀ e, Γ'.thickness e = 1) (hrim : rimEnds U Γ = rimEnds U Γ')
    (hc : IsRimColouring U Γ Γ' col col')
    (hsurj : ∀ x, (∃ e, IsInner U Γ e ∧ col e = x) ∨ ∃ e, IsInner U Γ' e ∧ col' e = x)
    (huniv : ∀ (C : Fin Γ.numEdges → Set Trace.Space) (C' : Fin Γ'.numEdges → Set Trace.Space),
      IsRimColouring U Γ Γ' C C' → ∃ G : κ → Set Trace.Space,
        (∀ e, IsInner U Γ e → C e = G (col e)) ∧ ∀ e, IsInner U Γ' e → C' e = G (col' e)) :
    rimCount U Γ Γ' = Fintype.card κ := by
  classical
  set S := rimGraph U Γ Γ' with hS
  let C : Fin Γ.numEdges → Set Trace.Space := fun e => connectedComponentIn S (Γ.tail e, 0)
  let C' : Fin Γ'.numEdges → Set Trace.Space := fun e => connectedComponentIn S (Γ'.tail e, 1)
  have bot : ∀ {e}, IsInner U Γ e → ∀ q ∈ segment ℝ (Γ.tail e) (Γ.head e),
      ((q, 0) : Trace.Space) ∈ S ∧ connectedComponentIn S (q, (0 : ℝ)) = C e := by
    intro e he q hq
    have hsub : segment ℝ ((Γ.tail e, 0) : Trace.Space) (Γ.head e, 0) ⊆ S := by
      rw [segment_level]
      exact (Set.prod_mono (subset_biUnion_of_mem
        (u := fun e => segment ℝ (Γ.tail e) (Γ.head e)) he) subset_rfl).trans
        (subset_union_left.trans subset_union_left)
    have hmem : ((q, 0) : Trace.Space) ∈ segment ℝ ((Γ.tail e, 0) : Trace.Space) (Γ.head e, 0) := by
      rw [segment_level]; exact ⟨hq, rfl⟩
    exact ⟨hsub hmem, connectedComponentIn_eq ((convex_segment _ _).isPreconnected
      |>.subset_connectedComponentIn hmem hsub (left_mem_segment ℝ _ _))⟩
  have top : ∀ {e}, IsInner U Γ' e → ∀ q ∈ segment ℝ (Γ'.tail e) (Γ'.head e),
      ((q, 1) : Trace.Space) ∈ S ∧ connectedComponentIn S (q, (1 : ℝ)) = C' e := by
    intro e he q hq
    have hsub : segment ℝ ((Γ'.tail e, 1) : Trace.Space) (Γ'.head e, 1) ⊆ S := by
      rw [segment_level]
      exact (Set.prod_mono (subset_biUnion_of_mem
        (u := fun e => segment ℝ (Γ'.tail e) (Γ'.head e)) he) subset_rfl).trans
        (subset_union_right.trans subset_union_left)
    have hmem : ((q, 1) : Trace.Space) ∈
        segment ℝ ((Γ'.tail e, 1) : Trace.Space) (Γ'.head e, 1) := by
      rw [segment_level]; exact ⟨hq, rfl⟩
    exact ⟨hsub hmem, connectedComponentIn_eq ((convex_segment _ _).isPreconnected
      |>.subset_connectedComponentIn hmem hsub (left_mem_segment ℝ _ _))⟩
  have upright : ∀ {p}, p ∈ rimEnds U Γ → ∀ z ∈ Icc (0 : ℝ) 1,
      ((p, z) : Trace.Space) ∈ S ∧
        connectedComponentIn S (p, z) = connectedComponentIn S (p, (0 : ℝ)) := by
    intro p hp z hz
    have hsub : ({p} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ S :=
      (Set.prod_mono (singleton_subset_iff.2 hp) subset_rfl).trans subset_union_right
    have hpre : IsPreconnected (({p} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    exact ⟨hsub ⟨rfl, hz⟩, (connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (x := ((p, 0) : Trace.Space)) ⟨mem_singleton p, le_rfl, zero_le_one⟩ hsub
      (show ((p, z) : Trace.Space) ∈ _ from ⟨rfl, hz⟩))).symm⟩
  have hC : IsRimColouring U Γ Γ' C C' := by
    refine ⟨fun e f he hf hef => ?_, fun e f he hf hef => ?_, fun p hp e he e' he' => ?_⟩
    · exact ((bot hf _ (left_mem_segment ℝ _ _)).2.symm).trans
        (hef ▸ (bot he _ (right_mem_segment ℝ _ _)).2)
    · exact ((top hf _ (left_mem_segment ℝ _ _)).2.symm).trans
        (hef ▸ (top he _ (right_mem_segment ℝ _ _)).2)
    · obtain ⟨hei, hpe⟩ := mem_segment_of_innerAt he
      obtain ⟨hei', hpe'⟩ := mem_segment_of_innerAt he'
      rw [← (bot hei p hpe).2, ← (top hei' p hpe').2,
        (upright hp 1 (right_mem_Icc.2 zero_le_one)).2]
  obtain ⟨G, hG, hG'⟩ := huniv C C' hC
  -- the sets of the colours
  set K := colourSet U Γ Γ' col col' with hK
  have hKS : ∀ x, K x ⊆ S := by
    rintro x ⟨q, z⟩ ((⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨⟨hq, -⟩, hz⟩)
    · obtain ⟨e, ⟨he, -⟩, hqe⟩ := mem_iUnion₂.1 hq
      exact (bot he q hqe).1
    · obtain ⟨e, ⟨he, -⟩, hqe⟩ := mem_iUnion₂.1 hq
      exact (top he q hqe).1
    · exact (upright hq z hz).1
  have hcov : ∀ v ∈ S, ∃ x, v ∈ K x := by
    rintro ⟨q, z⟩ ((⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨hq, hz⟩)
    · obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
      exact ⟨col e, .inl (.inl ⟨mem_biUnion (x := e) ⟨he, rfl⟩ hqe, rfl⟩)⟩
    · obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
      exact ⟨col' e, .inl (.inr ⟨mem_biUnion (x := e) ⟨he, rfl⟩ hqe, rfl⟩)⟩
    · obtain ⟨-, f, hf⟩ := id hq
      exact ⟨col f, .inr ⟨⟨hq, f, by simp [hf], rfl⟩, hz⟩⟩
  have hdisj : ∀ x y v, v ∈ K x → v ∈ K y → x = y := by
    have hbu : ∀ {q : ℝ × ℝ} {x y : κ}, q ∈ ⋃ e ∈ {e | IsInner U Γ e ∧ col e = x},
        segment ℝ (Γ.tail e) (Γ.head e) → q ∈ rimEnds U Γ →
          (∃ e ∈ innerAt U Γ q, col e = y) → x = y := by
      rintro q x y hq hr ⟨f, hf, rfl⟩
      obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      rw [eq_of_mem_innerAt hr (mem_innerAt_of_rimEnd hr he hqe) hf]
    have htu : ∀ {q : ℝ × ℝ} {x y : κ}, q ∈ ⋃ e ∈ {e | IsInner U Γ' e ∧ col' e = x},
        segment ℝ (Γ'.tail e) (Γ'.head e) → q ∈ rimEnds U Γ →
          (∃ e ∈ innerAt U Γ q, col e = y) → x = y := by
      rintro q x y hq hr ⟨f, hf, rfl⟩
      obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      exact (hc.across q hr f hf e (mem_innerAt_of_rimEnd (hrim ▸ hr) he hqe)).symm
    rintro x y ⟨q, z⟩ ((⟨hq, hz⟩ | ⟨hq, hz⟩) | ⟨⟨hq, hf⟩, -⟩)
      ((⟨hq', hz'⟩ | ⟨hq', hz'⟩) | ⟨⟨hq', hf'⟩, -⟩)
    · obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      obtain ⟨e', ⟨he', rfl⟩, hqe'⟩ := mem_iUnion₂.1 hq'
      exact colour_eq_of_meet h1 hc.follow he he' hqe hqe'
    · exact absurd ((mem_singleton_iff.1 hz).symm.trans (mem_singleton_iff.1 hz')) zero_ne_one
    · exact hbu hq hq' hf'
    · exact absurd ((mem_singleton_iff.1 hz').symm.trans (mem_singleton_iff.1 hz)) zero_ne_one
    · obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      obtain ⟨e', ⟨he', rfl⟩, hqe'⟩ := mem_iUnion₂.1 hq'
      exact colour_eq_of_meet h1' hc.followTop he he' hqe hqe'
    · exact htu hq hq' hf'
    · exact (hbu hq' hq hf).symm
    · exact (htu hq' hq hf).symm
    · obtain ⟨e, he, rfl⟩ := hf
      obtain ⟨e', he', rfl⟩ := hf'
      rw [eq_of_mem_innerAt hq he he']
  have hclosed : ∀ x, IsClosed (K x) := fun x => by
    have seg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := fun a b => by
      rw [← convexHull_pair]
      exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
    have fin : (rimEnds U Γ).Finite :=
      ((finite_range Γ.tail).union (finite_range Γ.head)).subset fun p hp => by
        obtain ⟨-, f, hf⟩ := hp
        obtain ⟨hfp, -⟩ := Finset.mem_filter.1 (show f ∈ innerAt U Γ p by simp [hf])
        exact (PlaneWeb.mem_segmentsThrough.1 hfp).imp (fun q => ⟨f, q⟩) fun q => ⟨f, q⟩
    exact ((((Set.toFinite _).isClosed_biUnion fun e _ => seg _ _).prod isClosed_singleton).union
      (((Set.toFinite _).isClosed_biUnion fun e _ => seg _ _).prod isClosed_singleton)).union
        (((fin.subset fun p hp => hp.1).isClosed).prod isClosed_Icc)
  have hpt : ∀ x, ∀ v ∈ K x, connectedComponentIn S v = G x := by
    rintro x ⟨q, z⟩ ((⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨⟨hq, e, he, rfl⟩, hz⟩)
    · obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      rw [(bot he q hqe).2, hG e he]
    · obtain ⟨e, ⟨he, rfl⟩, hqe⟩ := mem_iUnion₂.1 hq
      rw [(top he q hqe).2, hG' e he]
    · obtain ⟨hei, hpe⟩ := mem_segment_of_innerAt he
      rw [(upright hq z hz).2, (bot hei q hpe).2, hG e hei]
  have hne : ∀ x, (K x).Nonempty := fun x => by
    rcases hsurj x with ⟨e, he, hx⟩ | ⟨e, he, hx⟩
    · exact ⟨(Γ.tail e, 0), .inl (.inl ⟨mem_biUnion (x := e) ⟨he, hx⟩
        (left_mem_segment ℝ _ _), rfl⟩)⟩
    · exact ⟨(Γ'.tail e, 1), .inl (.inr ⟨mem_biUnion (x := e) ⟨he, hx⟩
        (left_mem_segment ℝ _ _), rfl⟩)⟩
  have hGinj : Function.Injective G := by
    intro x y hxy
    by_contra hne'
    obtain ⟨u, hu⟩ := hne x
    obtain ⟨w, hw⟩ := hne y
    have hT : connectedComponentIn S w = connectedComponentIn S u := by
      rw [hpt y w hw, hpt x u hu, hxy]
    have hwT : w ∈ connectedComponentIn S u := hT ▸ mem_connectedComponentIn (hKS y hw)
    obtain ⟨v, -, hvx, hv⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := S) (x := u)) (K x) (⋃ z ∈ {z | z ≠ x}, K z)
      (hclosed x) ((Set.toFinite _).isClosed_biUnion fun z _ => hclosed z)
      (fun v hv => by
        obtain ⟨z, hz⟩ := hcov v (connectedComponentIn_subset _ _ hv)
        rcases eq_or_ne z x with rfl | hzx
        exacts [.inl hz, .inr (mem_biUnion (x := z) hzx hz)])
      ⟨u, mem_connectedComponentIn (hKS x hu), hu⟩
      ⟨w, hwT, mem_biUnion (x := y) (Ne.symm hne') hw⟩
    obtain ⟨z, hzx, hvz⟩ := mem_iUnion₂.1 hv
    exact hzx (hdisj z x v hvz hvx)
  have himage : connectedComponentIn S '' S = range G := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx⟩ := hcov v hv
      exact ⟨x, (hpt x v hx).symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := hne x
      exact ⟨u, hKS x hu, hpt x u hu⟩
  show (connectedComponentIn S '' S).ncard = _
  rw [himage, ← image_univ, ncard_image_of_injective _ hGinj, ncard_univ, Nat.card_eq_fintype_card]

end FloerLinks.OnePigment
