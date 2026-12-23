/-
The run of the boundary of a surface which is sewn from two open-closed surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Ends
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Loops
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Sewing

/-!
# The boundary of a sewn surface

The boundary-sector curves of a sewn surface are put together from those of the two surfaces. The
run of its boundary follows the run of the boundary of the two surfaces, and at a sewn string it
goes over to the other surface. If it never comes to a string of the sewn surface, there is a
boundary-sector curve that is a circle, and every such circle comes from one of the two surfaces or
in this way.

## Main definitions and results

* `ComplementaryLemmas.Clifford.Sewn`: the two surfaces in the sewn surface.
* `ComplementaryLemmas.Clifford.Sewn.hasLoop`: a run without strings is a circle.
* `ComplementaryLemmas.Clifford.Sewn.exists_orbit`: a new circle is such a run.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

variable {L : Type*} {m n p : ℕ}

/-- Two surfaces lie in a third one, the first of them with the outgoing strings `out₁`, which are
the incoming strings `inc₂` of the second one. -/
structure Sewn {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} (inc₁ : Fin m → Fin S₁.n)
    (out₁ : Fin n → Fin S₁.n) (inc₂ : Fin n → Fin S₂.n) (out₂ : Fin p → Fin S₂.n)
    (inc : Fin m → Fin S.n) (out : Fin p → Fin S.n) (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W) :
    Prop where
  continuous₁ : Continuous j₁
  injective₁ : Injective j₁
  continuous₂ : Continuous j₂
  injective₂ : Injective j₂
  union : range j₁ ∪ range j₂ = univ
  inter₁ : range j₁ ∩ range j₂ = ⋃ k, j₁ '' (S₁.piece (out₁ k)).carrier
  inter₂ : range j₁ ∩ range j₂ = ⋃ k, j₂ '' (S₂.piece (inc₂ k)).carrier
  firstEnd : ∀ k, j₁ '' firstEnd (S₁.piece (out₁ k)) = j₂ '' firstEnd (S₂.piece (inc₂ k))
  lastEnd : ∀ k, j₁ '' lastEnd (S₁.piece (out₁ k)) = j₂ '' lastEnd (S₂.piece (inc₂ k))
  piece_in : ∀ i, S.piece (inc i) = (S₁.piece (inc₁ i)).map j₁
  piece_out : ∀ l, S.piece (out l) = (S₂.piece (out₂ l)).map j₂
  label₁ : ∀ i c, S₁.label i = some c →
    ∃ k, S.label k = some c ∧ j₁ '' (S₁.piece i).carrier ⊆ (S.piece k).carrier
  label₂ : ∀ i c, S₂.label i = some c →
    ∃ k, S.label k = some c ∧ j₂ '' (S₂.piece i).carrier ⊆ (S.piece k).carrier

variable {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {a : Fin m → Option (L × L)}
  {b : Fin n → Option (L × L)} {c : Fin p → Option (L × L)} {inc₁ : Fin m → Fin S₁.n}
  {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n} {out₂ : Fin p → Fin S₂.n}
  {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}

/-- A sewing gives two surfaces in the sewn surface. -/
theorem exists_sewn (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (hs : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) :
    ∃ j₁ j₂, Sewn inc₁ out₁ inc₂ out₂ inc out j₁ j₂ := by
  obtain ⟨j₁, j₂, c₁, i₁, c₂, i₂, -, -, hu, hi, hk, hin, hout, hl₁, hl₂⟩ := hs
  -- the two sewn strings are both circles or both segments
  have key : ∀ k, (∃ I₁ δ₁ I₂ δ₂, S₁.piece (out₁ k) = (I₁, Sum.inl δ₁) ∧
      S₂.piece (inc₂ k) = (I₂, Sum.inl δ₂)) ∨ ∃ I₁ x₁ y₁ I₂ x₂ y₂,
        S₁.piece (out₁ k) = (I₁, Sum.inr (x₁, y₁)) ∧
          S₂.piece (inc₂ k) = (I₂, Sum.inr (x₂, y₂)) := by
    intro k
    have hc : ∀ {S : OpenClosedBorderedSurface.{0} L} {q : Fin S.n}, (S.piece q).ends = ∅ →
        ∃ I δ, S.piece q = (I, Sum.inl δ) := fun {S q} he => by
      revert he
      rcases S.piece q with ⟨I, δ | ⟨x, y⟩⟩
      · exact fun _ => ⟨I, δ, rfl⟩
      · exact fun he => absurd he (insert_nonempty x {y}).ne_empty
    have h3 := (h₁.2.2.2.1 k).2.2
    have h4 := (h₂.2.2.1 k).2.2
    rcases hb : b k with _ | ⟨α, β⟩
    · rw [hb] at h3 h4
      obtain ⟨I₁, δ₁, e₁⟩ := hc h3
      obtain ⟨I₂, δ₂, e₂⟩ := hc h4
      exact Or.inl ⟨I₁, δ₁, I₂, δ₂, e₁, e₂⟩
    · rw [hb] at h3 h4
      obtain ⟨-, I₁, x₁, y₁, e₁, -⟩ := h3
      obtain ⟨-, I₂, x₂, y₂, e₂, -⟩ := h4
      exact Or.inr ⟨I₁, x₁, y₁, I₂, x₂, y₂, e₁, e₂⟩
  refine ⟨j₁, j₂, c₁, i₁, c₂, i₂, hu, hi, hi.trans (iUnion_congr fun k => (hk k).1), fun k => ?_,
    fun k => ?_, hin, hout, hl₁, hl₂⟩
  · rcases key k with ⟨I₁, δ₁, I₂, δ₂, e₁, e₂⟩ | ⟨I₁, x₁, y₁, I₂, x₂, y₂, e₁, e₂⟩
    · rw [e₁, e₂]
      exact (image_empty j₁).trans (image_empty j₂).symm
    · have h3 := ((hk k).2 _ _ _ _ _ _ e₁ e₂).1
      rw [e₁, e₂]
      exact image_singleton.trans ((congrArg _ h3).trans image_singleton.symm)
  · rcases key k with ⟨I₁, δ₁, I₂, δ₂, e₁, e₂⟩ | ⟨I₁, x₁, y₁, I₂, x₂, y₂, e₁, e₂⟩
    · rw [e₁, e₂]
      exact (image_empty j₁).trans (image_empty j₂).symm
    · have h3 := ((hk k).2 _ _ _ _ _ _ e₁ e₂).2
      rw [e₁, e₂]
      exact image_singleton.trans ((congrArg _ h3).trans image_singleton.symm)

/-- A boundary-sector curve meets the string boundaries in finitely many points. -/
theorem finite_inter {j : S₁.W → S.W} (hj : Injective j) {k : Fin S₁.n} (hk : S₁.label k ≠ none)
    {q : ℕ} {f : Fin q → Fin S₁.n} (hf : ∀ i, S₁.label (f i) = none) {R : Set S.W}
    (hR : range j ∩ R ⊆ ⋃ i, j '' (S₁.piece (f i)).carrier) :
    (j '' (S₁.piece k).carrier ∩ R).Finite := by
  have he : (S₁.piece k).ends.Finite := by
    rcases S₁.piece k with ⟨I, δ | ⟨x, y⟩⟩
    · exact finite_empty
    · exact toFinite {x, y}
  refine (he.image j).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hR'⟩
  obtain ⟨i, y, hy, hxy⟩ := mem_iUnion.1 (hR ⟨mem_range_self x, hR'⟩)
  obtain rfl := hj hxy
  exact mem_image_of_mem j (S₁.meet k (f i) (fun e => hk (e ▸ hf i)) y ⟨hx, hy⟩).1

/-- The boundary-sector curve from a string of a surface to the next one, and its two ends. -/
theorem exists_curve (h₁ : IsEnumeration S₁ a b inc₁ out₁) {π₁ : Equiv.Perm (Open a ⊕ Open b)}
    (hπ₁ : ∀ s t, Runs S₁ inc₁ out₁ s t ↔ π₁ s = t) (s : Open a ⊕ Open b) :
    ∃ q x x', S₁.label q ≠ none ∧ x ∈ (S₁.piece q).carrier ∧ x' ∈ (S₁.piece q).carrier ∧ x' ≠ x ∧
      leaveEnd S₁ inc₁ out₁ s = {x} ∧ enterEnd S₁ inc₁ out₁ (π₁ s) = {x'} := by
  obtain ⟨q, hq, ⟨x, hx, hxq⟩, x', hx', hxq'⟩ := (hπ₁ s _).2 rfl
  refine ⟨q, x, x', hq, hxq, hxq', fun e =>
    Set.disjoint_left.1 (disjoint_leaveEnd_enterEnd h₁ s (π₁ s)) hx (e ▸ hx'), ?_, ?_⟩
  · obtain ⟨⟨x₀, h⟩, -⟩ := exists_eq_singleton h₁ s
    rw [h] at hx ⊢
    rw [hx]
  · obtain ⟨-, x₀, h⟩ := exists_eq_singleton h₁ (π₁ s)
    rw [h] at hx' ⊢
    rw [hx']

/-- A boundary-sector curve of the larger surface that meets no string of the smaller one does not
meet the boundary-sector curves of it, if none of these is a circle. -/
theorem notMem_of_label (h₁ : IsEnumeration S₁ a b inc₁ out₁) (hS₁ : ¬ HasLoop S₁) {j : S₁.W → S.W}
    (hj : ∀ i c, S₁.label i = some c →
      ∃ k, S.label k = some c ∧ j '' (S₁.piece i).carrier ⊆ (S.piece k).carrier)
    {k : Fin S.n} (hk : S.label k ≠ none)
    (h : ∀ s : Open a ⊕ Open b, ∀ z ∈ leaveEnd S₁ inc₁ out₁ s, j z ∉ (S.piece k).carrier) :
    ∀ q, S₁.label q ≠ none → ∀ x ∈ (S₁.piece q).carrier, j x ∉ (S.piece k).carrier := by
  intro q hq x hx hxk
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hq
  obtain ⟨k', hk', hs⟩ := hj q l hl
  obtain rfl : k' = k := eq_of_label (by rw [hk']; exact Option.some_ne_none l) hk
    (hs (mem_image_of_mem _ hx)) hxk
  obtain ⟨-, -, h3⟩ := exists_run h₁
  obtain ⟨s, z, hz, hzq⟩ := h3 q hq (nonempty_iff_ne_empty.2 fun e => hS₁ ⟨q, hq, e⟩)
  exact h s z hz (hs (mem_image_of_mem _ hzq))

namespace Sewn

variable {j₁ : S₁.W → S.W} {j₂ : S₂.W → S.W}

/-- The ends in the sewn surface at which the boundary leaves the strings of the two surfaces. -/
def spot (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L)) (c : Fin p → Option (L × L))
    (inc₁ : Fin m → Fin S₁.n) (out₁ : Fin n → Fin S₁.n) (inc₂ : Fin n → Fin S₂.n)
    (out₂ : Fin p → Fin S₂.n) (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W) :
    (Open a ⊕ Open b) ⊕ (Open b ⊕ Open c) → Set S.W :=
  Sum.elim (fun s => j₁ '' leaveEnd S₁ inc₁ out₁ s) fun s => j₂ '' leaveEnd S₂ inc₂ out₂ s

/-- The side on which a string lies. -/
def side (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L)) (c : Fin p → Option (L × L))
    (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W) : (Open a ⊕ Open b) ⊕ (Open b ⊕ Open c) → Set S.W :=
  Sum.elim (fun _ => range j₁) fun _ => range j₂

variable (H : Sewn inc₁ out₁ inc₂ out₂ inc out j₁ j₂) {π₁ : Equiv.Perm (Open a ⊕ Open b)}
  {π₂ : Equiv.Perm (Open b ⊕ Open c)}

include H

theorem leaveEnd_outer (s : Open a ⊕ Open c) :
    spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ (outer s) = leaveEnd S inc out s := by
  rcases s with i | j
  · change j₁ '' ComplementaryLemmas.Clifford.lastEnd _ = ComplementaryLemmas.Clifford.lastEnd (S.piece (inc i.1))
    rw [H.piece_in, lastEnd_map]
  · change j₂ '' ComplementaryLemmas.Clifford.firstEnd _ =
      ComplementaryLemmas.Clifford.firstEnd (S.piece (out j.1))
    rw [H.piece_out, firstEnd_map]

/-- The boundary-sector curve from a string of one of the surfaces to the next string of this
surface, seen in the sewn surface. -/
theorem exists_arc (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (hπ₁ : ∀ s t, Runs S₁ inc₁ out₁ s t ↔ π₁ s = t) (hπ₂ : ∀ s t, Runs S₂ inc₂ out₂ s t ↔ π₂ s = t)
    (y : (Open a ⊕ Open b) ⊕ (Open b ⊕ Open c)) :
    ∃ (A : Set S.W) (k : Fin S.n) (z : S.W), S.label k ≠ none ∧ A ⊆ (S.piece k).carrier ∧
      A ⊆ side a b c j₁ j₂ y ∧ IsPreconnected A ∧ z ∈ A ∧
      spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ y = {z} ∧
      ((∃ t, follow π₁ π₂ y = outer t ∧ (enterEnd S inc out t ∩ A).Nonempty) ∨
        follow π₁ π₂ y ∉ range outer ∧
          (A ∩ side a b c j₁ j₂ (follow π₁ π₂ y)).Finite ∧
          ∃ z' ∈ A, z' ≠ z ∧ spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ (follow π₁ π₂ y) = {z'}) := by
  rcases y with s | s
  · obtain ⟨q, x, x', hq, hxq, hxq', hxx, he, he'⟩ := exists_curve h₁ hπ₁ s
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨k, hk, hs⟩ := H.label₁ q l hl
    refine ⟨j₁ '' (S₁.piece q).carrier, k, j₁ x, by rw [hk]; exact Option.some_ne_none l, hs,
      image_subset_range _ _, (isConnected_carrier S₁ q).isPreconnected.image _
      H.continuous₁.continuousOn, mem_image_of_mem _ hxq, ?_, ?_⟩
    · exact (congrArg (fun T => j₁ '' T) he).trans image_singleton
    · have h4 : follow π₁ π₂ (.inl s) = exchange _ _ _ (.inl (π₁ s)) := rfl
      rw [h4]
      generalize π₁ s = t at he'
      rcases t with i | i
      · refine Or.inl ⟨.inl i, rfl, j₁ x', ?_, mem_image_of_mem _ hxq'⟩
        change j₁ x' ∈ ComplementaryLemmas.Clifford.firstEnd (S.piece (inc i.1))
        rw [H.piece_in, firstEnd_map]
        exact mem_image_of_mem _ (he'.superset rfl)
      · refine Or.inr ⟨(notMem_range_outer i).2, ?_, j₁ x', mem_image_of_mem _ hxq',
          H.injective₁.ne hxx, ?_⟩
        · exact finite_inter H.injective₁ hq (fun i => (h₁.2.2.2.1 i).1) H.inter₁.subset
        · change j₂ '' ComplementaryLemmas.Clifford.lastEnd (S₂.piece (inc₂ i.1)) = {j₁ x'}
          rw [← H.lastEnd]
          exact (congrArg (fun T => j₁ '' T) he').trans image_singleton
  · obtain ⟨q, x, x', hq, hxq, hxq', hxx, he, he'⟩ := exists_curve h₂ hπ₂ s
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨k, hk, hs⟩ := H.label₂ q l hl
    refine ⟨j₂ '' (S₂.piece q).carrier, k, j₂ x, by rw [hk]; exact Option.some_ne_none l, hs,
      image_subset_range _ _, (isConnected_carrier S₂ q).isPreconnected.image _
      H.continuous₂.continuousOn, mem_image_of_mem _ hxq, ?_, ?_⟩
    · exact (congrArg (fun T => j₂ '' T) he).trans image_singleton
    · have h4 : follow π₁ π₂ (.inr s) = exchange _ _ _ (.inr (π₂ s)) := rfl
      rw [h4]
      generalize π₂ s = t at he'
      rcases t with i | i
      · refine Or.inr ⟨(notMem_range_outer i).1, ?_, j₂ x', mem_image_of_mem _ hxq',
          H.injective₂.ne hxx, ?_⟩
        · refine finite_inter H.injective₂ hq (fun i => (h₂.2.2.1 i).1) ?_
          rw [inter_comm]
          exact H.inter₂.subset
        · change j₁ '' ComplementaryLemmas.Clifford.firstEnd (S₁.piece (out₁ i.1)) = {j₂ x'}
          rw [H.firstEnd]
          exact (congrArg (fun T => j₂ '' T) he').trans image_singleton
      · refine Or.inl ⟨.inr i, rfl, j₂ x', ?_, mem_image_of_mem _ hxq'⟩
        change j₂ x' ∈ ComplementaryLemmas.Clifford.lastEnd (S.piece (out i.1))
        rw [H.piece_out, lastEnd_map]
        exact mem_image_of_mem _ (he'.superset rfl)

/-- Along the run of the boundary one stays on a boundary-sector curve of the sewn surface, up to
the string at its end. -/
theorem follow_spot (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (hπ₁ : ∀ s t, Runs S₁ inc₁ out₁ s t ↔ π₁ s = t) (hπ₂ : ∀ s t, Runs S₂ inc₂ out₂ s t ↔ π₂ s = t)
    {y : (Open a ⊕ Open b) ⊕ (Open b ⊕ Open c)} {k : Fin S.n} (hk : S.label k ≠ none)
    (hy : (spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ y ∩ (S.piece k).carrier).Nonempty) :
    (∃ t, follow π₁ π₂ y = outer t ∧ (enterEnd S inc out t ∩ (S.piece k).carrier).Nonempty) ∨
      follow π₁ π₂ y ∉ range outer ∧ (spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ (follow π₁ π₂ y) ∩
        (S.piece k).carrier).Nonempty := by
  obtain ⟨A, q, z, hq, hA, -, -, hz, he, h⟩ := H.exists_arc h₁ h₂ hπ₁ hπ₂ y
  obtain ⟨w, hw, hwk⟩ := hy
  rw [he, mem_singleton_iff] at hw
  subst hw
  obtain rfl : q = k := eq_of_label hq hk (hA hz) hwk
  rcases h with ⟨t, ht, h⟩ | ⟨h, -, z', hz', -, he'⟩
  · exact Or.inl ⟨t, ht, h.mono (inter_subset_inter_right _ hA)⟩
  · exact Or.inr ⟨h, z', he'.superset rfl, hA hz'⟩

/-- **A run without strings.** If the run of the boundary never comes to a string of the sewn
surface, the sewn surface has a boundary-sector curve that is a circle. -/
theorem hasLoop (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (hπ₁ : ∀ s t, Runs S₁ inc₁ out₁ s t ↔ π₁ s = t) (hπ₂ : ∀ s t, Runs S₂ inc₂ out₂ s t ↔ π₂ s = t)
    {y : (Open a ⊕ Open b) ⊕ (Open b ⊕ Open c)}
    (hy : ∀ n : ℕ, (follow π₁ π₂ ^ n) y ∉ range outer) : HasLoop S := by
  choose A k z hk hA hside hpre hz hspot hnext using H.exists_arc h₁ h₂ hπ₁ hπ₂
  set ρ := follow π₁ π₂ with hρ
  let T : Set ((Open a ⊕ Open b) ⊕ (Open b ⊕ Open c)) := {w | ∃ n : ℕ, (ρ ^ n) y = w}
  have hT : ∀ w ∈ T, ρ w ∈ T := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hstep : ∀ w ∈ T, (A w ∩ side a b c j₁ j₂ (ρ w)).Finite ∧ z (ρ w) ∈ A w ∧ z (ρ w) ≠ z w := by
    intro w hw
    rcases hnext w with ⟨t, ht, -⟩ | ⟨-, h3, z', hz', hne, he⟩
    · obtain ⟨n, hn⟩ := hT w hw
      exact absurd ⟨t, by rw [← ht, ← hn]⟩ (hy n)
    · have h4 : z (ρ w) = z' := singleton_injective ((hspot _).symm.trans he)
      exact ⟨h3, h4 ▸ hz', h4 ▸ hne⟩
  -- all these arcs lie on one boundary-sector curve
  have hT' : ∀ w ∈ T, k w = k y := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, pow_succ', Equiv.Perm.mul_apply]
      exact eq_of_label (hk _) (hk _) (hA _ (hz _)) (hA _ (hstep _ ⟨n, rfl⟩).2.1)
  refine ⟨k y, hk y, by_contra fun hne => ?_⟩
  obtain ⟨γ, hγ, hγr⟩ := exists_segment_of_ends S hne
  have hz' : ∀ w, ∃ u : unitInterval, w ∈ T → γ u = z w := fun w => by
    by_cases hw : w ∈ T
    · have h3 : z w ∈ range γ := by
        rw [hγr, ← hT' w hw]
        exact hA w (hz w)
      exact ⟨h3.choose, fun _ => h3.choose_spec⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose u hu using hz'
  refine not_chain (ρ := ρ) (T := T) (u := fun w => (u w : ℝ))
    (A := fun w => Subtype.val '' (γ ⁻¹' A w)) ⟨y, 0, rfl⟩ hT (fun w hw => ?_) (fun w hw => ?_)
    (fun w hw => ?_) (fun w hw e => ?_) fun w hw => ?_
  · refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← hγ.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hpre w
    · rw [hγr, ← hT' w hw]
      exact hA w
  · exact mem_image_of_mem _ (by rw [mem_preimage, hu w hw]; exact hz w)
  · exact mem_image_of_mem _ (by rw [mem_preimage, hu _ (hT w hw)]; exact (hstep w hw).2.1)
  · refine (hstep w hw).2.2 ?_
    rw [← hu w hw, ← hu _ (hT w hw), Subtype.ext e]
  · rw [← image_inter Subtype.val_injective, ← preimage_inter]
    refine (Finite.preimage hγ.injective.injOn ?_).image _
    exact (hstep w hw).1.subset (inter_subset_inter_right _ (hside _))

/-- **A new circle.** A boundary-sector curve of the sewn surface that is a circle comes from one
of the two surfaces or from a run of the boundary without strings. -/
theorem exists_orbit (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (h : IsEnumeration S a c inc out) (hπ₁ : ∀ s t, Runs S₁ inc₁ out₁ s t ↔ π₁ s = t)
    (hπ₂ : ∀ s t, Runs S₂ inc₂ out₂ s t ↔ π₂ s = t) (hS₁ : ¬ HasLoop S₁) (hS₂ : ¬ HasLoop S₂)
    (hS : HasLoop S) : ∃ y, ∀ n : ℕ, (follow π₁ π₂ ^ n) y ∉ range outer := by
  obtain ⟨k, hk, hke⟩ := hS
  have hkb := carrier_subset_boundary S k
  -- the circle does not meet the strings
  have hstr : ∀ q, S.label q = none → ∀ z ∈ (S.piece q).carrier, z ∉ (S.piece k).carrier := by
    intro q hq z hz hz'
    have h3 := (S.meet k q (fun e => hk (e ▸ hq)) z ⟨hz', hz⟩).1
    rw [hke] at h3
    exact h3
  have hl : ∀ s : Open a ⊕ Open c, S.label (stringOf inc out s) = none := fun s => by
    obtain ⟨_, _, -, -, h3⟩ := exists_lo_hi h
    exact (h3 s).1
  by_cases hex : ∃ y, (spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ y ∩ (S.piece k).carrier).Nonempty
  · obtain ⟨y, hy⟩ := hex
    have hn : ∀ n : ℕ, (spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ ((follow π₁ π₂ ^ n) y) ∩
        (S.piece k).carrier).Nonempty := fun n => by
      induction n with
      | zero => exact hy
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases H.follow_spot h₁ h₂ hπ₁ hπ₂ hk ih with ⟨t, -, z, hz, hzk⟩ | ⟨-, h3⟩
        · exact absurd hzk (hstr _ (hl t) z (enterEnd_subset t hz))
        · exact h3
    refine ⟨y, fun n => ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨z, hz, hzk⟩ := hn n
    rw [← ht, H.leaveEnd_outer] at hz
    exact hstr _ (hl t) z (leaveEnd_subset t hz) hzk
  -- otherwise the circle lies on the sewn strings
  exfalso
  have hlab₁ := notMem_of_label h₁ hS₁ H.label₁ hk fun s z hz hzk =>
    hex ⟨.inl s, j₁ z, mem_image_of_mem _ hz, hzk⟩
  have hlab₂ := notMem_of_label h₂ hS₂ H.label₂ hk fun s z hz hzk =>
    hex ⟨.inr s, j₂ z, mem_image_of_mem _ hz, hzk⟩
  have hsub : (S.piece k).carrier ⊆ ⋃ i, j₁ '' (S₁.piece (out₁ i)).carrier := by
    intro z hz
    rcases H.union.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (S₁.boundary_subset
        (mem_boundary_of_apply H.continuous₁ H.injective₁ (hkb hz)))
      have hq' : S₁.label q = none := by_contra fun h3 => hlab₁ q h3 x hq hz
      rcases mem_range_of_label h₁ hq' with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
      · refine absurd hz (hstr _ (h.2.2.1 i).1 _ ?_)
        rw [H.piece_in, carrier_map']
        exact mem_image_of_mem _ hq
      · exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (S₂.boundary_subset
        (mem_boundary_of_apply H.continuous₂ H.injective₂ (hkb hz)))
      have hq' : S₂.label q = none := by_contra fun h3 => hlab₂ q h3 x hq hz
      rcases mem_range_of_label h₂ hq' with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
      · exact H.inter₁.subset (H.inter₂.superset (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩))
      · refine absurd hz (hstr _ (h.2.2.2.1 i).1 _ ?_)
        rw [H.piece_out, carrier_map']
        exact mem_image_of_mem _ hq
  obtain ⟨g, hg, hgi, hgr⟩ := exists_circle_of_ends S hke
  have hcl : ∀ i, IsClosed (j₁ '' (S₁.piece (out₁ i)).carrier) := fun i =>
    ((isCompact_carrier S₁ _).image H.continuous₁).isClosed
  have hdis : ∀ i i', i ≠ i' → Disjoint (j₁ '' (S₁.piece (out₁ i)).carrier)
      (j₁ '' (S₁.piece (out₁ i')).carrier) := fun i i' hii => by
    refine (disjoint_image_iff H.injective₁).2 (Set.disjoint_left.2 fun z hz hz' => ?_)
    exact (S₁.meet _ _ (h₁.2.1.ne hii) z ⟨hz, hz'⟩).2.1 (h₁.2.2.2.1 i).1 (h₁.2.2.2.1 i').1
  have hg1 : g 1 ∈ (S.piece k).carrier := hgr ▸ mem_range_self 1
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hg1)
  have hki := subset_of_mem hcl hdis (isConnected_carrier S k).isPreconnected hsub hg1 hi
  have hie : (S₁.piece (out₁ i)).ends = ∅ := by
    by_contra hne
    obtain ⟨γ, hγ, hγr⟩ := exists_segment_of_ends S₁ hne
    refine not_range_subset ((H.continuous₁.isClosedEmbedding H.injective₁).isEmbedding.comp hγ)
      hg hgi ?_
    rwa [range_comp, hγr, hgr]
  obtain ⟨e, he, hei, her⟩ := exists_circle_of_ends S₁ hie
  have hik : j₁ '' (S₁.piece (out₁ i)).carrier ⊆ (S.piece k).carrier := by
    have h3 := range_eq_of_subset (H.continuous₁.comp he) (H.injective₁.comp hei) hg hgi
    rw [range_comp, her, hgr] at h3
    exact h3 hki
  -- the two surfaces meet there only on the boundary
  refine not_mem_both H.continuous₁ H.injective₁ H.continuous₂ H.injective₂ H.union
    (U := (⋃ i' : {i' // i' ≠ i}, j₁ '' (S₁.piece (out₁ i')).carrier)ᶜ) (p := g 1)
    ((isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => hcl i').isOpen_compl.mem_nhds ?_)
    (fun q hq hq₁ hq₂ hqi => ?_) (H.inter₁.superset (hsub hg1))
  · intro h3
    obtain ⟨i', hi'⟩ := mem_iUnion.1 h3
    exact (hdis _ _ i'.2).le_bot ⟨hi', hi⟩
  · obtain ⟨i', hi'⟩ := mem_iUnion.1 (H.inter₁.subset ⟨hq₁, hq₂⟩)
    obtain rfl : i' = i := by_contra fun h3 => hq (mem_iUnion.2 ⟨⟨i', h3⟩, hi'⟩)
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hqi, hkb (hik hi')⟩

end Sewn

end ComplementaryLemmas.Clifford
