/-
The pieces of the marking of a bracketing of four letters.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TreeSteps

/-!
# Pieces of markings of bracketings

The pairs of pants of the marking of a bracketing are its nodes, and for four letters the pieces with
one curve inside are the spheres with four holes of the rotations to and from other bracketings.

## Main results

* `AdditionalLemmas.Lego.exists_eq_node`: pairs of pants.
* `AdditionalLemmas.Lego.exists_eq_fourRegion`: pieces with one curve inside.
* `AdditionalLemmas.Lego.exists_eq_treeStd`: all standard markings are markings of bracketings.
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings Surface
open Bracketing (join)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s p q r : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {M : Marking X}
  {U V : Set S} {x : ℕ × ℕ × ℕ}

omit [FiniteDimensional ℝ E] in
/-- **The pairs of pants** of the marking of a bracketing are its nodes. -/
theorem exists_eq_node (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k)
    (hU : IsPants (treeStd hΨ hk ht).1 U) : ∃ x ∈ pieces 0 t, U = Ψ '' nodeRegion k x := by
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hU).nonempty
  have h := subset_region hU hy
  rw [region, (isTreeMarking_treeStd hΨ hk ht).curves_eq, hΨ.region_eq ht hk, mem_iUnion₂] at h
  obtain ⟨x, hx, hyx⟩ := h
  exact ⟨x, hx, (eq_or_disjoint (isPants_node hΨ hk ht hx) hU).resolve_right fun h =>
    disjoint_left.1 h hy hyx⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Pieces with the same curves inside are equal. -/
theorem eq_of_inner_eq (hU : M.IsAdapted U) (hV : M.IsAdapted V) (h : inner M U = inner M V)
    (hne : (inner M U).Nonempty) : U = V := by
  have e : outer M U = outer M V := by
    ext c
    exact and_congr_right fun hc => not_congr ⟨fun hcU => (h.subset ⟨hc, hcU⟩).2,
      fun hcV => (h.symm.subset ⟨hc, hcV⟩).2⟩
  obtain ⟨c, hc⟩ := hne
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc.1).isConnected.nonempty
  exact (eq_or_disjoint (e ▸ isCutComponent_outer hV) (isCutComponent_outer hU)).resolve_right
    fun hd => disjoint_left.1 hd (hc.2 hy) ((h.subset hc).2 hy)

/-- **The pentagon**: the rotations of the bracketings of four letters. -/
theorem isFlip_pentagon : IsFlip 4 (join (join pair dot) dot) (join (join dot pair) dot) 0 1 1 1 ∧
    IsFlip 4 (join (join dot pair) dot) (join dot (join pair dot)) 0 1 2 1 ∧
    IsFlip 4 (join dot (join pair dot)) (join dot (join dot pair)) 1 1 1 1 ∧
    IsFlip 4 (join pair pair) (join dot (join dot pair)) 0 1 1 2 ∧
    IsFlip 4 (join (join pair dot) dot) (join pair pair) 0 2 1 1 :=
  ⟨.of_forall (.left _ (.root _ _ _)) rfl (by decide) (by decide) (by decide),
    .of_forall (.root _ _ _) rfl (by decide) (by decide) (by decide),
    .of_forall (.right _ (.root _ _ _)) rfl (by decide) (by decide) (by decide),
    .of_forall (.root _ _ _) rfl (by decide) (by decide) (by decide),
    .of_forall (.root _ _ _) rfl (by decide) (by decide) (by decide)⟩

/-- The nodes of the bracketings of four letters other than the roots. -/
theorem cases_of_mem_tail (ht : size t = 4) (hx : x ∈ (pieces 0 t).tail) :
    t = join (join pair dot) dot ∧ (x = (0, 2, 1) ∨ x = (0, 1, 1)) ∨
      t = join (join dot pair) dot ∧ (x = (0, 1, 2) ∨ x = (1, 1, 1)) ∨
        t = join dot (join pair dot) ∧ (x = (1, 2, 1) ∨ x = (1, 1, 1)) ∨
          t = join dot (join dot pair) ∧ (x = (1, 1, 2) ∨ x = (2, 1, 1)) ∨
            t = join pair pair ∧ (x = (0, 1, 1) ∨ x = (2, 1, 1)) := by
  obtain rfl | rfl | rfl | rfl | rfl := cases_of_size_eq_four ht <;>
    simpa [pieces, size_join, size_leaf] using hx

/-- Every node of a bracketing of four letters but the root has a rotation. -/
theorem exists_isFlip_of_mem_tail (ht : size t = 4) (hx : x ∈ (pieces 0 t).tail) :
    ∃ t₁ t₂ s p q r, IsFlip 4 t₁ t₂ s p q r ∧
      (t = t₁ ∧ x = (s, p, q) ∨ t = t₂ ∧ x = (s + p, q, r)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := isFlip_pentagon
  obtain ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ := cases_of_mem_tail ht hx
  exacts [⟨_, _, _, _, _, _, h₅, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, _, _, _, _, h₁, .inl ⟨rfl, rfl⟩⟩,
    ⟨_, _, _, _, _, _, h₂, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, _, _, _, _, h₁, .inr ⟨rfl, rfl⟩⟩,
    ⟨_, _, _, _, _, _, h₂, .inr ⟨rfl, rfl⟩⟩, ⟨_, _, _, _, _, _, h₃, .inl ⟨rfl, rfl⟩⟩,
    ⟨_, _, _, _, _, _, h₄, .inr ⟨rfl, rfl⟩⟩, ⟨_, _, _, _, _, _, h₃, .inr ⟨rfl, rfl⟩⟩,
    ⟨_, _, _, _, _, _, h₄, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, _, _, _, _, h₅, .inr ⟨rfl, rfl⟩⟩]

/-- Every node of a bracketing of four letters takes part in a rotation. -/
theorem exists_isFlip_of_mem (ht : size t = 4) (hx : x ∈ pieces 0 t) :
    ∃ t₁ t₂ s p q r, IsFlip 4 t₁ t₂ s p q r ∧ (t = t₁ ∨ t = t₂) ∧
      nodeRegion 4 x ⊆ fourRegion 4 s p q r := by
  by_cases hx' : x ∈ (pieces 0 t).tail
  · obtain ⟨t₁, t₂, s, p, q, r, h, hh⟩ := exists_isFlip_of_mem_tail ht hx'
    refine ⟨t₁, t₂, s, p, q, r, h, hh.imp And.left And.left, ?_⟩
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := hh
    exacts [h.nodeRegion_subset.2, h.subset_fourRegion.2.1]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := isFlip_pentagon
  obtain rfl | rfl | rfl | rfl | rfl := cases_of_size_eq_four ht <;>
    obtain rfl := (List.mem_cons.1 hx).resolve_right hx'
  exacts [⟨_, _, _, _, _, _, h₅, .inl rfl, h₅.nodeRegion_subset.1⟩,
    ⟨_, _, _, _, _, _, h₂, .inl rfl, h₂.nodeRegion_subset.1⟩,
    ⟨_, _, _, _, _, _, h₂, .inr rfl, h₂.subset_fourRegion.1⟩,
    ⟨_, _, _, _, _, _, h₄, .inr rfl, h₄.subset_fourRegion.1⟩,
    ⟨_, _, _, _, _, _, h₄, .inl rfl, h₄.nodeRegion_subset.1⟩]

/-- A node of a bracketing of four letters which is not the root has two or three letters. -/
theorem eq_pair_or_exists_isFlip (ht : size t = 4) (hx : x ∈ (pieces 0 t).tail) :
    x = (x.1, 1, 1) ∨ ∃ t₁ t₂ s, IsFlip 4 t₁ t₂ s 1 1 1 ∧
      (t = t₁ ∧ x = (s, 2, 1) ∨ t = t₂ ∧ x = (s, 1, 2)) := by
  obtain ⟨h₁, -, h₃, -⟩ := isFlip_pentagon
  obtain ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ := cases_of_mem_tail ht hx
  exacts [.inr ⟨_, _, _, h₁, .inl ⟨rfl, rfl⟩⟩, .inl rfl, .inr ⟨_, _, _, h₁, .inr ⟨rfl, rfl⟩⟩, .inl rfl,
    .inr ⟨_, _, _, h₃, .inl ⟨rfl, rfl⟩⟩, .inl rfl, .inr ⟨_, _, _, h₃, .inr ⟨rfl, rfl⟩⟩, .inl rfl, .inl rfl,
    .inl rfl]

omit [FiniteDimensional ℝ E] in
/-- **Pieces with one curve inside** are the spheres with four holes of rotations. -/
theorem exists_eq_fourRegion (hΨ : IsParam X 4 Ψ) (hk : 2 ≤ 4) (ht : size t = 4)
    (hU : (treeStd hΨ hk ht).1.IsAdapted U) (h1 : (inner (treeStd hΨ hk ht).1 U).ncard = 1) :
    ∃ t₁ t₂ s p q r, IsFlip 4 t₁ t₂ s p q r ∧ (t = t₁ ∨ t = t₂) ∧ U = Ψ '' fourRegion 4 s p q r := by
  obtain ⟨c, hc⟩ := ncard_eq_one.1 h1
  have hcU := hc.symm.subset (mem_singleton c)
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := (isTreeMarking_treeStd hΨ hk ht).curves_eq.subset hcU.1
  obtain ⟨t₁, t₂, s, p, q, r, h, hh⟩ := exists_isFlip_of_mem_tail ht hx
  refine ⟨t₁, t₂, s, p, q, r, h, hh.imp And.left And.left, ?_⟩
  have hag := h.agreeOutside_treeStd hΨ hk
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hh
  · refine eq_of_inner_eq hU hag.1 (hc.trans ?_) ⟨_, hcU⟩
    rw [h.inner_eq hΨ hk (isTreeMarking_treeStd hΨ hk ht), ht]
  · refine eq_of_inner_eq hU hag.2.1 (hc.trans ?_) ⟨_, hcU⟩
    rw [h.inner_eq' hΨ hk, ht]

/-- **All standard markings** are markings of bracketings. -/
theorem exists_eq_treeStd (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (N : StandardMarking X) :
    ∃ (g : ℂ ≃ₜ ℂ) (hg : IsModelHomeo k g) (t : Bracketing Unit) (ht : size t = k),
      N = treeStd (hΨ.comp_modelHomeo hg) hk ht := by
  obtain ⟨Ψ', t, hΨ', ht, ho, hN⟩ := exists_isTreeMarking_of_isStandard hΨ hk N.2
  obtain ⟨g, hg, h⟩ := exists_modelHomeo_treeConnected hΨ hΨ' hk ho ht
  exact ⟨g, hg, t, ht, Subtype.ext (((h _).2 hN).unique (isTreeMarking_treeStd _ hk ht))⟩

end AdditionalLemmas.Lego
