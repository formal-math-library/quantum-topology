/-
Surgery on one factor of a stack of string links in vertical position.
-/
import Canon.Lemmas.Clasper.CompositionMove
import Canon.Lemmas.Clasper.VerticalStringLinkStack

/-!
# Surgery on a factor of a stack

If surgery on a simple strict tree clasper carries the link of a string link in vertical position
exactly onto the link of another, then the squeezed clasper carries the stack of the first with
a third string link exactly onto the stack of the second with the third, on either side.

## Main results

* `Clasper.VerticalStringLink.exists_isSurgery_stack_lower`,
  `Clasper.VerticalStringLink.exists_isSurgery_stack_upper`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.VerticalStringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n ↪ I.interior S}
  {o : Manifold.Orientation I S}

/-- Surgery on the lower factor of a stack: the squeezed clasper is a tree, strict or simple if
the given one is, and has as many nodes. -/
theorem exists_isSurgery_stack_lower {γ γ' : VerticalStringLink I x}
    (δ : VerticalStringLink I x)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.toStringLink.carrier}
    (hs : γ.toStringLink.IsSurgery G γ'.toStringLink) :
    ∃ G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1))
        (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.carrier,
      ((G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧ (G.IsSimple → G'.IsSimple)) ∧
        G'.numNodes = G.numNodes ∧
        (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.IsSurgery G'
          (stack (1 / 2) one_half_pos one_half_lt_one γ' δ).toStringLink := by
  obtain ⟨f, hf, harc, -⟩ := hs
  have hc : IsComposition γ.toStringLink δ.toStringLink
      (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink :=
    isStacking_toStringLink_stack γ δ
  obtain ⟨G', hf', -, -, hprops, hn⟩ := exists_isSurgeryMap_halfMap hf zero_mem_Icc_half
    (B := (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.carrier) fun q hq => by
      rw [← lowerHalf_eq_halfMap]
      exact lowerHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hq).2
  refine ⟨G', hprops, hn, _, hf', fun i t => ?_, fun j => j.elim0⟩
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · let s : unitInterval := ⟨2 * t, by constructor <;> linarith [t.2.1]⟩
    rw [toStringLink_stack_arc_of_le γ δ i t s ht rfl,
      toStringLink_stack_arc_of_le γ' δ i t s ht rfl, lowerHalf_eq_halfMap,
      (injective_halfMap zero_mem_Icc_half).extend_apply, comp_apply, harc]
  · let s : unitInterval := ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩
    rw [toStringLink_stack_arc_of_lt γ δ i t s ht rfl,
      toStringLink_stack_arc_of_lt γ' δ i t s ht rfl]
    refine (extend_apply' _ id _ ?_).symm
    rintro ⟨p, hp⟩
    have h1 := congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hp
    simp only [coe_snd_halfMap zero_mem_Icc_half, coe_toStringLink_arc_snd] at h1
    have h2 := δ.height_pos i (show (0 : ℝ) < s by show 0 < 2 * (t : ℝ) - 1; linarith)
    linarith [p.2.2.2]

/-- Surgery on the upper factor of a stack: the squeezed clasper is a tree, strict or simple if
the given one is, and has as many nodes. -/
theorem exists_isSurgery_stack_upper (γ : VerticalStringLink I x)
    {δ δ' : VerticalStringLink I x}
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) δ.toStringLink.carrier}
    (hs : δ.toStringLink.IsSurgery G δ'.toStringLink) :
    ∃ G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1))
        (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.carrier,
      ((G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧ (G.IsSimple → G'.IsSimple)) ∧
        G'.numNodes = G.numNodes ∧
        (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.IsSurgery G'
          (stack (1 / 2) one_half_pos one_half_lt_one γ δ').toStringLink := by
  obtain ⟨f, hf, harc, -⟩ := hs
  have hc : IsComposition γ.toStringLink δ.toStringLink
      (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink :=
    isStacking_toStringLink_stack γ δ
  obtain ⟨G', hf', -, -, hprops, hn⟩ := exists_isSurgeryMap_halfMap hf half_mem_Icc_half
    (B := (stack (1 / 2) one_half_pos one_half_lt_one γ δ).toStringLink.carrier) fun q hq => by
      rw [← upperHalf_eq_halfMap]
      exact upperHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hq).1
  refine ⟨G', hprops, hn, _, hf', fun i t => ?_, fun j => j.elim0⟩
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · let s : unitInterval := ⟨2 * t, by constructor <;> linarith [t.2.1]⟩
    rw [toStringLink_stack_arc_of_le γ δ i t s ht rfl,
      toStringLink_stack_arc_of_le γ δ' i t s ht rfl]
    by_cases hr : lowerHalf (γ.toStringLink.arc i s) ∈ range (halfMap (1 / 2))
    · obtain ⟨p, hp⟩ := hr
      have h1 := congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hp
      simp only [coe_snd_halfMap half_mem_Icc_half, lowerHalf] at h1
      have hp0 : (p.2 : ℝ) = 0 := by linarith [(γ.toStringLink.arc i s).2.2.2, p.2.2.1]
      have hb : p ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hi => (snd_mem_Ioo_of_mem_interior hi).1.ne' hp0
      rw [← hp, (injective_halfMap half_mem_Icc_half).extend_apply, comp_apply,
        hf.apply_of_mem_boundary hb]
    · exact (extend_apply' _ id _ hr).symm
  · let s : unitInterval := ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩
    rw [toStringLink_stack_arc_of_lt γ δ i t s ht rfl,
      toStringLink_stack_arc_of_lt γ δ' i t s ht rfl, upperHalf_eq_halfMap,
      (injective_halfMap half_mem_Icc_half).extend_apply, comp_apply, harc]

end Clasper.VerticalStringLink
