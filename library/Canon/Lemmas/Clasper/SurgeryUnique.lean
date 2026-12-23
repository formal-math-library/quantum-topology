/-
Two maps that realise inside a manifold the surgery along the same solid tori differ by a
diffeomorphism of the manifold.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Uniqueness of a surgery realised inside a manifold

A surgery along solid tori `κ x` is realised inside a manifold `M` by a map `f` of the complement
of the cores and by new solid tori `ν x` (`Clasper.IsTubeExchange`).  If `f`, `ν` and `f'`, `ν'`
both realise the surgery along the same solid tori, the map that is `f' ∘ f⁻¹` on the image of
`f` and `ν' x ∘ (ν x)⁻¹` on the new solid tori is a diffeomorphism of `M`: the two pieces agree
on the punctured solid tori, where `f` and `f'` are given by the same rule, and smoothness is
checked after composing with `f` and with the `ν x`, which have bijective differentials.

## Main results

* `Clasper.IsTubeExchange.exists_diffeomorph`: a diffeomorphism `g` of `M` with `g ∘ f = f'` on
  the complement of the cores.
* `Clasper.GraphClasper.IsSurgeryTube.exists_diffeomorph_of_isTubeExchange`: the same for a
  system of solid tori of a graph clasper and two maps that are the identity outside compact
  subsets of the neighbourhood of the clasper; the diffeomorphism is then the identity outside a
  compact subset of the neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Clasper

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {κ ν ν' : ι → ℝ × ℂ → M} {f f' : M → M}

omit [CompleteSpace E] in
/-- Every point of a new solid torus off its core is the image under `f` of a point of the old
punctured solid torus, given by the rule of the exchange. -/
theorem IsTubeExchange.apply_tube (h : IsTubeExchange o κ ν f) (x : ι) (s : ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    f (κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))) = ν x (s, w) := by
  obtain ⟨-, -, -, -, -, -, -, -, hglue⟩ := h
  rw [hglue x w.arg (-s) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩, neg_neg,
    Complex.norm_mul_exp_arg_mul_I]

omit [CompleteSpace E] in
/-- The first coordinate of a new solid torus is an angle: two points with the same disc
coordinate whose first coordinates have the same exponential are the same point. -/
theorem IsTubeExchange.apply_eq_of_exp_eq (h : IsTubeExchange o κ ν f) (x : ι)
    {s s' : ℝ} {w : ℂ} (hw : ‖w‖ < 1)
    (hs : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((s' : ℂ) * Complex.I)) :
    ν x (s, w) = ν x (s', w) :=
  (h.2.2.2.2.2.1 x x (s, w) ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩ (s', w)
    ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩).2 ⟨rfl, rfl, hs⟩

omit [CompleteSpace E] in
/-- Two realisations of the surgery along the same solid tori are compared by a map of the
manifold: it carries `f p` to `f' p` for `p` off the cores, and each new solid torus of the first
realisation to that of the second. -/
theorem IsTubeExchange.exists_map
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTubeExchange o κ ν f) (h' : IsTubeExchange o κ ν' f') :
    ∃ g : M → M, (∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q := by
  have key : ∀ y : M, ∃ z : M, (∀ p, p ∉ GraphClasper.tubeCores κ → f p = y → z = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = y → z = ν' x q := by
    intro y
    by_cases hy : ∃ p, p ∉ GraphClasper.tubeCores κ ∧ f p = y
    · obtain ⟨p₀, hp₀, rfl⟩ := hy
      refine ⟨f' p₀, fun p hp hpe => by rw [h.2.1 hp hp₀ hpe], fun x q hq hqe => ?_⟩
      obtain ⟨s, w⟩ := q
      have hw1 : ‖w‖ < 1 := by simpa using hq.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact h.2.2.2.2.2.2.1 x s ⟨p₀, hp₀, hqe.symm⟩
      have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      have hp₁ : κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉
          GraphClasper.tubeCores κ := by
        refine hκ x _ _ ?_ (hn.trans_lt hw1)
        rw [← norm_pos_iff, hn]
        exact norm_pos_iff.2 hw0
      have e1 := h.apply_tube x s hw0 hw1
      have e2 := h'.apply_tube x s hw0 hw1
      rw [← e2, h.2.1 hp₁ hp₀ (e1.trans hqe)]
    · have hy' : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
          ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [h.2.2.2.2.2.2.2.1]
        exact mem_univ y
      rcases hy' with ⟨p, hp, rfl⟩ | hy'
      · exact absurd ⟨p, hp, rfl⟩ hy
      · obtain ⟨x₀, q₀, hq₀, rfl⟩ := mem_iUnion.1 hy'
        refine ⟨ν' x₀ q₀, fun p hp hpe => absurd ⟨p, hp, hpe⟩ hy, fun x q hq hqe => ?_⟩
        obtain ⟨rfl, h2, h3⟩ := (h.2.2.2.2.2.1 x x₀ q hq q₀ hq₀).1 hqe
        obtain ⟨s, w⟩ := q
        obtain ⟨s₀, w₀⟩ := q₀
        obtain rfl : w = w₀ := h2
        have hw1 : ‖w‖ < 1 := by simpa using hq.2
        exact (h'.apply_eq_of_exp_eq x hw1 h3).symm
  choose g hg1 hg2 using key
  exact ⟨g, fun p hp => hg1 (f p) p hp rfl, fun x q hq => hg2 (ν x q) x q hq rfl⟩

/-- A map of the manifold that carries `f p` to `f' p` off the cores and each new solid torus of
one realisation of the surgery to that of another one is smooth. -/
theorem IsTubeExchange.contMDiff_of_comp (hC : IsClosed (GraphClasper.tubeCores κ))
    (h : IsTubeExchange o κ ν f) (h' : IsTubeExchange o κ ν' f') {g : M → M}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := by
  intro y
  have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
      ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [h.2.2.2.2.2.2.2.1]
    exact mem_univ y
  rcases hy with ⟨p, hp, rfl⟩ | hy
  · have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (h.1.contMDiffAt hopen)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.1 p hp))
      (h'.1.contMDiffAt hopen) (Filter.eventually_of_mem hopen fun z hz => hg1 z hz)
  · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
    have hopen : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 q :=
      (isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((h.2.2.2.1 x).contMDiffAt hopen)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.1 x q hq))
      ((h'.2.2.2.1 x).contMDiffAt hopen) (Filter.eventually_of_mem hopen fun z hz => hg2 x z hz)

/-- **Uniqueness of a surgery realised inside a manifold.**  If the maps `f` and `f'`, with new
solid tori `ν` and `ν'`, both realise inside `M` the surgery along the same solid tori `κ`, whose
cores form a closed set that the punctured solid tori do not meet, then `f'` is `f` followed by a
diffeomorphism of `M`. -/
theorem IsTubeExchange.exists_diffeomorph (hC : IsClosed (GraphClasper.tubeCores κ))
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTubeExchange o κ ν f) (h' : IsTubeExchange o κ ν' f') :
    ∃ g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p := by
  obtain ⟨g, hg1, hg2⟩ := h.exists_map hκ h'
  obtain ⟨g', hg1', hg2'⟩ := h'.exists_map hκ h
  have hl : ∀ y, g' (g y) = y := by
    intro y
    have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
        ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [h.2.2.2.2.2.2.2.1]
      exact mem_univ y
    rcases hy with ⟨p, hp, rfl⟩ | hy
    · rw [hg1 p hp, hg1' p hp]
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
      rw [hg2 x q hq, hg2' x q hq]
  have hr : ∀ y, g (g' y) = y := by
    intro y
    have hy : y ∈ f' '' (GraphClasper.tubeCores κ)ᶜ ∪
        ⋃ x, ν' x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [h'.2.2.2.2.2.2.2.1]
      exact mem_univ y
    rcases hy with ⟨p, hp, rfl⟩ | hy
    · rw [hg1' p hp, hg1 p hp]
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
      rw [hg2' x q hq, hg2 x q hq]
  exact ⟨{ toFun := g
           invFun := g'
           left_inv := hl
           right_inv := hr
           contMDiff_toFun := h.contMDiff_of_comp hC h' hg1 hg2
           contMDiff_invFun := h'.contMDiff_of_comp hC h hg1' hg2' }, hg1⟩

end Exchange

namespace GraphClasper

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The solid tori of the framed link associated with a graph clasper are embedded and disjoint:
two of their points agree only if they lie in the same solid torus and have the same disc
coordinate. -/
theorem IsSurgeryTube.eq_of_apply_eq {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    {x x' : Fin G.numEdges × Bool} {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (heq : κ x (t, w) = κ x' (t', w')) : x = x' ∧ w = w' := by
  obtain ⟨ends, twist, χ, hA, -, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  obtain ⟨y', rfl⟩ := ends.surjective x'
  rw [hκ y t w hw, hκ y' t' w' hw'] at heq
  have hw2 : ‖w‖ ≤ 2 := hw.trans (by norm_num)
  have hw2' : ‖w'‖ ≤ 2 := hw'.trans (by norm_num)
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → -40 < z.re := fun z hz => by
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
    linarith
  have hm := slotRot_stdTube_mem_chartDomain_of_norm_le_two y t hw2
  have hm' := slotRot_stdTube_mem_chartDomain_of_norm_le_two y' t' hw2'
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hm hm').1 heq with
    ⟨hc, hp⟩ | ⟨x₁, y₁, -, -, -, -, q, hq, hp, hp'⟩
  · have hslot : endSlot y = endSlot y' := by
      by_contra hne
      exact slotRot_stdTube_ne_of_ne hne t t' hw2 hw2' hp
    have hx : y = y' := eq_of_endConstituent_eq_of_endSlot_eq hc hslot
    subst hx
    have h1 : stdTube (t, w) = stdTube (t', w') := slotRot_injective _ hp
    exact ⟨rfl, (exists_int_of_stdTube_eq (hre _ hw) (hre _ hw') h1).1⟩
  · exfalso
    have hq' := stdOverlap_stdFlip_mem (twist (ends x₁).1) hq
    have e1 : endSlot y = endSlot x₁ := eq_of_slotRot_stdTube_eq_slotRot hw2 hq hp
    have e2 : endSlot y' = endSlot y₁ := eq_of_slotRot_stdTube_eq_slotRot hw2' hq' hp'
    rw [← e1] at hp
    rw [← e2] at hp'
    have h1 : stdTube (t, w) = q := slotRot_injective _ hp
    have h2 : stdTube (t', w') = stdFlip (twist (ends x₁).1) q := slotRot_injective _ hp'
    rw [← h1] at h2
    exact stdTube_ne_stdFlip_stdTube _ t' t hw2' hw2 h2

/-- A point of a solid torus of the framed link associated with a graph clasper that is not on
the core of the solid torus is not on any core. -/
theorem IsSurgeryTube.apply_notMem_tubeCores {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    κ x (t, w) ∉ tubeCores κ := by
  intro hmem
  obtain ⟨x', t', he⟩ : ∃ x' t', κ x' (t', 0) = κ x (t, w) := by
    simpa [tubeCores] using hmem
  exact hw0 (h.eq_of_apply_eq (by simp) hw1 he).2.symm

/-- The cores of a system of solid tori of a graph clasper lie in the neighbourhood of the
clasper that the atlas covers. -/
theorem IsSurgeryTube.tubeCores_subset {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : tubeCores κ ⊆ N := by
  obtain ⟨ends, twist, χ, -, rfl, hκ⟩ := h
  intro p hp
  obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = p := by
    simpa [tubeCores] using hp
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t 0 (by simp)]
  exact mem_iUnion.2 ⟨_, mem_image_of_mem _
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (by simp))⟩

end Tube

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {γ : Set M}

/-- **Uniqueness of surgery on a graph clasper through one system of solid tori.**  If the maps
`f` and `f'` both realise, inside a manifold without boundary, the surgery along the same system
`κ` of solid tori of a graph clasper for `γ`, and are the identity outside compact subsets `K`
and `K'` of the neighbourhood `N` of the clasper, then there is a diffeomorphism `g` of the
manifold which carries `f p` to `f' p` for every point `p` of `γ` and is the identity outside a
compact subset of `N`. -/
theorem IsSurgeryTube.exists_diffeomorph_of_isTubeExchange {G : GraphClasper o γ} {N : Set M}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : IsTubeExchange o κ ν f) (h' : IsTubeExchange o κ ν' f') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p) :
    ∃ (g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (C : Set M), IsCompact C ∧ C ⊆ N ∧
      (∀ p, p ∉ C → g p = p) ∧ ∀ p ∈ γ, g (f p) = f' p := by
  obtain ⟨g, hg⟩ := h.exists_diffeomorph hκ.isCompact_tubeCores.isClosed
    (fun x t w hw0 hw1 => hκ.apply_notMem_tubeCores x t hw0 hw1.le) h'
  refine ⟨g, K ∪ K' ∪ tubeCores κ, (hK.union hK').union hκ.isCompact_tubeCores,
    union_subset (union_subset hKN hKN') hκ.tubeCores_subset, fun p hp => ?_,
    fun p hp => hg p (hκ.subset_compl_tubeCores hp)⟩
  have hpK : p ∉ K := fun hm => hp (Or.inl (Or.inl hm))
  have hpK' : p ∉ K' := fun hm => hp (Or.inl (Or.inr hm))
  have hpC : p ∉ tubeCores κ := fun hm => hp (Or.inr hm)
  have h1 := hg p hpC
  rwa [hfK p hpK, hfK' p hpK'] at h1

end Unique

end GraphClasper

end Clasper
