/-
Strong deformation retracts of subsets of a space.
-/
import Mathlib.Topology.Homotopy.Basic

/-!
# Strong deformation retracts

A subset `A` of a part `X` of a space is a strong deformation retract of it when the points of `X`
can be moved into `A` inside `X`, those of `A` staying where they are.  Such deformations are
composed, read through a parametrisation of a compact part, and glued along closed parts.

## Main definitions and results

* `Checks.Spine.IsRetract A X`: strong deformation retracts.
* `Checks.Spine.IsRetract.trans`, `Checks.Spine.isRetract_image`, `Checks.Spine.isRetract_union`:
  composition, parametrised parts, and gluing.
* `Checks.Spine.IsRetract.exists_homotopicRel`: the deformation as a relative homotopy.
-/

open Set

namespace Checks.Spine

variable {M : Type*} [TopologicalSpace M]

/-- The subset `A` is a strong deformation retract of the part `X` of a space: a continuous family
of maps of `X` to itself starts with the identity, keeps the points of `A` fixed, and ends with a
map into `A`. -/
def IsRetract (A X : Set M) : Prop :=
  A ⊆ X ∧ ∃ F : ℝ × M → M, ContinuousOn F (Icc 0 1 ×ˢ X) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, F (s, x) ∈ X) ∧ (∀ x ∈ X, F (0, x) = x ∧ F (1, x) ∈ A) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F (s, x) = x

/-- A retract of a retract is a retract. -/
theorem IsRetract.trans {A B X : Set M} (h : IsRetract A B) (h' : IsRetract B X) :
    IsRetract A X := by
  obtain ⟨hAB, G, hG, hGB, hG1, hGA⟩ := h
  obtain ⟨hBX, F, hF, hFX, hF1, hFB⟩ := h'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith [h.1], by linarith⟩
  have hge : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith, by linarith [h.2]⟩
  refine ⟨hAB.trans hBX, fun p => if p.1 ≤ 1 / 2 then F (2 * p.1, p.2)
    else G (2 * p.1 - 1, F (1, p.2)), ContinuousOn.if ?_ ?_ ?_, fun s hs x hx => ?_,
    fun x hx => ⟨?_, ?_⟩, fun s hs x hx => ?_⟩
  · intro p hp
    have h : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
    rw [h, mul_one_div_cancel two_ne_zero, sub_self]
    exact (hG1 _ (hF1 _ hp.1.2).2).1.symm
  · rw [(isClosed_le continuous_fst continuous_const).closure_eq]
    exact hF.comp (f := fun p : ℝ × M => (2 * p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨hle hp.1.1 hp.2, hp.1.2⟩
  · have hcl : closure {p : ℝ × M | ¬ p.1 ≤ 1 / 2} ⊆ {p | 1 / 2 ≤ p.1} :=
      closure_minimal (fun p hp => (not_le.1 hp).le) (isClosed_le continuous_const continuous_fst)
    refine hG.comp (f := fun p : ℝ × M => (2 * p.1 - 1, F (1, p.2)))
      ((by fun_prop : ContinuousOn (fun p : ℝ × M => 2 * p.1 - 1) _).prodMk
        (hF.comp (f := fun p : ℝ × M => (1, p.2)) (by fun_prop) fun p hp => ⟨h1, hp.1.2⟩))
      fun p hp => ⟨hge hp.1.1 (hcl hp.2), (hF1 _ hp.1.2).2⟩
  · show (if s ≤ 1 / 2 then F (2 * s, x) else G (2 * s - 1, F (1, x))) ∈ X
    split_ifs with h
    · exact hFX _ (hle hs h) x hx
    · exact hBX (hGB _ (hge hs (not_le.1 h).le) _ (hF1 x hx).2)
  · show (if (0 : ℝ) ≤ 1 / 2 then F (2 * 0, x) else _) = x
    rw [if_pos (by norm_num), mul_zero]
    exact (hF1 x hx).1
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else G (2 * 1 - 1, F (1, x))) ∈ A
    rw [if_neg (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num]
    exact (hG1 _ (hF1 x hx).2).2
  · show (if s ≤ 1 / 2 then F (2 * s, x) else G (2 * s - 1, F (1, x))) = x
    split_ifs with h
    · exact hFB _ (hle hs h) x (hAB hx)
    · rw [hFB 1 h1 x (hAB hx)]
      exact hGA _ (hge hs (not_le.1 h).le) x hx

/-- A map on the image of a compact set is continuous if it is so in terms of the parameters. -/
theorem continuousOn_image {Z W V : Type*} [TopologicalSpace Z] [TopologicalSpace W] [T2Space W]
    [TopologicalSpace V] {g : Z → W} {F : W → V} {K : Set Z} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hF : ContinuousOn (F ∘ g) K) : ContinuousOn F (g '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.1 hF C hC
  refine ⟨g '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, he ▸ ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    rw [← he] at hx
    exact ⟨hx.1, hy⟩

/-- A deformation of the parameters of a compact part of a space that respects the
identifications gives a deformation of the part. -/
theorem isRetract_image [T2Space M] {Z : Type*} [TopologicalSpace Z] {f : Z → M}
    (hf : Continuous f) {K : Set Z} (hK : IsCompact K) {A : Set M} (hA : A ⊆ f '' K)
    {H : ℝ × Z → Z} (hH : ContinuousOn H (Icc 0 1 ×ˢ K))
    (hHK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, f (H (s, x)) ∈ f '' K)
    (hH1 : ∀ x ∈ K, f (H (0, x)) = f x ∧ f (H (1, x)) ∈ A)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, f x ∈ A → f (H (s, x)) = f x)
    (hid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ y ∈ K, f x = f y → f (H (s, x)) = f (H (s, y))) :
    IsRetract A (f '' K) := by
  classical
  set F : ℝ × M → M := fun p => if h : p.2 ∈ f '' K then f (H (p.1, h.choose)) else p.2
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (s, f x) = f (H (s, x)) := fun s hs x hx => by
    have h : f x ∈ f '' K := mem_image_of_mem f hx
    show (if h : f x ∈ f '' K then f (H (s, h.choose)) else f x) = _
    rw [dif_pos h]
    exact hid s hs _ h.choose_spec.1 x hx h.choose_spec.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hA, F, ?_, ?_, ?_, fun s hs y hy => ?_⟩
  · have himage : Icc (0 : ℝ) 1 ×ˢ (f '' K) = Prod.map id f '' (Icc (0 : ℝ) 1 ×ˢ K) := by
      rw [prodMap_image_prod, image_id]
    rw [himage]
    refine continuousOn_image (isCompact_Icc.prod hK) (continuous_id.prodMap hf).continuousOn
      ((hf.comp_continuousOn hH).congr fun p hp => hF p.1 hp.1 p.2 hp.2)
  · rintro s hs _ ⟨x, hx, rfl⟩
    rw [hF s hs x hx]
    exact hHK s hs x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF 0 h0 x hx, hF 1 h1 x hx]
    exact hH1 x hx
  · obtain ⟨x, hx, rfl⟩ := hA hy
    rw [hF s hs x hx]
    exact hHA s hs x hx hy

/-- Deformations of disjoint closed parts which keep their common points with another closed part
fixed are glued to a deformation of the whole. -/
theorem isRetract_union {ι : Type*} [Finite ι] {C : Set M} {P B : ι → Set M} (hC : IsClosed C)
    (hP : ∀ i, IsClosed (P i)) (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hPC : ∀ i, P i ∩ C ⊆ B i) (h : ∀ i, IsRetract (B i) (P i)) :
    IsRetract (C ∪ ⋃ i, B i) (C ∪ ⋃ i, P i) := by
  classical
  choose hB F hF hFP hF1 hFB using h
  have huniq : ∀ {i j : ι} {x : M}, x ∈ P i → x ∈ P j → i = j := fun {i j x} hi hj => by
    by_contra hne
    exact disjoint_left.1 (hdis hne) hi hj
  set G : ℝ × M → M := fun p => if h : ∃ i, p.2 ∈ P i then F h.choose p else p.2
  have hGP : ∀ i s, ∀ x ∈ P i, G (s, x) = F i (s, x) := fun i s x hx => by
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    show (if h : ∃ i, x ∈ P i then F h.choose (s, x) else x) = _
    rw [dif_pos h, huniq h.choose_spec hx]
  have hGC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, G (s, x) = x := fun s hs x hx => by
    by_cases h : ∃ i, x ∈ P i
    · obtain ⟨i, hi⟩ := h
      rw [hGP i s x hi]
      exact hFB i s hs x (hPC i ⟨hi, hx⟩)
    · exact dif_neg h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨union_subset_union_right C (iUnion_mono hB), G, ?_, ?_, ?_, ?_⟩
  · rw [prod_union, prod_iUnion]
    refine ContinuousOn.union_of_isClosed (continuousOn_snd.congr fun p hp => hGC p.1 hp.1 p.2 hp.2)
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_Icc.prod (hP i)) fun i =>
        (hF i).congr fun p hp => hGP i p.1 p.2 hp.2) (isClosed_Icc.prod hC)
          (isClosed_iUnion_of_finite fun i => isClosed_Icc.prod (hP i))
  · rintro s hs x (hx | hx)
    · rw [hGC s hs x hx]
      exact Or.inl hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hGP i s x hi]
      exact Or.inr (mem_iUnion.2 ⟨i, hFP i s hs x hi⟩)
  · rintro x (hx | hx)
    · rw [hGC 0 h0 x hx, hGC 1 h1 x hx]
      exact ⟨rfl, Or.inl hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hGP i 0 x hi, hGP i 1 x hi]
      exact ⟨(hF1 i x hi).1, Or.inr (mem_iUnion.2 ⟨i, (hF1 i x hi).2⟩)⟩
  · rintro s hs x (hx | hx)
    · exact hGC s hs x hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hGP i s x (hB i hi)]
      exact hFB i s hs x hi

/-- A strong deformation retract in terms of homotopies: the identity of `X` is homotopic to a map
into `A`, relative to `A`. -/
theorem IsRetract.exists_homotopicRel {A X : Set M} (h : IsRetract A X) :
    ∃ r : C(X, X), (∀ x, (r x : M) ∈ A) ∧
      (ContinuousMap.id X).HomotopicRel r ((↑) ⁻¹' A) := by
  obtain ⟨hAX, F, hF, hFX, hF1, hFA⟩ := h
  set G : C(unitInterval × X, X) := ⟨fun p => ⟨F (p.1, p.2), hFX _ p.1.2 _ p.2.2⟩, by
    refine Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩) _⟩
  refine ⟨⟨fun x => G (1, x), by fun_prop⟩, fun x => (hF1 x x.2).2,
    ⟨⟨⟨G, fun x => ?_, fun x => rfl⟩, fun t x hx => ?_⟩⟩⟩
  · exact Subtype.ext (hF1 x x.2).1
  · exact Subtype.ext (hFA t t.2 x hx)

end Checks.Spine
