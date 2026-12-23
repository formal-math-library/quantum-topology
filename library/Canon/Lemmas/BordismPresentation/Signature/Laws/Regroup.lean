/-
Regrouping three manifolds glued along pieces of their boundaries.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.CylinderBall

/-!
# Regrouping iterated gluings

Three manifolds glued along two pieces of their boundaries give, in either grouping, two spaces
which are homeomorphic by a map matching the three pieces.  On the images of the interiors of the
pieces, a dense set, this map is an orientation preserving local diffeomorphism; nothing is said
at the creases.

## Main results

* `BordismPresentation.Signature.exists_homeomorph_regroup`: the two groupings.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- Three pieces whose maps to two spaces cover them and identify the same points give
homeomorphic spaces. -/
theorem exists_homeomorph_of_three {A B C L R : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace L] [T2Space L] [TopologicalSpace R] [T2Space R]
    {k₁ : A → L} {k₂ : B → L} {k₃ : C → L} {k₁' : A → R} {k₂' : B → R} {k₃' : C → R}
    (hc : Continuous k₁ ∧ Continuous k₂ ∧ Continuous k₃)
    (hc' : Continuous k₁' ∧ Continuous k₂' ∧ Continuous k₃')
    (hi : Injective k₁ ∧ Injective k₂ ∧ Injective k₃)
    (hi' : Injective k₁' ∧ Injective k₂' ∧ Injective k₃')
    (hcov : range k₁ ∪ range k₂ ∪ range k₃ = univ)
    (hcov' : range k₁' ∪ range k₂' ∪ range k₃' = univ)
    (h₁₂ : ∀ a b, k₁ a = k₂ b ↔ k₁' a = k₂' b) (h₂₃ : ∀ b c, k₂ b = k₃ c ↔ k₂' b = k₃' c)
    (h₁₃ : ∀ a c, k₁ a = k₃ c ↔ k₁' a = k₃' c) :
    ∃ Φ : L ≃ₜ R, (∀ a, Φ (k₁ a) = k₁' a) ∧ (∀ b, Φ (k₂ b) = k₂' b) ∧
      ∀ c, Φ (k₃ c) = k₃' c := by
  let p : (A ⊕ B) ⊕ C → L := Sum.elim (Sum.elim k₁ k₂) k₃
  let q : (A ⊕ B) ⊕ C → R := Sum.elim (Sum.elim k₁' k₂') k₃'
  have hps : Surjective p := fun l => by
    rcases hcov.ge (mem_univ l) with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩
    exacts [⟨.inl (.inl a), rfl⟩, ⟨.inl (.inr b), rfl⟩, ⟨.inr c, rfl⟩]
  have hqs : Surjective q := fun r => by
    rcases hcov'.ge (mem_univ r) with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩
    exacts [⟨.inl (.inl a), rfl⟩, ⟨.inl (.inr b), rfl⟩, ⟨.inr c, rfl⟩]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_apply_eq_iff ((hc.1.sumElim hc.2.1).sumElim hc.2.2)
    ((hc'.1.sumElim hc'.2.1).sumElim hc'.2.2) hps hqs fun u v => by
      rcases u with (a | b) | c <;> rcases v with (a' | b') | c' <;>
        simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [hi.1.eq_iff.trans hi'.1.eq_iff.symm, h₁₂ _ _, h₁₃ _ _,
        eq_comm.trans ((h₁₂ _ _).trans eq_comm), hi.2.1.eq_iff.trans hi'.2.1.eq_iff.symm,
        h₂₃ _ _, eq_comm.trans ((h₁₃ _ _).trans eq_comm),
        eq_comm.trans ((h₂₃ _ _).trans eq_comm), hi.2.2.eq_iff.trans hi'.2.2.eq_iff.symm]
  exact ⟨Φ, fun a => hΦ (.inl (.inl a)), fun b => hΦ (.inl (.inr b)), fun c => hΦ (.inr c)⟩

section Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [ChartedSpace H A] [ChartedSpace H B] [ChartedSpace H X]
  [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 X]
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]

omit [IsManifold I 1 A] [TopologicalSpace F] in
/-- An interior point is not on a face in the boundary. -/
theorem notMem_zero_of_interior {c : EuclideanHalfSpace 1 × F → A}
    (hc : ∀ y, c (halfLineMk 0, y) ∈ I.boundary A) {a : A} (ha : I.IsInteriorPoint a) :
    a ∉ c '' {p | p.1.1 0 = 0} := by
  rintro ⟨⟨t, y⟩, ht, rfl⟩
  obtain rfl : t = halfLineMk 0 := by
    rw [← halfLineMk_coord t]
    exact congrArg halfLineMk ht
  exact Set.disjoint_left.1 I.disjoint_interior_boundary ha (hc y)

variable {oA : Orientation I A} {oB : Orientation I B} {oX : Orientation I X}

/-- A map which carries one inclusion to another is an orientation preserving local
diffeomorphism where both are. -/
theorem matched_of_comp {j : A → B} {j' : A → X} {Φ : B → X} (h : ∀ a, Φ (j a) = j' a) {a : A}
    (hj : IsLocalDiffeomorphAt I I ∞ j a ∧ oA.PreservesAt oB j a)
    (hj' : IsLocalDiffeomorphAt I I ∞ j' a ∧ oA.PreservesAt oX j' a) :
    IsLocalDiffeomorphAt I I ∞ Φ (j a) ∧ oB.PreservesAt oX Φ (j a) := by
  have hΦ := isLocalDiffeomorphAt_of_eventually_comp_eq hj.1 hj'.1 (Filter.Eventually.of_forall h)
  exact ⟨hΦ, Orientation.PreservesAt.of_comp_right hj.2
    (by rw [show Φ ∘ j = j' from funext h]; exact hj'.2) (hΦ.mdifferentiableAt (by simp))
    (hj.1.mdifferentiableAt (by simp))⟩

/-- Orientation preserving local diffeomorphisms compose. -/
theorem matched_comp {j : A → B} {k : B → X} {a : A}
    (hj : IsLocalDiffeomorphAt I I ∞ j a ∧ oA.PreservesAt oB j a)
    (hk : IsLocalDiffeomorphAt I I ∞ k (j a) ∧ oB.PreservesAt oX k (j a)) :
    IsLocalDiffeomorphAt I I ∞ (k ∘ j) a ∧ oA.PreservesAt oX (k ∘ j) a :=
  ⟨hj.1.comp _ _ hk.1, hk.2.comp hj.2 (hk.1.mdifferentiableAt (by simp))
    (hj.1.mdifferentiableAt (by simp))⟩

variable {C L R AB BC : Type} [TopologicalSpace C] [TopologicalSpace L] [TopologicalSpace R]
  [TopologicalSpace AB] [TopologicalSpace BC]
  [ChartedSpace H C] [ChartedSpace H L] [ChartedSpace H R] [ChartedSpace H AB]
  [ChartedSpace H BC] [IsManifold I 1 C] [IsManifold I 1 L] [IsManifold I 1 R]
  [IsManifold I 1 AB] [IsManifold I 1 BC]
  {G : Type} [TopologicalSpace G] [ChartedSpace H' G]
  {oC : Orientation I C} {oL : Orientation I L} {oR : Orientation I R}
  {oAB : Orientation I AB} {oBC : Orientation I BC}

/-- **Regrouping.**  `A`, `B` glued along `F` and then `C` along `G` is homeomorphic to `A` glued
along `F` to `B`, `C` glued along `G`, by a map which matches the three pieces and is an
orientation preserving local diffeomorphism at the points of a dense set.  The faces lie on the
boundaries, and in the intermediate gluings they are the images of those of `B`. -/
theorem exists_homeomorph_regroup [CompactSpace A] [CompactSpace B] [CompactSpace C]
    [T2Space L] [T2Space R]
    {cA : EuclideanHalfSpace 1 × F → A} {cBF : EuclideanHalfSpace 1 × F → B}
    {cBG : EuclideanHalfSpace 1 × G → B} {cC : EuclideanHalfSpace 1 × G → C}
    {cAB : EuclideanHalfSpace 1 × G → AB} {cBC : EuclideanHalfSpace 1 × F → BC}
    {b₁ : A → AB} {b₂ : B → AB} {d₁ : AB → L} {d₂ : C → L}
    {b₁' : B → BC} {b₂' : C → BC} {d₁' : A → R} {d₂' : BC → R}
    (hAB : IsPieceGluing I J cA cBF oA oB oAB b₁ b₂)
    (hL : IsPieceGluing I J cAB cC oAB oC oL d₁ d₂)
    (hBC : IsPieceGluing I J cBG cC oB oC oBC b₁' b₂')
    (hR : IsPieceGluing I J cA cBC oA oBC oR d₁' d₂')
    (eAB : ∀ y, cAB (halfLineMk 0, y) = b₂ (cBG (halfLineMk 0, y)))
    (eBC : ∀ y, cBC (halfLineMk 0, y) = b₁' (cBF (halfLineMk 0, y)))
    (hA₀ : ∀ y, cA (halfLineMk 0, y) ∈ I.boundary A)
    (hBF₀ : ∀ y, cBF (halfLineMk 0, y) ∈ I.boundary B)
    (hBG₀ : ∀ y, cBG (halfLineMk 0, y) ∈ I.boundary B)
    (hC₀ : ∀ y, cC (halfLineMk 0, y) ∈ I.boundary C) :
    ∃ Φ : L ≃ₜ R, (∀ a, Φ (d₁ (b₁ a)) = d₁' a) ∧ (∀ b, Φ (d₁ (b₂ b)) = d₂' (b₁' b)) ∧
      (∀ c, Φ (d₂ c) = d₂' (b₂' c)) ∧
      ∃ D : Set L, Dense D ∧
        ∀ x ∈ D, IsLocalDiffeomorphAt I I ∞ Φ x ∧ oL.PreservesAt oR Φ x := by
  obtain ⟨⟨hb₁, hb₂⟩, ⟨hb₁i, hb₂i⟩, ⟨hbcov, hbiff⟩, hbl₁, hbl₂, -⟩ := hAB
  obtain ⟨⟨hd₁, hd₂⟩, ⟨hd₁i, hd₂i⟩, ⟨hdcov, hdiff⟩, hdl₁, hdl₂, -⟩ := hL
  obtain ⟨⟨hb₁', hb₂'⟩, ⟨hb₁i', hb₂i'⟩, ⟨hbcov', hbiff'⟩, hbl₁', hbl₂', -⟩ := hBC
  obtain ⟨⟨hd₁', hd₂'⟩, ⟨hd₁i', hd₂i'⟩, ⟨hdcov', hdiff'⟩, hdl₁', hdl₂', -⟩ := hR
  have hcov : range (d₁ ∘ b₁) ∪ range (d₁ ∘ b₂) ∪ range d₂ = univ := by
    rw [range_comp, range_comp, ← image_union, hbcov, image_univ, hdcov]
  have hcov' : range d₁' ∪ range (d₂' ∘ b₁') ∪ range (d₂' ∘ b₂') = univ := by
    rw [union_assoc, range_comp d₂', range_comp d₂', ← image_union, hbcov', image_univ, hdcov']
  -- the three relations, the same in both groupings
  have h₁₂ : ∀ a b, d₁ (b₁ a) = d₁ (b₂ b) ↔ d₁' a = d₂' (b₁' b) := fun a b => by
    rw [hd₁i.eq_iff, hbiff, hdiff']
    refine exists_congr fun y => and_congr_right' ?_
    rw [eBC, hb₁i'.eq_iff]
  have h₂₃ : ∀ b c, d₁ (b₂ b) = d₂ c ↔ d₂' (b₁' b) = d₂' (b₂' c) := fun b c => by
    rw [hdiff, hd₂i'.eq_iff, hbiff']
    refine exists_congr fun y => and_congr_left' ?_
    rw [eAB, hb₂i.eq_iff]
  have h₁₃ : ∀ a c, d₁ (b₁ a) = d₂ c ↔ d₁' a = d₂' (b₂' c) := fun a c => by
    rw [hdiff, hdiff']
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [eAB] at hz
      obtain ⟨y, rfl, hy⟩ := (hbiff _ _).1 hz
      exact ⟨y, rfl, by rw [eBC, ← hy]; exact ((hbiff' _ _).2 ⟨z, rfl, rfl⟩).symm⟩
    · rintro ⟨y, rfl, hy⟩
      rw [eBC] at hy
      obtain ⟨z, hz, rfl⟩ := (hbiff' _ _).1 hy.symm
      exact ⟨z, by rw [eAB]; exact (hbiff _ _).2 ⟨y, rfl, hz.symm⟩, rfl⟩
  obtain ⟨Φ, e₁, e₂, e₃⟩ := exists_homeomorph_of_three
    ⟨hd₁.comp hb₁, hd₁.comp hb₂, hd₂⟩ ⟨hd₁', hd₂'.comp hb₁', hd₂'.comp hb₂'⟩
    ⟨hd₁i.comp hb₁i, hd₁i.comp hb₂i, hd₂i⟩ ⟨hd₁i', hd₂i'.comp hb₁i', hd₂i'.comp hb₂i'⟩
    hcov hcov' h₁₂ h₂₃ h₁₃
  refine ⟨Φ, e₁, e₂, e₃, (d₁ ∘ b₁) '' I.interior A ∪ (d₁ ∘ b₂) '' I.interior B ∪
    d₂ '' I.interior C, fun x => ?_, ?_⟩
  · rcases hcov.ge (mem_univ x) with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩
    · exact closure_mono (subset_union_left.trans subset_union_left)
        (image_closure_subset_closure_image (hd₁.comp hb₁) ⟨a, I.dense_interior a, rfl⟩)
    · exact closure_mono (subset_union_right.trans subset_union_left)
        (image_closure_subset_closure_image (hd₁.comp hb₂) ⟨b, I.dense_interior b, rfl⟩)
    · exact closure_mono subset_union_right
        (image_closure_subset_closure_image hd₂ ⟨c, I.dense_interior c, rfl⟩)
  rintro _ ((⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨c, hc, rfl⟩)
  · refine matched_of_comp e₁ (matched_comp (hbl₁ a (notMem_zero_of_interior hA₀ ha))
      (hdl₁ _ ?_)) (hdl₁' a (notMem_zero_of_interior hA₀ ha))
    rintro ⟨⟨t, y⟩, ht, hy⟩
    obtain rfl : t = halfLineMk 0 := by
      rw [← halfLineMk_coord t]
      exact congrArg halfLineMk ht
    rw [eAB] at hy
    obtain ⟨z, rfl, -⟩ := (hbiff _ _).1 hy.symm
    exact Set.disjoint_left.1 I.disjoint_interior_boundary ha (hA₀ z)
  · refine matched_of_comp e₂ (matched_comp (hbl₂ b (notMem_zero_of_interior hBF₀ hb))
      (hdl₁ _ ?_)) (matched_comp (hbl₁' b (notMem_zero_of_interior hBG₀ hb)) (hdl₂' _ ?_))
    · rintro ⟨⟨t, y⟩, ht, hy⟩
      obtain rfl : t = halfLineMk 0 := by
        rw [← halfLineMk_coord t]
        exact congrArg halfLineMk ht
      rw [eAB] at hy
      exact notMem_zero_of_interior hBG₀ hb ⟨_, ht, hb₂i hy⟩
    · rintro ⟨⟨t, y⟩, ht, hy⟩
      obtain rfl : t = halfLineMk 0 := by
        rw [← halfLineMk_coord t]
        exact congrArg halfLineMk ht
      rw [eBC] at hy
      exact notMem_zero_of_interior hBF₀ hb ⟨_, ht, hb₁i' hy⟩
  · refine matched_of_comp e₃ (hdl₂ c (notMem_zero_of_interior hC₀ hc))
      (matched_comp (hbl₂' c (notMem_zero_of_interior hC₀ hc)) (hdl₂' _ ?_))
    rintro ⟨⟨t, y⟩, ht, hy⟩
    obtain rfl : t = halfLineMk 0 := by
      rw [← halfLineMk_coord t]
      exact congrArg halfLineMk ht
    rw [eBC] at hy
    obtain ⟨z, -, rfl⟩ := (hbiff' _ _).1 hy
    exact Set.disjoint_left.1 I.disjoint_interior_boundary hc (hC₀ z)

end Manifolds

end BordismPresentation.Signature

end
