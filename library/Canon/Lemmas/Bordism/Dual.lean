/-
Duality in the bordism category: bent bordisms and the zigzag identities.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Category
import Canon.Bordism.Monoidal
import Canon.Bordism.Relabel
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duality in the bordism category

In the bordism category the manifold `M̄` (`M` with the opposite orientation) is dual to `M`:
the cylinder over `M`, read as a bordism `∅ → M ⊔ M̄` or as a bordism `M̄ ⊔ M → ∅`, gives the
coevaluation and the evaluation, and the two zigzag identities hold.

## Zigzag identities for gluings

Let `X` be a gluing of `W₁ : M → N` and `W₂ : N → P`.  Bend the incoming end of `W₂` to the
outgoing side, and the outgoing end of `W₁` to the incoming side.  Then `X`, read as a bordism
from `∅ ⊔ M` to `P ⊔ ∅`, is a gluing of `W₂.bendIn ⊔ C : ∅ ⊔ M → (P ⊔ N̄) ⊔ M` and
`D ⊔ W₁.bendOut : P ⊔ (N̄ ⊔ M) → P ⊔ ∅`, where `C` and `D` are units for gluing on the two
sides (`BordismB.IsGluing.zigzag`).  The same holds for the bordisms read backwards
(`BordismB.IsGluing.zigzag_mate`).  Both proofs only use what a gluing is.

## The cylinder

The cylinder over `M` read backwards is the cylinder over `M̄`, up to equivalence: the reflection
`(t, x) ↦ (1 - t, x)` of `[0, 1] × M` exchanges the standard collars of the two ends
(`BordismB.mate_cylinder_equiv`).  With the unit laws this gives the two zigzag identities for the
bent cylinders, on representatives (`BordismB.exists_isGluing_zigzag_cylinder`,
`BordismB.exists_isGluing_zigzag_mate_cylinder`) and on classes of bordisms (`BordismB.Hom.zigzag`,
`BordismB.Hom.zigzag_mate`), where the associativity and unit isomorphisms of the disjoint union
are the classes of the bordisms attached to the diffeomorphisms
`ClosedOrientedManifold.sumAssoc`, `ClosedOrientedManifold.emptySum` and
`ClosedOrientedManifold.sumEmpty`.

## Rigidity

The two zigzag identities are the axioms of an exact pairing between `M` and `M̄` in the monoidal
bordism category (`BordismB.ClosedOrientedManifold.exactPairing`).  Hence every object has a right
dual, and, the category being symmetric, a left dual: the bordism category is rigid
(`BordismB.ClosedOrientedManifold.rigidCategory`).
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold CategoryTheory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace IsGluing

section Zigzag

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {C : BordismB M M}
  {D : BordismB P P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {a₁ : C.carrier → W₁.carrier} {a₂ : W₁.carrier → W₁.carrier}
  {b₁ : W₂.carrier → W₂.carrier} {b₂ : D.carrier → W₂.carrier}

/-- The bicollar of the two bent pieces of a gluing: over `P` and over `M` it is the bicollar of
the unit gluings, and over `N` it is the bicollar of the gluing read backwards. -/
theorem bicollar_zigzag (W₁ : BordismB M N) (W₂ : BordismB N P) (C : BordismB M M) (D : BordismB P P)
    {Y : Type*} (j₁ : W₁.carrier → Y) (j₂ : W₂.carrier → Y)
    (a₁ : C.carrier → W₁.carrier) (a₂ : W₁.carrier → W₁.carrier)
    (b₁ : W₂.carrier → W₂.carrier) (b₂ : D.carrier → W₂.carrier) :
    bicollar ((W₂.bendIn.sum C).relabelOut (sumAssoc P N.reverse M)
        (preserves_sumAssoc P N.reverse M)) (D.sum W₁.bendOut)
        (Sum.elim (j₂ ∘ b₁) (j₁ ∘ a₁)) (Sum.elim (j₂ ∘ b₂) (j₁ ∘ a₂)) =
      Manifold.elimCollar (j₂ ∘ bicollar W₂ D b₁ b₂)
        (Manifold.elimCollar (bicollar W₂.reverse W₁.reverse (j₂ ∘ b₁) (j₁ ∘ a₂))
          (j₁ ∘ bicollar C W₁ a₁ a₂)) := by
  funext p
  obtain ⟨s, z | y | x⟩ := p
  · change _ = j₂ (bicollar W₂ D b₁ b₂ (s, z))
    unfold bicollar
    split_ifs <;> rfl
  · change _ = bicollar W₂.reverse W₁.reverse (j₂ ∘ b₁) (j₁ ∘ a₂) (s, y)
    unfold bicollar
    split_ifs <;> rfl
  · change _ = j₁ (bicollar C W₁ a₁ a₂ (s, x))
    unfold bicollar
    split_ifs <;> rfl

/-- **First zigzag identity, for gluings.**  Let `X` be a gluing of `W₁ : M → N` and
`W₂ : N → P`, let `C` be a left unit for `W₁` and `D` a right unit for `W₂`.  Then `X`, read as
a bordism from `∅ ⊔ M` to `P ⊔ ∅`, is a gluing of `W₂.bendIn ⊔ C` and `D ⊔ W₁.bendOut` along
`P ⊔ (N̄ ⊔ M)`. -/
theorem zigzag (h : IsGluing W₁ W₂ X j₁ j₂) (hC : IsGluing C W₁ W₁ a₁ a₂)
    (hD : IsGluing W₂ D W₂ b₁ b₂) :
    IsGluing
      ((W₂.bendIn.sum C).relabelOut (sumAssoc P N.reverse M) (preserves_sumAssoc P N.reverse M))
      (D.sum W₁.bendOut)
      ((X.relabelIn (emptySum M) (preserves_emptySum M)).relabelOut (sumEmpty P).symm
        (preserves_symm (sumEmpty P) (preserves_sumEmpty P)))
      (Sum.elim (j₂ ∘ b₁) (j₁ ∘ a₁)) (Sum.elim (j₂ ∘ b₂) (j₁ ∘ a₂)) := by
  -- the seam sets of the two bent pieces
  have hL₂ : ∀ w : W₂.carrier, (Sum.inl w : W₂.carrier ⊕ C.carrier) ∉
      ((W₂.bendIn.sum C).relabelOut (sumAssoc P N.reverse M)
        (preserves_sumAssoc P N.reverse M)).outCollar '' {p | p.1.1 0 = 0} →
      w ∉ W₂.outCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    constructor
    · rintro ⟨⟨t, z⟩, ht, hz⟩
      exact hw ⟨(t, Sum.inl z), ht, congrArg Sum.inl hz⟩
    · rintro ⟨⟨t, y⟩, ht, hy⟩
      exact hw ⟨(t, Sum.inr (Sum.inl y)), ht, congrArg Sum.inl hy⟩
  have hLC : ∀ c : C.carrier, (Sum.inr c : W₂.carrier ⊕ C.carrier) ∉
      ((W₂.bendIn.sum C).relabelOut (sumAssoc P N.reverse M)
        (preserves_sumAssoc P N.reverse M)).outCollar '' {p | p.1.1 0 = 0} →
      c ∉ C.outCollar '' {p | p.1.1 0 = 0} := by
    rintro c hc ⟨⟨t, x⟩, ht, hx⟩
    exact hc ⟨(t, Sum.inr (Sum.inr x)), ht, congrArg Sum.inr hx⟩
  have hRD : ∀ d : D.carrier, (Sum.inl d : D.carrier ⊕ W₁.carrier) ∉
      (D.sum W₁.bendOut).inCollar '' {p | p.1.1 0 = 0} →
      d ∉ D.inCollar '' {p | p.1.1 0 = 0} := by
    rintro d hd ⟨⟨t, z⟩, ht, hz⟩
    exact hd ⟨(t, Sum.inl z), ht, congrArg Sum.inl hz⟩
  have hR₁ : ∀ w : W₁.carrier, (Sum.inr w : D.carrier ⊕ W₁.carrier) ∉
      (D.sum W₁.bendOut).inCollar '' {p | p.1.1 0 = 0} →
      w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W₁.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    constructor
    · rintro ⟨⟨t, y⟩, ht, hy⟩
      exact hw ⟨(t, Sum.inr (Sum.inl y)), ht, congrArg Sum.inr hy⟩
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      exact hw ⟨(t, Sum.inr (Sum.inr x)), ht, congrArg Sum.inr hx⟩
  -- the units fix the boundary they do not touch
  have hb₁ : ∀ w : W₂.carrier, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      b₁ w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw hbw =>
    hw ((hD.left_mem_inSeam_iff w).1 hbw)
  have ha₂ : ∀ w : W₁.carrier, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      a₂ w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w hw haw =>
    hw ((hC.right_mem_outSeam_iff w).1 haw)
  have hb₂ : ∀ d : D.carrier, b₂ d ∉ W₂.inCollar '' {p | p.1.1 0 = 0} :=
    hD.right_not_mem_inSeam
  have ha₁ : ∀ c : C.carrier, a₁ c ∉ W₁.outCollar '' {p | p.1.1 0 = 0} :=
    hC.left_not_mem_outSeam
  -- the two cross cases never meet
  have hne₁ : ∀ (w : W₂.carrier) (c : C.carrier), j₂ (b₁ w) ≠ j₁ (a₁ c) := by
    intro w c hwc
    obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hwc.symm
    exact ha₁ c ((mem_image_collar_zero_iff _ _).2 ⟨y, hy⟩)
  have hne₂ : ∀ (d : D.carrier) (w : W₁.carrier), j₂ (b₂ d) ≠ j₁ (a₂ w) := by
    intro d w hdw
    obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hdw.symm
    exact hb₂ d ((mem_image_collar_zero_iff _ _).2 ⟨y, hy⟩)
  -- the bicollar over the three parts of the seam
  have hbic : ∀ q : P.carrier ⊕ (N.carrier ⊕ M.carrier),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (Manifold.elimCollar (j₂ ∘ bicollar W₂ D b₁ b₂)
          (Manifold.elimCollar (bicollar W₂.reverse W₁.reverse (j₂ ∘ b₁) (j₁ ∘ a₂))
            (j₁ ∘ bicollar C W₁ a₁ a₂))) (0, q) := by
    intro q
    rcases q with z | y | x
    · -- over `P`: the bicollar of the right unit gluing, followed by `j₂`
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inl ?_
      refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hD.isLocalDiffeomorphAt_bicollar z) ?_
      rw [hD.bicollar_zero z]
      exact h.isLocalDiffeomorphAt_right _ (hb₁ _ (W₂.outCollar_notMem_image_inCollar _ _))
    · -- over `N`: the bicollar of the gluing read backwards
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inr
        (Manifold.isLocalDiffeomorphAt_elimCollar_inl ?_)
      obtain ⟨ε, hε, hin⟩ := hD.exists_inCollar
      obtain ⟨ε', hε', hout⟩ := hC.exists_outCollar
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h.reverse.isLocalDiffeomorphAt_bicollar y) ?_
      have hev : ∀ᶠ p : ℝ × N.carrier in 𝓝 ((0 : ℝ), y), -ε < p.1 ∧ p.1 < ε' :=
        continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) hε')
      filter_upwards [hev] with p hp
      by_cases hle : p.1 ≤ 0
      · have e1 : bicollar W₂.reverse W₁.reverse (X := X.carrier) j₂ j₁ p =
            j₂ (W₂.inCollar (Manifold.halfLineMk (-p.1), p.2)) := if_pos hle
        have e2 : bicollar W₂.reverse W₁.reverse (j₂ ∘ b₁) (j₁ ∘ a₂) p =
            j₂ (b₁ (W₂.inCollar (Manifold.halfLineMk (-p.1), p.2))) := if_pos hle
        have e3 : ((Manifold.halfLineMk (-p.1)).1 0 : ℝ) < ε := by
          rw [Manifold.halfLineMk_val_zero]
          exact max_lt (by linarith [hp.1]) hε
        exact e1.trans ((congrArg j₂ (hin (Manifold.halfLineMk (-p.1), p.2) e3).symm).trans
          e2.symm)
      · have e1 : bicollar W₂.reverse W₁.reverse (X := X.carrier) j₂ j₁ p =
            j₁ (W₁.outCollar (Manifold.halfLineMk p.1, p.2)) := if_neg hle
        have e2 : bicollar W₂.reverse W₁.reverse (j₂ ∘ b₁) (j₁ ∘ a₂) p =
            j₁ (a₂ (W₁.outCollar (Manifold.halfLineMk p.1, p.2))) := if_neg hle
        have e3 : ((Manifold.halfLineMk p.1).1 0 : ℝ) < ε' := by
          rw [Manifold.halfLineMk_val_zero]
          exact max_lt hp.2 hε'
        exact e1.trans ((congrArg j₁ (hout (Manifold.halfLineMk p.1, p.2) e3).symm).trans
          e2.symm)
    · -- over `M`: the bicollar of the left unit gluing, followed by `j₁`
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inr
        (Manifold.isLocalDiffeomorphAt_elimCollar_inr ?_)
      refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hC.isLocalDiffeomorphAt_bicollar x) ?_
      rw [hC.bicollar_zero x]
      exact h.isLocalDiffeomorphAt_left _ (ha₁ _)
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (h.continuous_right.comp hD.continuous_left).sumElim
      (h.continuous_left.comp hC.continuous_left)
  · exact (h.continuous_right.comp hD.continuous_right).sumElim
      (h.continuous_left.comp hC.continuous_right)
  · exact (h.injective_right.comp hD.injective_left).sumElim
      (h.injective_left.comp hC.injective_left) hne₁
  · exact (h.injective_right.comp hD.injective_right).sumElim
      (h.injective_left.comp hC.injective_right) hne₂
  · refine Set.eq_univ_of_forall fun x => ?_
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hw : w ∈ range a₁ ∪ range a₂ := hC.range_union ▸ mem_univ w
      rcases hw with ⟨c, rfl⟩ | ⟨w', rfl⟩
      · exact Or.inl ⟨Sum.inr c, rfl⟩
      · exact Or.inr ⟨Sum.inr w', rfl⟩
    · have hw : w ∈ range b₁ ∪ range b₂ := hD.range_union ▸ mem_univ w
      rcases hw with ⟨w', rfl⟩ | ⟨d, rfl⟩
      · exact Or.inl ⟨Sum.inl w', rfl⟩
      · exact Or.inr ⟨Sum.inl d, rfl⟩
  · rintro (w | c) (d | w')
    · -- a point of `W₂` and a point of `D`: the seam over `P`
      constructor
      · intro hwd
        obtain ⟨z, rfl, rfl⟩ := (hD.eq_iff w d).1 (h.injective_right hwd)
        exact ⟨Sum.inl z, rfl, rfl⟩
      · rintro ⟨z | y | x, h1, h2⟩
        · exact congrArg j₂ ((hD.eq_iff w d).2 ⟨z, Sum.inl_injective h1, Sum.inl_injective h2⟩)
        · exact absurd h2 Sum.inl_ne_inr
        · exact absurd h1 Sum.inl_ne_inr
    · -- a point of `W₂` and a point of `W₁`: the seam over `N`
      constructor
      · intro hww
        obtain ⟨y, hy₁, hy₂⟩ := (h.eq_iff (a₂ w') (b₁ w)).1 hww.symm
        refine ⟨Sum.inr (Sum.inl y), congrArg Sum.inl ?_, congrArg Sum.inr ?_⟩
        · exact hD.injective_left (hy₂.trans (hD.inCollar_zero y).symm)
        · exact hC.injective_right (hy₁.trans (hC.outCollar_zero y).symm)
      · rintro ⟨z | y | x, h1, h2⟩
        · exact absurd h2 Sum.inr_ne_inl
        · have e1 : w = W₂.inCollar (Manifold.halfLineMk 0, y) := Sum.inl_injective h1
          have e2 : w' = W₁.outCollar (Manifold.halfLineMk 0, y) := Sum.inr_injective h2
          change j₂ (b₁ w) = j₁ (a₂ w')
          rw [e1, e2]
          exact ((congrArg j₂ (hD.inCollar_zero y)).trans (h.seam y).symm).trans
            (congrArg j₁ (hC.outCollar_zero y)).symm
        · exact absurd h1 Sum.inl_ne_inr
    · -- a point of `C` and a point of `D` never meet
      constructor
      · intro hcd
        exact absurd hcd.symm (fun hcd' => by
          obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hcd'.symm
          exact ha₁ c ((mem_image_collar_zero_iff _ _).2 ⟨y, hy⟩))
      · rintro ⟨z | y | x, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · exact absurd h1 Sum.inr_ne_inl
        · exact absurd h2 Sum.inl_ne_inr
    · -- a point of `C` and a point of `W₁`: the seam over `M`
      constructor
      · intro hcw
        obtain ⟨x, rfl, rfl⟩ := (hC.eq_iff c w').1 (h.injective_left hcw)
        exact ⟨Sum.inr (Sum.inr x), rfl, rfl⟩
      · rintro ⟨z | y | x, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · exact absurd h1 Sum.inr_ne_inl
        · exact congrArg j₁ ((hC.eq_iff c w').2 ⟨x, Sum.inr_injective h1, Sum.inr_injective h2⟩)
  · rintro (w | c) hw
    · obtain ⟨hw₁, hw₂⟩ := hL₂ w hw
      exact isLocalDiffeomorphAt_comp_inl_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hD.isLocalDiffeomorphAt_left w hw₁) (h.isLocalDiffeomorphAt_right (b₁ w) (hb₁ w hw₂)))
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hC.isLocalDiffeomorphAt_left c (hLC c hw)) (h.isLocalDiffeomorphAt_left (a₁ c) (ha₁ c)))
  · rintro (w | c) hw
    · obtain ⟨hw₁, hw₂⟩ := hL₂ w hw
      exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((h.preservesAt_right (b₁ w) (hb₁ w hw₂)).comp (hD.preservesAt_left w hw₁)
          ((h.isLocalDiffeomorphAt_right (b₁ w) (hb₁ w hw₂)).mdifferentiableAt (by simp))
          ((hD.isLocalDiffeomorphAt_left w hw₁).mdifferentiableAt (by simp)))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((h.preservesAt_left (a₁ c) (ha₁ c)).comp (hC.preservesAt_left c (hLC c hw))
          ((h.isLocalDiffeomorphAt_left (a₁ c) (ha₁ c)).mdifferentiableAt (by simp))
          ((hC.isLocalDiffeomorphAt_left c (hLC c hw)).mdifferentiableAt (by simp)))
  · rintro (d | w) hw
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hD.isLocalDiffeomorphAt_right d (hRD d hw)) (h.isLocalDiffeomorphAt_right (b₂ d) (hb₂ d)))
    · obtain ⟨hw₁, hw₂⟩ := hR₁ w hw
      exact isLocalDiffeomorphAt_comp_inr_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hC.isLocalDiffeomorphAt_right w hw₂) (h.isLocalDiffeomorphAt_left (a₂ w) (ha₂ w hw₁)))
  · rintro (d | w) hw
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((h.preservesAt_right (b₂ d) (hb₂ d)).comp (hD.preservesAt_right d (hRD d hw))
          ((h.isLocalDiffeomorphAt_right (b₂ d) (hb₂ d)).mdifferentiableAt (by simp))
          ((hD.isLocalDiffeomorphAt_right d (hRD d hw)).mdifferentiableAt (by simp)))
    · obtain ⟨hw₁, hw₂⟩ := hR₁ w hw
      exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((h.preservesAt_left (a₂ w) (ha₂ w hw₁)).comp (hC.preservesAt_right w hw₂)
          ((h.isLocalDiffeomorphAt_left (a₂ w) (ha₂ w hw₁)).mdifferentiableAt (by simp))
          ((hC.isLocalDiffeomorphAt_right w hw₂).mdifferentiableAt (by simp)))
  · exact fun q => (bicollar_zigzag W₁ W₂ C D j₁ j₂ a₁ a₂ b₁ b₂).symm ▸ hbic q
  · obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hin'⟩ := hC.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, e | x⟩ hp
    · exact isEmptyElim e
    · exact (congrArg j₁ (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))).trans
        (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
  · obtain ⟨ε, hε, hout⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hout'⟩ := hD.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, z | e⟩ hp
    · exact (congrArg j₂ (hout' (t, z) (lt_of_lt_of_le hp (min_le_right _ _)))).trans
        (hout (t, z) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact isEmptyElim e

end Zigzag

section ZigzagMate

variable {L : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB L M} {X : BordismB L N}
  {A : BordismB N.reverse N.reverse} {B : BordismB L.reverse L.reverse}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {a₁ : A.carrier → W₁.carrier} {a₂ : W₁.carrier → W₁.carrier}
  {b₁ : W₂.carrier → W₂.carrier} {b₂ : B.carrier → W₂.carrier}

/-- The bicollar of the two bent pieces of a gluing, in the other order: over `N` and over `L`
it is the bicollar of the unit gluings, and over `M` it is the bicollar of the gluing. -/
theorem bicollar_zigzag_mate (W₁ : BordismB M N) (W₂ : BordismB L M)
    (A : BordismB N.reverse N.reverse) (B : BordismB L.reverse L.reverse)
    {Y : Type*} (j₁ : W₁.carrier → Y) (j₂ : W₂.carrier → Y)
    (a₁ : A.carrier → W₁.carrier) (a₂ : W₁.carrier → W₁.carrier)
    (b₁ : W₂.carrier → W₂.carrier) (b₂ : B.carrier → W₂.carrier) :
    bicollar ((A.sum W₂.bendIn).relabelOut (sumAssoc N.reverse M L.reverse).symm
        (preserves_sumAssoc_symm N.reverse M L.reverse)) (W₁.bendOut.sum B)
        (Sum.elim (j₁ ∘ a₁) (j₂ ∘ b₁)) (Sum.elim (j₁ ∘ a₂) (j₂ ∘ b₂)) =
      Manifold.elimCollar
        (Manifold.elimCollar (j₁ ∘ bicollar A W₁.mate a₁ a₂)
          (bicollar W₂ W₁ (j₂ ∘ b₁) (j₁ ∘ a₂)))
        (j₂ ∘ bicollar W₂.mate B b₁ b₂) := by
  funext p
  obtain ⟨s, (y | x) | z⟩ := p
  · change _ = j₁ (bicollar A W₁.mate a₁ a₂ (s, y))
    unfold bicollar
    split_ifs <;> rfl
  · change _ = bicollar W₂ W₁ (j₂ ∘ b₁) (j₁ ∘ a₂) (s, x)
    unfold bicollar
    split_ifs <;> rfl
  · change _ = j₂ (bicollar W₂.mate B b₁ b₂ (s, z))
    unfold bicollar
    split_ifs <;> rfl

/-- **Second zigzag identity, for gluings.**  Let `X` be a gluing of `W₂ : L → M` and
`W₁ : M → N`, let `A` be a left unit for the bordism `W₁` read backwards and `B` a right unit for
`W₂` read backwards.  Then `X` read backwards, as a bordism from `N̄ ⊔ ∅` to `∅ ⊔ L̄`, is a gluing
of `A ⊔ W₂.bendIn` and `W₁.bendOut ⊔ B` along `(N̄ ⊔ M) ⊔ L̄`. -/
theorem zigzag_mate (h : IsGluing W₂ W₁ X j₂ j₁) (hA : IsGluing A W₁.mate W₁.mate a₁ a₂)
    (hB : IsGluing W₂.mate B W₂.mate b₁ b₂) :
    IsGluing
      ((A.sum W₂.bendIn).relabelOut (sumAssoc N.reverse M L.reverse).symm
        (preserves_sumAssoc_symm N.reverse M L.reverse))
      (W₁.bendOut.sum B)
      ((X.mate.relabelIn (sumEmpty N.reverse) (preserves_sumEmpty N.reverse)).relabelOut
        (emptySum L.reverse).symm
        (preserves_symm (emptySum L.reverse) (preserves_emptySum L.reverse)))
      (Sum.elim (j₁ ∘ a₁) (j₂ ∘ b₁)) (Sum.elim (j₁ ∘ a₂) (j₂ ∘ b₂)) := by
  -- the seam sets of the two bent pieces
  have hLA : ∀ c : A.carrier, (Sum.inl c : A.carrier ⊕ W₂.carrier) ∉
      ((A.sum W₂.bendIn).relabelOut (sumAssoc N.reverse M L.reverse).symm
        (preserves_sumAssoc_symm N.reverse M L.reverse)).outCollar '' {p | p.1.1 0 = 0} →
      c ∉ A.outCollar '' {p | p.1.1 0 = 0} := by
    rintro c hc ⟨⟨t, y⟩, ht, hy⟩
    exact hc ⟨(t, Sum.inl (Sum.inl y)), ht, congrArg Sum.inl hy⟩
  have hL₂ : ∀ w : W₂.carrier, (Sum.inr w : A.carrier ⊕ W₂.carrier) ∉
      ((A.sum W₂.bendIn).relabelOut (sumAssoc N.reverse M L.reverse).symm
        (preserves_sumAssoc_symm N.reverse M L.reverse)).outCollar '' {p | p.1.1 0 = 0} →
      w ∉ W₂.outCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    constructor
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      exact hw ⟨(t, Sum.inl (Sum.inr x)), ht, congrArg Sum.inr hx⟩
    · rintro ⟨⟨t, z⟩, ht, hz⟩
      exact hw ⟨(t, Sum.inr z), ht, congrArg Sum.inr hz⟩
  have hR₁ : ∀ w : W₁.carrier, (Sum.inl w : W₁.carrier ⊕ B.carrier) ∉
      (W₁.bendOut.sum B).inCollar '' {p | p.1.1 0 = 0} →
      w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W₁.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    constructor
    · rintro ⟨⟨t, y⟩, ht, hy⟩
      exact hw ⟨(t, Sum.inl (Sum.inl y)), ht, congrArg Sum.inl hy⟩
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      exact hw ⟨(t, Sum.inl (Sum.inr x)), ht, congrArg Sum.inl hx⟩
  have hRB : ∀ d : B.carrier, (Sum.inr d : W₁.carrier ⊕ B.carrier) ∉
      (W₁.bendOut.sum B).inCollar '' {p | p.1.1 0 = 0} →
      d ∉ B.inCollar '' {p | p.1.1 0 = 0} := by
    rintro d hd ⟨⟨t, z⟩, ht, hz⟩
    exact hd ⟨(t, Sum.inr z), ht, congrArg Sum.inr hz⟩
  -- the units fix the boundary they do not touch
  have hb₁ : ∀ w : W₂.carrier, w ∉ W₂.outCollar '' {p | p.1.1 0 = 0} →
      b₁ w ∉ W₂.outCollar '' {p | p.1.1 0 = 0} := fun w hw hbw =>
    hw ((hB.left_mem_inSeam_iff w).1 hbw)
  have ha₂ : ∀ w : W₁.carrier, w ∉ W₁.inCollar '' {p | p.1.1 0 = 0} →
      a₂ w ∉ W₁.inCollar '' {p | p.1.1 0 = 0} := fun w hw haw =>
    hw ((hA.right_mem_outSeam_iff w).1 haw)
  have hb₂ : ∀ d : B.carrier, b₂ d ∉ W₂.outCollar '' {p | p.1.1 0 = 0} :=
    hB.right_not_mem_inSeam
  have ha₁ : ∀ c : A.carrier, a₁ c ∉ W₁.inCollar '' {p | p.1.1 0 = 0} :=
    hA.left_not_mem_outSeam
  -- the two cross cases never meet
  have hne₁ : ∀ (c : A.carrier) (w : W₂.carrier), j₁ (a₁ c) ≠ j₂ (b₁ w) := by
    intro c w hcw
    obtain ⟨x, -, hx⟩ := (h.eq_iff _ _).1 hcw.symm
    exact ha₁ c ((mem_image_collar_zero_iff _ _).2 ⟨x, hx⟩)
  have hne₂ : ∀ (w : W₁.carrier) (d : B.carrier), j₁ (a₂ w) ≠ j₂ (b₂ d) := by
    intro w d hwd
    obtain ⟨x, hx, -⟩ := (h.eq_iff _ _).1 hwd.symm
    exact hb₂ d ((mem_image_collar_zero_iff _ _).2 ⟨x, hx⟩)
  -- the bicollar over the three parts of the seam
  have hbic : ∀ q : (N.carrier ⊕ M.carrier) ⊕ L.carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (Manifold.elimCollar
          (Manifold.elimCollar (j₁ ∘ bicollar A W₁.mate a₁ a₂)
            (bicollar W₂ W₁ (j₂ ∘ b₁) (j₁ ∘ a₂)))
          (j₂ ∘ bicollar W₂.mate B b₁ b₂)) (0, q) := by
    intro q
    rcases q with (y | x) | z
    · -- over `N`: the bicollar of the left unit gluing, followed by `j₁`
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inl
        (Manifold.isLocalDiffeomorphAt_elimCollar_inl ?_)
      refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hA.isLocalDiffeomorphAt_bicollar y) ?_
      rw [hA.bicollar_zero y]
      exact h.isLocalDiffeomorphAt_right _ (ha₁ _)
    · -- over `M`: the bicollar of the gluing
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inl
        (Manifold.isLocalDiffeomorphAt_elimCollar_inr ?_)
      obtain ⟨ε, hε, hin⟩ := hB.exists_inCollar
      obtain ⟨ε', hε', hout⟩ := hA.exists_outCollar
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h.isLocalDiffeomorphAt_bicollar x) ?_
      have hev : ∀ᶠ p : ℝ × M.carrier in 𝓝 ((0 : ℝ), x), -ε < p.1 ∧ p.1 < ε' :=
        continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) hε')
      filter_upwards [hev] with p hp
      by_cases hle : p.1 ≤ 0
      · have e1 : bicollar W₂ W₁ j₂ j₁ p =
            j₂ (W₂.outCollar (Manifold.halfLineMk (-p.1), p.2)) := if_pos hle
        have e2 : bicollar W₂ W₁ (j₂ ∘ b₁) (j₁ ∘ a₂) p =
            j₂ (b₁ (W₂.outCollar (Manifold.halfLineMk (-p.1), p.2))) := if_pos hle
        have e3 : ((Manifold.halfLineMk (-p.1)).1 0 : ℝ) < ε := by
          rw [Manifold.halfLineMk_val_zero]
          exact max_lt (by linarith [hp.1]) hε
        exact e1.trans ((congrArg j₂ (hin (Manifold.halfLineMk (-p.1), p.2) e3).symm).trans
          e2.symm)
      · have e1 : bicollar W₂ W₁ j₂ j₁ p =
            j₁ (W₁.inCollar (Manifold.halfLineMk p.1, p.2)) := if_neg hle
        have e2 : bicollar W₂ W₁ (j₂ ∘ b₁) (j₁ ∘ a₂) p =
            j₁ (a₂ (W₁.inCollar (Manifold.halfLineMk p.1, p.2))) := if_neg hle
        have e3 : ((Manifold.halfLineMk p.1).1 0 : ℝ) < ε' := by
          rw [Manifold.halfLineMk_val_zero]
          exact max_lt hp.2 hε'
        exact e1.trans ((congrArg j₁ (hout (Manifold.halfLineMk p.1, p.2) e3).symm).trans
          e2.symm)
    · -- over `L`: the bicollar of the right unit gluing, followed by `j₂`
      refine Manifold.isLocalDiffeomorphAt_elimCollar_inr ?_
      refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hB.isLocalDiffeomorphAt_bicollar z) ?_
      rw [hB.bicollar_zero z]
      exact h.isLocalDiffeomorphAt_left _ (hb₁ _ (W₂.inCollar_notMem_image_outCollar _ _))
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (h.continuous_right.comp hA.continuous_left).sumElim
      (h.continuous_left.comp hB.continuous_left)
  · exact (h.continuous_right.comp hA.continuous_right).sumElim
      (h.continuous_left.comp hB.continuous_right)
  · exact (h.injective_right.comp hA.injective_left).sumElim
      (h.injective_left.comp hB.injective_left) hne₁
  · exact (h.injective_right.comp hA.injective_right).sumElim
      (h.injective_left.comp hB.injective_right) hne₂
  · refine Set.eq_univ_of_forall fun x => ?_
    have hx : x ∈ range j₂ ∪ range j₁ := h.range_union ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hw : w ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ w
      rcases hw with ⟨w', rfl⟩ | ⟨d, rfl⟩
      · exact Or.inl ⟨Sum.inr w', rfl⟩
      · exact Or.inr ⟨Sum.inr d, rfl⟩
    · have hw : w ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ w
      rcases hw with ⟨c, rfl⟩ | ⟨w', rfl⟩
      · exact Or.inl ⟨Sum.inl c, rfl⟩
      · exact Or.inr ⟨Sum.inl w', rfl⟩
  · rintro (c | w) (w' | d)
    · -- a point of `A` and a point of `W₁`: the seam over `N`
      constructor
      · intro hcw
        obtain ⟨y, rfl, rfl⟩ := (hA.eq_iff c w').1 (h.injective_right hcw)
        exact ⟨Sum.inl (Sum.inl y), rfl, rfl⟩
      · rintro ⟨(y | x) | z, h1, h2⟩
        · exact congrArg j₁ ((hA.eq_iff c w').2 ⟨y, Sum.inl_injective h1, Sum.inl_injective h2⟩)
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h1 Sum.inl_ne_inr
    · -- a point of `A` and a point of `B` never meet
      constructor
      · intro hcd
        exact absurd hcd (fun hcd' => by
          obtain ⟨x, -, hx⟩ := (h.eq_iff _ _).1 hcd'.symm
          exact ha₁ c ((mem_image_collar_zero_iff _ _).2 ⟨x, hx⟩))
      · rintro ⟨(y | x) | z, h1, h2⟩
        · exact absurd h2 Sum.inr_ne_inl
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h1 Sum.inl_ne_inr
    · -- a point of `W₂` and a point of `W₁`: the seam over `M`
      constructor
      · intro hww
        obtain ⟨x, hx₁, hx₂⟩ := (h.eq_iff (b₁ w) (a₂ w')).1 hww
        refine ⟨Sum.inl (Sum.inr x), congrArg Sum.inr ?_, congrArg Sum.inl ?_⟩
        · exact hB.injective_left (hx₁.trans (hB.inCollar_zero x).symm)
        · exact hA.injective_right (hx₂.trans (hA.outCollar_zero x).symm)
      · rintro ⟨(y | x) | z, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · have e1 : w = W₂.outCollar (Manifold.halfLineMk 0, x) := Sum.inr_injective h1
          have e2 : w' = W₁.inCollar (Manifold.halfLineMk 0, x) := Sum.inl_injective h2
          change j₂ (b₁ w) = j₁ (a₂ w')
          rw [e1, e2]
          exact ((congrArg j₂ (hB.inCollar_zero x)).trans (h.seam x)).trans
            (congrArg j₁ (hA.outCollar_zero x)).symm
        · exact absurd h2 Sum.inl_ne_inr
    · -- a point of `W₂` and a point of `B`: the seam over `L`
      constructor
      · intro hwd
        obtain ⟨z, rfl, rfl⟩ := (hB.eq_iff w d).1 (h.injective_left hwd)
        exact ⟨Sum.inr z, rfl, rfl⟩
      · rintro ⟨(y | x) | z, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · exact absurd h2 Sum.inr_ne_inl
        · exact congrArg j₂ ((hB.eq_iff w d).2 ⟨z, Sum.inr_injective h1, Sum.inr_injective h2⟩)
  · rintro (c | w) hw
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hA.isLocalDiffeomorphAt_left c (hLA c hw)) (h.isLocalDiffeomorphAt_right (a₁ c) (ha₁ c)))
    · obtain ⟨hw₁, hw₂⟩ := hL₂ w hw
      exact isLocalDiffeomorphAt_comp_inr_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hB.isLocalDiffeomorphAt_left w hw₂) (h.isLocalDiffeomorphAt_left (b₁ w) (hb₁ w hw₁)))
  · rintro (c | w) hw
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((h.preservesAt_right (a₁ c) (ha₁ c)).comp (hA.preservesAt_left c (hLA c hw))
          ((h.isLocalDiffeomorphAt_right (a₁ c) (ha₁ c)).mdifferentiableAt (by simp))
          ((hA.isLocalDiffeomorphAt_left c (hLA c hw)).mdifferentiableAt (by simp)))
    · obtain ⟨hw₁, hw₂⟩ := hL₂ w hw
      exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((h.preservesAt_left (b₁ w) (hb₁ w hw₁)).comp (hB.preservesAt_left w hw₂)
          ((h.isLocalDiffeomorphAt_left (b₁ w) (hb₁ w hw₁)).mdifferentiableAt (by simp))
          ((hB.isLocalDiffeomorphAt_left w hw₂).mdifferentiableAt (by simp)))
  · rintro (w | d) hw
    · obtain ⟨hw₁, hw₂⟩ := hR₁ w hw
      exact isLocalDiffeomorphAt_comp_inl_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hA.isLocalDiffeomorphAt_right w hw₁) (h.isLocalDiffeomorphAt_right (a₂ w) (ha₂ w hw₂)))
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier
        (hB.isLocalDiffeomorphAt_right d (hRB d hw)) (h.isLocalDiffeomorphAt_left (b₂ d) (hb₂ d)))
  · rintro (w | d) hw
    · obtain ⟨hw₁, hw₂⟩ := hR₁ w hw
      exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((h.preservesAt_right (a₂ w) (ha₂ w hw₂)).comp (hA.preservesAt_right w hw₁)
          ((h.isLocalDiffeomorphAt_right (a₂ w) (ha₂ w hw₂)).mdifferentiableAt (by simp))
          ((hA.isLocalDiffeomorphAt_right w hw₁).mdifferentiableAt (by simp)))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((h.preservesAt_left (b₂ d) (hb₂ d)).comp (hB.preservesAt_right d (hRB d hw))
          ((h.isLocalDiffeomorphAt_left (b₂ d) (hb₂ d)).mdifferentiableAt (by simp))
          ((hB.isLocalDiffeomorphAt_right d (hRB d hw)).mdifferentiableAt (by simp)))
  · exact fun q => (bicollar_zigzag_mate W₁ W₂ A B j₁ j₂ a₁ a₂ b₁ b₂).symm ▸ hbic q
  · obtain ⟨ε, hε, hout⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hin'⟩ := hA.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, y | e⟩ hp
    · exact (congrArg j₁ (hin' (t, y) (lt_of_lt_of_le hp (min_le_right _ _)))).trans
        (hout (t, y) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact isEmptyElim e
  · obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hout'⟩ := hB.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, e | z⟩ hp
    · exact isEmptyElim e
    · exact (congrArg j₂ (hout' (t, z) (lt_of_lt_of_le hp (min_le_right _ _)))).trans
        (hin (t, z) (lt_of_lt_of_le hp (min_le_left _ _)))

end ZigzagMate

end IsGluing

end BordismB

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M : ClosedOrientedManifold m}

/-- The reflection `(t, x) ↦ (1 - t, x)` of the product `[0, 1] × M`, as a diffeomorphism. -/
def cylinderFlip (M : ClosedOrientedManifold m) :
    (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (Icc (0 : ℝ) 1 × M.carrier) :=
  intervalFlip.prodCongr (Diffeomorph.refl (𝓡 m) M.carrier ∞)

/-- The reflection of `[0, 1] × M` carries the standard collar of `{0} × M` to that of
`{1} × M`. -/
theorem cylinderFlip_cylinderInCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderFlip M (cylinderInCollar M.carrier p) = cylinderOutCollar M.carrier p :=
  Prod.ext (unitInterval.symm_projIcc _) rfl

/-- The reflection of `[0, 1] × M` carries the standard collar of `{1} × M` to that of
`{0} × M`. -/
theorem cylinderFlip_cylinderOutCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderFlip M (cylinderOutCollar M.carrier p) = cylinderInCollar M.carrier p :=
  Prod.ext ((unitInterval.symm_projIcc _).trans
    (congrArg (projIcc (0 : ℝ) 1 zero_le_one) (sub_sub_cancel _ _))) rfl

/-- A bordism on `[0, 1] × M` with the standard collars, read backwards, is equivalent to the
cylinder over `M̄`. -/
theorem mate_equiv_cylinder (C : BordismB M M)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p) :
    C.mate.Equiv (cylinder M.reverse) :=
  equiv_cylinder_of_diffeomorph C.mate (e.trans (cylinderFlip M))
    (fun p => (congrArg (cylinderFlip M) (hout p)).trans (cylinderFlip_cylinderOutCollar p))
    (fun p => (congrArg (cylinderFlip M) (hin p)).trans (cylinderFlip_cylinderInCollar p))

/-- The cylinder over `M` read backwards is equivalent to the cylinder over `M̄`. -/
theorem mate_cylinder_equiv (M : ClosedOrientedManifold m) :
    (cylinder M).mate.Equiv (cylinder M.reverse) :=
  mate_equiv_cylinder (cylinder M) (cylinderDiffeomorph M) (fun _ => rfl) (fun _ => rfl)

/-- **First zigzag identity for the bent cylinders.**  The cylinder over `M`, read as a bordism
from `∅ ⊔ M` to `M ⊔ ∅`, is a gluing of `(cylinder M).bendIn ⊔ cylinder M` and
`cylinder M ⊔ (cylinder M).bendOut` along `M ⊔ (M̄ ⊔ M)`. -/
theorem exists_isGluing_zigzag_cylinder (M : ClosedOrientedManifold m) :
    ∃ (j₁ : (cylinder M).carrier ⊕ (cylinder M).carrier → (cylinder M).carrier)
      (j₂ : (cylinder M).carrier ⊕ (cylinder M).carrier → (cylinder M).carrier),
      IsGluing
        (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
          (preserves_sumAssoc M M.reverse M))
        ((cylinder M).sum (cylinder M).bendOut)
        (((cylinder M).relabelIn (emptySum M) (preserves_emptySum M)).relabelOut (sumEmpty M).symm
          (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) j₁ j₂ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder (cylinder M)
  exact ⟨_, _, h.zigzag h h⟩

/-- **Second zigzag identity for the bent cylinders.**  The cylinder over `M̄`, read as a bordism
from `M̄ ⊔ ∅` to `∅ ⊔ M̄`, is a gluing of `cylinder M̄ ⊔ (cylinder M).bendIn` and
`(cylinder M).bendOut ⊔ cylinder M̄` along `(M̄ ⊔ M) ⊔ M̄`. -/
theorem exists_isGluing_zigzag_mate_cylinder (M : ClosedOrientedManifold m) :
    ∃ (j₁ : (cylinder M.reverse).carrier ⊕ (cylinder M).carrier → (cylinder M.reverse).carrier)
      (j₂ : (cylinder M).carrier ⊕ (cylinder M.reverse).carrier → (cylinder M.reverse).carrier),
      IsGluing
        (((cylinder M.reverse).sum (cylinder M).bendIn).relabelOut
          (sumAssoc M.reverse M M.reverse).symm (preserves_sumAssoc_symm M.reverse M M.reverse))
        ((cylinder M).bendOut.sum (cylinder M.reverse))
        (((cylinder M.reverse).relabelIn (sumEmpty M.reverse)
          (preserves_sumEmpty M.reverse)).relabelOut (emptySum M.reverse).symm
          (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))) j₁ j₂ := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder (cylinder M)
  obtain ⟨a₁, a₂, hA⟩ := exists_isGluing_cylinder_self (cylinder M).mate
  obtain ⟨b₁, b₂, hB⟩ := exists_isGluing_self_cylinder (cylinder M).mate
  exact (h.zigzag_mate hA hB).congr (Equiv.refl _) (Equiv.refl _)
    (((mate_cylinder_equiv M).relabelIn _ _).relabelOut _ _)

end BordismB

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ}

namespace Hom

/-- **First zigzag identity in the bordism category.**  The class of
`(cylinder M).bendIn ⊔ cylinder M`, followed by the associativity isomorphism and by the class of
`cylinder M ⊔ (cylinder M).bendOut`, is the composite of the unit isomorphisms `∅ ⊔ M ≅ M` and
`M ≅ M ⊔ ∅`. -/
theorem zigzag (M : ClosedOrientedManifold m) :
    ((mk (cylinder M).bendIn).tensor (Hom.id M)).comp
        ((ofDiffeo (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)).comp
          ((Hom.id M).tensor (mk (cylinder M).bendOut))) =
      (ofDiffeo (emptySum M) (preserves_emptySum M)).comp
        (ofDiffeo (sumEmpty M).symm (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_cylinder M
  have h1 : ((mk (cylinder M).bendIn).tensor (Hom.id M)).comp
      (ofDiffeo (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)) =
      mk (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
        (preserves_sumAssoc M M.reverse M)) :=
    mk_comp_ofDiffeo _ _ _
  have h2 : (ofDiffeo (emptySum M) (preserves_emptySum M)).comp
      (ofDiffeo (sumEmpty M).symm (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) =
      mk (((cylinder M).relabelIn (emptySum M) (preserves_emptySum M)).relabelOut
        (sumEmpty M).symm (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) :=
    ofDiffeo_comp_mk (BordismB.ofDiffeo (sumEmpty M).symm
      (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) _ _
  rw [← comp_assoc, h1, h2]
  exact mk_comp_mk_eq_of_isGluing h

/-- **Second zigzag identity in the bordism category.**  The class of
`cylinder M̄ ⊔ (cylinder M).bendIn`, followed by the inverse of the associativity isomorphism and
by the class of `(cylinder M).bendOut ⊔ cylinder M̄`, is the composite of the unit isomorphisms
`M̄ ⊔ ∅ ≅ M̄` and `M̄ ≅ ∅ ⊔ M̄`. -/
theorem zigzag_mate (M : ClosedOrientedManifold m) :
    ((Hom.id M.reverse).tensor (mk (cylinder M).bendIn)).comp
        ((ofDiffeo (sumAssoc M.reverse M M.reverse).symm
            (preserves_sumAssoc_symm M.reverse M M.reverse)).comp
          ((mk (cylinder M).bendOut).tensor (Hom.id M.reverse))) =
      (ofDiffeo (sumEmpty M.reverse) (preserves_sumEmpty M.reverse)).comp
        (ofDiffeo (emptySum M.reverse).symm
          (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_mate_cylinder M
  have h1 : ((Hom.id M.reverse).tensor (mk (cylinder M).bendIn)).comp
      (ofDiffeo (sumAssoc M.reverse M M.reverse).symm
        (preserves_sumAssoc_symm M.reverse M M.reverse)) =
      mk (((cylinder M.reverse).sum (cylinder M).bendIn).relabelOut
        (sumAssoc M.reverse M M.reverse).symm (preserves_sumAssoc_symm M.reverse M M.reverse)) :=
    mk_comp_ofDiffeo _ _ _
  have h2 : (ofDiffeo (sumEmpty M.reverse) (preserves_sumEmpty M.reverse)).comp
      (ofDiffeo (emptySum M.reverse).symm
        (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))) =
      mk (((cylinder M.reverse).relabelIn (sumEmpty M.reverse)
        (preserves_sumEmpty M.reverse)).relabelOut (emptySum M.reverse).symm
        (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))) :=
    ofDiffeo_comp_mk (BordismB.ofDiffeo (emptySum M.reverse).symm
      (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))) _ _
  rw [← comp_assoc, h1, h2]
  exact mk_comp_mk_eq_of_isGluing h

end Hom

namespace ClosedOrientedManifold

open MonoidalCategory

/-- In the bordism category the manifold `M` with the opposite orientation is a right dual of
`M`: the coevaluation is the class of the cylinder over `M` read as a bordism from the empty
manifold to `M ⊔ M̄`, and the evaluation is the class of the same cylinder read as a bordism from
`M̄ ⊔ M` to the empty manifold. -/
instance exactPairing (M : ClosedOrientedManifold m) : ExactPairing M M.reverse where
  coevaluation' := Hom.mk (cylinder M).bendIn
  evaluation' := Hom.mk (cylinder M).bendOut
  coevaluation_evaluation' := Hom.zigzag_mate M
  evaluation_coevaluation' := Hom.zigzag M

/-- Every closed oriented manifold has a right dual in the bordism category: the same manifold
with the opposite orientation. -/
instance hasRightDual (M : ClosedOrientedManifold m) : HasRightDual M where
  rightDual := M.reverse

/-- The bordism category is right rigid. -/
instance rightRigidCategory : RightRigidCategory (ClosedOrientedManifold m) where

/-- The bordism category is rigid: every closed oriented manifold has the manifold with the
opposite orientation as a right dual and, through the symmetry, as a left dual. -/
instance rigidCategory : RigidCategory (ClosedOrientedManifold m) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The right dual of `M` in the bordism category is `M` with the opposite orientation. -/
theorem rightDual_eq (M : ClosedOrientedManifold m) : Mᘁ = M.reverse :=
  rfl

/-- The coevaluation of `M` in the bordism category is the class of the cylinder over `M` read
as a bordism from the empty manifold to `M ⊔ M̄`. -/
theorem coevaluation_eq (M : ClosedOrientedManifold m) :
    η_ M M.reverse = Hom.mk (cylinder M).bendIn :=
  rfl

/-- The evaluation of `M` in the bordism category is the class of the cylinder over `M` read as
a bordism from `M̄ ⊔ M` to the empty manifold. -/
theorem evaluation_eq (M : ClosedOrientedManifold m) :
    ε_ M M.reverse = Hom.mk (cylinder M).bendOut :=
  rfl

end ClosedOrientedManifold

end BordismB
