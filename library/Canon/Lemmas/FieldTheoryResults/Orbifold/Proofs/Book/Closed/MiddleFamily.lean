/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.PipeBases
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SpareBracket
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowNested

/-!
# Compressions that act on the middle

An operator on a row of pipes that, between summed lifts and colifts at its two ends, is an
operator of the middle pipes alone has as compression by lifts and colifts the compression of
that operator on the middle slots.  The averaged coupon of a region is one: its middle operator
is the average of the coupon closed at both ends.

## Main definitions

* `FieldTheoryResults.Orbifold.endsSplit`: a product bracketed as first, middle, last.
* `FieldTheoryResults.Orbifold.middleFamily`: the family on the middle slots.

## Main results

* `FieldTheoryResults.Orbifold.compressedFamily_eq_windowOp_middle`: the compression.
* `FieldTheoryResults.Orbifold.compressedFamily_averagedRegion`: for an averaged region of segments.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open CategoryTheory.Semisimple

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Split

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A product of at least two slots, bracketed as the first, the middle and the last. -/
def endsSplit {g : ℕ} (W : Fin (g + 2) → C) : slotsObj W ≅
    W 0 ⊗ (slotsObj (fun j : Fin g => W ⟨j + 1, by omega⟩) ⊗ W ⟨0 + g + 1, by omega⟩) :=
  whiskerLeftIso (W 0)
    (slotsSplit g 1 (Nat.add_comm 1 g) (fun s => W s.succ) ≪≫ whiskerLeftIso _ (ρ_ _))

/-- The bracketing is natural. -/
theorem endsSplit_natural {g : ℕ} {W W' : Fin (g + 2) → C} (u : ∀ s, W s ⟶ W' s) :
    slotsMap u ≫ (endsSplit W').hom = (endsSplit W).hom ≫
      (u 0 ⊗ₘ (slotsMap (fun j : Fin g => u ⟨j + 1, by omega⟩) ⊗ₘ u ⟨0 + g + 1, by omega⟩)) := by
  change (u 0 ⊗ₘ slotsMap fun s => u s.succ) ≫ _ = _
  simp only [endsSplit, whiskerLeftIso_hom, Iso.trans_hom, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  congr 1
  rw [← Category.assoc, slotsSplit_natural g 1 (Nat.add_comm 1 g) fun s => u s.succ,
    Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  congr 2
  · simp
  · change (u ⟨0 + g + 1, _⟩ ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = _
    rw [tensorHom_id]
    exact rightUnitor_naturality _

/-- The bracketing back is natural. -/
theorem endsSplit_inv_natural {g : ℕ} {W W' : Fin (g + 2) → C} (u : ∀ s, W s ⟶ W' s) :
    (endsSplit W).inv ≫ slotsMap u =
      (u 0 ⊗ₘ (slotsMap (fun j : Fin g => u ⟨j + 1, by omega⟩) ⊗ₘ u ⟨0 + g + 1, by omega⟩)) ≫
        (endsSplit W').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← endsSplit_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Maps at three slots, the middle one first. -/
theorem ends_comp_left {X Y Z X' Y' Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') :
    a ⊗ₘ (b ⊗ₘ c) = X ◁ (b ▷ Z) ≫ (a ⊗ₘ Y' ◁ c) := by
  simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]

/-- Maps at three slots, the middle one last. -/
theorem ends_comp_right {X Y Z X' Y' Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') :
    a ⊗ₘ (b ⊗ₘ c) = (a ⊗ₘ Y ◁ c) ≫ X' ◁ (b ▷ Z') := by
  simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]

/-- A window at all slots but the two ends. -/
theorem windowOp_middle {g : ℕ} (h : 1 + g + 1 = g + 2) (W : Fin (g + 2) → C)
    (f : slotsObj (fun j : Fin g => W ⟨j + 1, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + 1, by omega⟩)) :
    windowOp 1 g 1 h W f = (endsSplit W).hom ≫ W 0 ◁ (f ▷ _) ≫ (endsSplit W).inv := by
  rw [windowOp_succ (a := 0) h, windowOp_zero]
  simp only [endsSplit, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 2
  rw [reassoc_of% whisker_exchange]
  erw [whiskerLeft_hom_inv_assoc]

/-- Families on all slots as families at the first, the middle and the last slot. -/
theorem bijective_ends {g : ℕ} (A : Fin (g + 2) → Type*) :
    Function.Bijective fun r : ∀ i, A i =>
      (r 0, r ⟨0 + g + 1, by omega⟩, fun j : Fin g => r ⟨j + 1, by omega⟩) := by
  constructor
  · intro r r' h
    simp only [Prod.mk.injEq] at h
    refine funext fun ⟨i, hi⟩ => ?_
    rcases i with - | i
    · exact h.1
    · rcases eq_or_ne i g with hl | hl
      · obtain rfl : i = 0 + g := by omega
        exact h.2.1
      · exact congrFun h.2.2 ⟨i, by omega⟩
  · rintro ⟨a, c, b⟩
    refine ⟨fun i => if h₀ : i.1 = 0 then (Fin.ext h₀ : i = 0) ▸ a
      else if h₁ : i.1 = g + 1 then
        (Fin.ext (by simp; omega) : i = ⟨0 + g + 1, by omega⟩) ▸ c
      else (Fin.ext (by simp; omega) : i = ⟨(⟨i.1 - 1, by omega⟩ : Fin g).1 + 1, by omega⟩) ▸
        b ⟨i.1 - 1, by omega⟩, ?_⟩
    refine Prod.ext (by simp) (Prod.ext ?_ (funext fun j => ?_))
    · simp
    · have := j.2
      simp [show j.1 ≠ g by omega]

end Split

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsIdempotentComplete C]
  [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {I : Type*} (R : I → D.CrossingObject)
  (d : ∀ x, Decomposition (fun a : TensorCat.SimpleClass C => a.out) (R x).X)
  [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)]

/-- **The family on the middle slots** of an operator `G` on products of pipes, scaled by `s`:
the sum of `G` between lifts of projections and colifts of inclusions. -/
def middleFamily {g : ℕ} (s : k)
    (G : ∀ c : Fin g → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D (c j).out) ⟶ slotsObj fun j => pipeObject D (c j).out)
    (x : Fin g → I) : slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j) :=
  (((D.phi ^ 4 : kˣ) : k) ^ (g + 2) * s) •
    ∑ r : ∀ j, Σ a, {i : Fin (d (x j)).n // (d (x j)).idx i = a},
      slotsMap (a := fun j => R (x j)) (b := fun j => pipeObject D (r j).1.out)
          (fun j => pipeLift ((d (x j)).proj (r j).1 (r j).2)) ≫
        G (fun j => (r j).1) ≫
          slotsMap (a := fun j => pipeObject D (r j).1.out) (b := fun j => R (x j))
            fun j => pipeColift ((d (x j)).incl (r j).1 (r j).2)

variable (σ : I ≃ TensorCat.SimpleClass D.CrossingObject) (e : ∀ x, R x ≅ (σ x).out)

include σ e in
/-- **Operators that the sums at the ends carry to the middle** have middle operators as their
compressions. -/
theorem compressedFamily_eq_windowOp_middle (hD : D.IsSimple) {g : ℕ} (s : k)
    (K : ∀ a : Fin (g + 2) → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
    (B : ∀ (a₀ : TensorCat.SimpleClass C) (c : Fin g → TensorCat.SimpleClass C)
      (a₁ : TensorCat.SimpleClass C),
      pipeObject D a₀.out ⊗ (slotsObj (fun j => pipeObject D (c j).out) ⊗ pipeObject D a₁.out) ⟶
        pipeObject D a₀.out ⊗ (slotsObj (fun j => pipeObject D (c j).out) ⊗ pipeObject D a₁.out))
    (hK : ∀ a : Fin (g + 2) → TensorCat.SimpleClass C,
      K a = (endsSplit fun j => pipeObject D (a j).out).hom ≫
        B (a 0) (fun j => a ⟨j + 1, by omega⟩) (a ⟨0 + g + 1, by omega⟩) ≫
          (endsSplit fun j => pipeObject D (a j).out).inv)
    (G : ∀ c : Fin g → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D (c j).out) ⟶ slotsObj fun j => pipeObject D (c j).out)
    (hB : ∀ (x₀ x₁ : I) (c : Fin g → TensorCat.SimpleClass C),
      ∑ z₀ : Σ a, {i : Fin (d x₀).n // (d x₀).idx i = a},
        ∑ z₁ : Σ a, {i : Fin (d x₁).n // (d x₁).idx i = a},
          (pipeLift ((d x₀).proj z₀.1 z₀.2) ⊗ₘ
              slotsObj (fun j => pipeObject D (c j).out) ◁ pipeLift ((d x₁).proj z₁.1 z₁.2)) ≫
            B z₀.1 c z₁.1 ≫
              (pipeColift ((d x₀).incl z₀.1 z₀.2) ⊗ₘ
                slotsObj (fun j => pipeObject D (c j).out) ◁
                  pipeColift ((d x₁).incl z₁.1 z₁.2)) =
        s • (R x₀ ◁ (G c ▷ R x₁)))
    (h : 1 + g + 1 = g + 2) (x : Fin (g + 2) → I) :
    compressedFamily (fun a => pipeObject D a.out)
        (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
        (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
        (pipeBasis R d) (pipeDual R d)
        (fun x => endScalar k (ribbonTrace θ
            (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
          ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
      windowOp 1 g 1 h (fun i => R (x i))
        (middleFamily R d s G fun j => x ⟨j + 1, by omega⟩) := by
  classical
  rw [compressedFamily_pipeBasis R d σ e hD K x, windowOp_middle]
  let A (i : Fin (g + 2)) := Σ a, {j : Fin (d (x i)).n // (d (x i)).idx j = a}
  let E := endsSplit fun i => R (x i)
  let x₁ := x ⟨0 + g + 1, by omega⟩
  let val (z : A 0 × A ⟨0 + g + 1, by omega⟩ × ∀ j : Fin g, A ⟨j + 1, by omega⟩) :
      slotsObj (fun i => R (x i)) ⟶ slotsObj fun i => R (x i) :=
    E.hom ≫
      R (x 0) ◁ (slotsMap (b := fun j => pipeObject D (z.2.2 j).1.out)
        (fun j => pipeLift ((d _).proj (z.2.2 j).1 (z.2.2 j).2)) ▷ R x₁) ≫
      ((pipeLift ((d _).proj z.1.1 z.1.2) ⊗ₘ
          slotsObj (fun j => pipeObject D (z.2.2 j).1.out) ◁
            pipeLift ((d x₁).proj z.2.1.1 z.2.1.2)) ≫
        B z.1.1 (fun j => (z.2.2 j).1) z.2.1.1 ≫
          (pipeColift ((d _).incl z.1.1 z.1.2) ⊗ₘ
            slotsObj (fun j => pipeObject D (z.2.2 j).1.out) ◁
              pipeColift ((d x₁).incl z.2.1.1 z.2.1.2))) ≫
      R (x 0) ◁ (slotsMap (a := fun j => pipeObject D (z.2.2 j).1.out)
        (fun j => pipeColift ((d _).incl (z.2.2 j).1 (z.2.2 j).2)) ▷ R x₁) ≫
      E.inv
  rw [Fintype.sum_bijective _ (bijective_ends A) _ val fun r => ?_]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun z₀ _ => Finset.sum_comm, Finset.sum_comm, middleFamily]
    simp only [Finset.smul_sum, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    refine Finset.sum_congr rfl fun zm _ => ?_
    simp only [val, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Finset.smul_sum]
    rw [hB]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, x₁, E,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
  · rw [hK]
    simp only [Category.assoc]
    rw [← Category.assoc (slotsMap _), endsSplit_natural]
    rw [endsSplit_inv_natural, ends_comp_left, ends_comp_right]
    simp only [val, E, Category.assoc]
    rfl

include σ e in
/-- **Averaged regions of segments**: the pipe operators that average coupons of the region
between the ends of a row have as compressions, on the middle slots, the compression of the
averages of the coupons closed at both ends. -/
theorem compressedFamily_averagedRegion (hD : D.IsSimple) {m : ℕ}
    (K : ∀ a : Fin (m + 3) → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
    (E : ∀ c : Fin (m + 1) → TensorCat.SimpleClass C,
      regionStrands D (slotsObj fun j => pipeStrands D (c j).out) ⟶
        regionStrands D (slotsObj fun j => pipeStrands D (c j).out))
    (hK : ∀ a : Fin (m + 3) → TensorCat.SimpleClass C,
      K a = (rowBlockObject fun j => (a j).out).hom ≫ CrossingObject.averageMap
        (segmentsIncl D (a 0).out (a ⟨0 + (m + 1) + 1, by omega⟩).out
            (fun j : Fin (m + 1) => (a ⟨j + 1, by omega⟩).out) ≫
          regionEmbed D (a 0).out (a ⟨0 + (m + 1) + 1, by omega⟩).out
              (E fun j => a ⟨j + 1, by omega⟩) ≫
            segmentsProj D (a 0).out (a ⟨0 + (m + 1) + 1, by omega⟩).out
              (fun j : Fin (m + 1) => (a ⟨j + 1, by omega⟩).out)) ≫
          (rowBlockObject fun j => (a j).out).inv)
    (h : 1 + (m + 1) + 1 = m + 1 + 2) (x : Fin (m + 3) → I) :
    compressedFamily (fun a => pipeObject D a.out)
        (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
        (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
        (pipeBasis R d) (pipeDual R d)
        (fun x => endScalar k (ribbonTrace θ
            (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
          ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
      windowOp 1 (m + 1) 1 h (fun i => R (x i))
        (middleFamily R d ((D.phi ^ (-4 : ℤ) : kˣ) : k)
          (fun c => CrossingObject.averageMap
            (regionClosure (slotsObj fun j => pipeObject D (c j).out)
              ((D.Tᘁ : C) ◁ rowIncl (fun j => (c j).out) ▷ D.T ≫ E c ≫
                (D.Tᘁ : C) ◁ rowProj (fun j => (c j).out) ▷ D.T)))
          fun j => x ⟨j + 1, by omega⟩) := by
  refine compressedFamily_eq_windowOp_middle R d σ e hD _ K
    (fun a₀ c a₁ => CrossingObject.averageMap
      (segmentsIncl D a₀.out a₁.out (fun j => (c j).out) ≫
        regionEmbed D a₀.out a₁.out (E c) ≫
          segmentsProj D a₀.out a₁.out fun j => (c j).out))
    (fun a => hK a) _ (fun x₀ x₁ c => ?_) h x
  have hsum : ∀ y, ∑ z : Σ a, {i : Fin (d y).n // (d y).idx i = a},
      (1 : k) • ((d y).proj z.1 z.2 ≫ (d y).incl z.1 z.2) = 𝟙 (R y).X := fun y => by
    simp only [one_smul, Fintype.sum_sigma]
    exact (d y).sum_proj_incl
  refine Eq.trans ?_ (spare_bracket_segments (fun _ => 1) _ _ (hsum x₀) (fun _ => 1) _ _
    (hsum x₁) (fun j => (c j).out) (E c))
  simp only [one_mul, one_smul]

end FieldTheoryResults.Orbifold

end
