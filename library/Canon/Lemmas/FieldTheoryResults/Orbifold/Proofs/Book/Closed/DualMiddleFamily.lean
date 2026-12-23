/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.MiddleFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.DualPipes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAny

/-!
# Blocks on pipes of duals as families on the middle slots

An isomorphism of colours carries lifts and colifts to lifts and colifts.  So operators on pipes
of duals that the sums at the two ends of a row carry to the middle are conjugate to operators on
pipes of the colours whose compressions act on the middle slots.

## Main results

* `FieldTheoryResults.Orbifold.pipeLift_pipeMapIso`, `pipeMapIso_inv_pipeColift`: lifts and colifts.
* `FieldTheoryResults.Orbifold.exists_middleFamily_of_dual`: the families.
* `FieldTheoryResults.Orbifold.exists_middleFamily_dualRegion`, `exists_middleFamily_dualRegion_zero`:
  averaged regions with and without segments.
* `FieldTheoryResults.Orbifold.exists_middleFamily_windowAverage`: averaged regions of any length.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open CategoryTheory.Semisimple

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **An isomorphism of colours carries a lift to a lift.** -/
theorem pipeLift_pipeMapIso {X : D.CrossingObject} {S S' : C} (p : X.X ⟶ S) (e : S ≅ S') :
    pipeLift p ≫ (pipeMapIso D e).hom = pipeLift (p ≫ e.hom) := by
  refine (pipeHomEquiv D S' X).injective ?_
  change pipeHomEquiv D S' X (_ ≫ _) = pipeHomEquiv D S' X ((pipeHomEquiv D S' X).symm _)
  rw [pipeHomEquiv_naturality, pipeMapIso, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    ← Category.assoc, ← pipeHomEquiv_naturality, Category.comp_id]
  exact congrArg (· ≫ e.hom) ((pipeHomEquiv D S X).apply_symm_apply p)

/-- **An isomorphism of colours carries a colift to a colift.** -/
theorem pipeMapIso_inv_pipeColift {X : D.CrossingObject} {S S' : C} (e : S ≅ S') (q : S ⟶ X.X) :
    (pipeMapIso D e).inv ≫ pipeColift q = pipeColift (e.inv ≫ q) := by
  have h : pipeLift (pipeHomEquiv D S' _ (𝟙 (pipeObject D S'))) = 𝟙 _ :=
    (pipeHomEquiv D S' _).symm_apply_apply _
  conv_rhs => rw [← Category.id_comp (pipeColift (e.inv ≫ q)), ← h]
  refine Subtype.ext ?_
  change (pipeLift _ ≫ pipeColift q).1 = _
  rw [pipeLift_colift_val, pipeLift_colift_val, Category.assoc]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

variable {I : Type*} (R : I → D.CrossingObject)
  (d : ∀ x, Decomposition (fun a : TensorCat.SimpleClass C => a.out) (R x).X)
  [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)]
  (σ : I ≃ TensorCat.SimpleClass D.CrossingObject) (e : ∀ x, R x ≅ (σ x).out)
  (u : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((TensorCat.SimpleClass.dual k a).outᘁ : C))

include σ e in
/-- **Operators on pipes of duals as families on the middle slots**: when the sums at the ends
carry them to the middle, their conjugates on pipes of the colours, scaled by `band`, compress to
operators on the middle slots. -/
theorem exists_middleFamily_of_dual (hD : D.IsSimple) {g : ℕ} (band s : k)
    (K' : ∀ c : Fin (g + 2) → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((c j).outᘁ : C))
    (B' : ∀ (a₀ : TensorCat.SimpleClass C) (c : Fin g → TensorCat.SimpleClass C)
      (a₁ : TensorCat.SimpleClass C),
      pipeObject D (a₀.outᘁ : C) ⊗
          (slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⊗ pipeObject D (a₁.outᘁ : C)) ⟶
        pipeObject D (a₀.outᘁ : C) ⊗
          (slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⊗ pipeObject D (a₁.outᘁ : C)))
    (hK' : ∀ c : Fin (g + 2) → TensorCat.SimpleClass C,
      K' c = (endsSplit fun j => pipeObject D ((c j).outᘁ : C)).hom ≫
        B' (c 0) (fun j => c ⟨j + 1, by omega⟩) (c ⟨0 + g + 1, by omega⟩) ≫
          (endsSplit fun j => pipeObject D ((c j).outᘁ : C)).inv)
    (G' : ∀ c : Fin g → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((c j).outᘁ : C))
    (hB' : ∀ (x₀ x₁ : I) (c : Fin g → TensorCat.SimpleClass C),
      ∑ z₀ : Σ a, {i : Fin (d x₀).n // (d x₀).idx i = a},
        ∑ z₁ : Σ a, {i : Fin (d x₁).n // (d x₁).idx i = a},
          (pipeLift ((d x₀).proj z₀.1 z₀.2 ≫ (u z₀.1).hom) ⊗ₘ
              slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ◁
                pipeLift ((d x₁).proj z₁.1 z₁.2 ≫ (u z₁.1).hom)) ≫
            B' (TensorCat.SimpleClass.dual k z₀.1) c (TensorCat.SimpleClass.dual k z₁.1) ≫
              (pipeColift ((u z₀.1).inv ≫ (d x₀).incl z₀.1 z₀.2) ⊗ₘ
                slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ◁
                  pipeColift ((u z₁.1).inv ≫ (d x₁).incl z₁.1 z₁.2)) =
        s • (R x₀ ◁ (G' c ▷ R x₁))) :
    ∃ (K : ∀ a : Fin (g + 2) → TensorCat.SimpleClass C,
        slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
      (F : ∀ x : Fin g → I, slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j)),
      (∀ a, K a ≫ slotsMap (fun j => (pipeMapIso D (u (a j))).hom) =
        slotsMap (fun j => (pipeMapIso D (u (a j))).hom) ≫
          (band • K' fun j => TensorCat.SimpleClass.dual k (a j))) ∧
      ∀ x : Fin (g + 2) → I,
        compressedFamily (fun a => pipeObject D a.out)
            (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
            (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
            (pipeBasis R d) (pipeDual R d)
            (fun x => endScalar k (ribbonTrace θ
                (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
              ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
          windowOp 1 g 1 (by omega) (fun i => R (x i)) (F fun j => x ⟨j + 1, by omega⟩) := by
  let δ := TensorCat.SimpleClass.dual k (C := C)
  let U {n : ℕ} (c : Fin n → TensorCat.SimpleClass C) :=
    slotsMap (a := fun j => pipeObject D (c j).out)
      (b := fun j => pipeObject D ((δ (c j)).outᘁ : C)) fun j => (pipeMapIso D (u (c j))).hom
  let U' {n : ℕ} (c : Fin n → TensorCat.SimpleClass C) :=
    slotsMap (b := fun j => pipeObject D (c j).out)
      (a := fun j => pipeObject D ((δ (c j)).outᘁ : C)) fun j => (pipeMapIso D (u (c j))).inv
  let G (c : Fin g → TensorCat.SimpleClass C) := U c ≫ G' (fun j => δ (c j)) ≫ U' c
  refine ⟨fun a => band • (U a ≫ K' (fun j => δ (a j)) ≫ U' a),
    middleFamily R d (band * s) G, fun a => ?_, fun x => ?_⟩
  · have h : U' a ≫ U a = 𝟙 _ := by
      simp only [U, U']
      rw [slotsMap_comp]
      simp [Iso.inv_hom_id, slotsMap_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [show slotsMap (fun j => (pipeMapIso D (u (a j))).hom) = U a from rfl, h, Category.comp_id]
  · refine compressedFamily_eq_windowOp_middle R d σ e hD (band * s) _ (fun a₀ c a₁ => band •
      (((pipeMapIso D (u a₀)).hom ⊗ₘ (U c ⊗ₘ (pipeMapIso D (u a₁)).hom)) ≫
        B' (δ a₀) (fun j => δ (c j)) (δ a₁) ≫
          ((pipeMapIso D (u a₀)).inv ⊗ₘ (U' c ⊗ₘ (pipeMapIso D (u a₁)).inv))))
      (fun a => ?_) G (fun x₀ x₁ c => ?_) (by omega) x
    · simp only [Linear.smul_comp, Linear.comp_smul, hK', Category.assoc, U, U']
      rw [reassoc_of% endsSplit_natural, endsSplit_inv_natural]
    · simp only [Linear.smul_comp, Linear.comp_smul, ← Finset.smul_sum, Category.assoc, mul_smul]
      refine congrArg (band • ·) ?_
      calc
        _ = R x₀ ◁ (U c ▷ R x₁) ≫ (∑ z₀ : Σ a, {i : Fin (d x₀).n // (d x₀).idx i = a},
            ∑ z₁ : Σ a, {i : Fin (d x₁).n // (d x₁).idx i = a},
              (pipeLift ((d x₀).proj z₀.1 z₀.2 ≫ (u z₀.1).hom) ⊗ₘ
                  slotsObj (fun j => pipeObject D ((δ (c j)).outᘁ : C)) ◁
                    pipeLift ((d x₁).proj z₁.1 z₁.2 ≫ (u z₁.1).hom)) ≫
                B' (δ z₀.1) (fun j => δ (c j)) (δ z₁.1) ≫
                  (pipeColift ((u z₀.1).inv ≫ (d x₀).incl z₀.1 z₀.2) ⊗ₘ
                    slotsObj (fun j => pipeObject D ((δ (c j)).outᘁ : C)) ◁
                      pipeColift ((u z₁.1).inv ≫ (d x₁).incl z₁.1 z₁.2))) ≫
              R x₀ ◁ (U' c ▷ R x₁) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z₁ _ => ?_
          simp only [← pipeLift_pipeMapIso, ← pipeMapIso_inv_pipeColift, Category.assoc]
          simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
        _ = _ := by
          rw [hB']
          simp only [G, Linear.smul_comp, Linear.comp_smul,
            ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]

omit [IsAlgClosed k] [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
  [DecidableEq (TensorCat.SimpleClass C)] in
/-- A bracketing of two segments with nothing between is that of a block with the unit. -/
theorem endsSplit_eq_rowBlockObjectZero (S : Fin 2 → C) :
    (endsSplit fun j => pipeObject D (S j)).hom = (rowBlockObjectZero S).hom := by
  simp only [endsSplit, rowBlockObjectZero, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom]
  refine congrArg (_ ◁ ·) ?_
  exact (leftUnitor_inv_naturality (ρ_ (pipeObject D (S 1))).hom).symm

include σ e in
/-- **Averaged regions of segments on pipes of duals.** -/
theorem exists_middleFamily_dualRegion (hD : D.IsSimple) {m : ℕ} (band : k)
    (E : ∀ c : Fin (m + 1) → TensorCat.SimpleClass C,
      regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C)) ⟶
        regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C)))
    (K' : ∀ c : Fin (m + 3) → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((c j).outᘁ : C))
    (hK' : ∀ c : Fin (m + 3) → TensorCat.SimpleClass C,
      K' c = (rowBlockObject fun j => ((c j).outᘁ : C)).hom ≫ CrossingObject.averageMap
        (segmentsIncl D ((c 0).outᘁ : C) ((c ⟨0 + (m + 1) + 1, by omega⟩).outᘁ : C)
            (fun j : Fin (m + 1) => ((c ⟨j + 1, by omega⟩).outᘁ : C)) ≫
          regionEmbed D ((c 0).outᘁ : C) ((c ⟨0 + (m + 1) + 1, by omega⟩).outᘁ : C)
              (E fun j => c ⟨j + 1, by omega⟩) ≫
            segmentsProj D ((c 0).outᘁ : C) ((c ⟨0 + (m + 1) + 1, by omega⟩).outᘁ : C)
              (fun j : Fin (m + 1) => ((c ⟨j + 1, by omega⟩).outᘁ : C))) ≫
          (rowBlockObject fun j => ((c j).outᘁ : C)).inv) :
    ∃ (K : ∀ a : Fin (m + 3) → TensorCat.SimpleClass C,
        slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
      (F : ∀ x : Fin (m + 1) → I, slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j)),
      (∀ a, K a ≫ slotsMap (fun j => (pipeMapIso D (u (a j))).hom) =
        slotsMap (fun j => (pipeMapIso D (u (a j))).hom) ≫
          (band • K' fun j => TensorCat.SimpleClass.dual k (a j))) ∧
      ∀ x : Fin (m + 3) → I,
        compressedFamily (fun a => pipeObject D a.out)
            (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
            (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
            (pipeBasis R d) (pipeDual R d)
            (fun x => endScalar k (ribbonTrace θ
                (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
              ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
          windowOp 1 (m + 1) 1 (by omega) (fun i => R (x i))
            (F fun j => x ⟨j + 1, by omega⟩) := by
  refine exists_middleFamily_of_dual R d σ e u hD band ((D.phi ^ (-4 : ℤ) : kˣ) : k) K'
    (fun a₀ c a₁ => CrossingObject.averageMap
      (segmentsIncl D (a₀.outᘁ : C) (a₁.outᘁ : C) (fun j => ((c j).outᘁ : C)) ≫
        regionEmbed D (a₀.outᘁ : C) (a₁.outᘁ : C) (E c) ≫
          segmentsProj D (a₀.outᘁ : C) (a₁.outᘁ : C) fun j => ((c j).outᘁ : C)))
    hK' (fun c => CrossingObject.averageMap
      (regionClosure (slotsObj fun j => pipeObject D ((c j).outᘁ : C))
        ((D.Tᘁ : C) ◁ rowIncl (fun j => ((c j).outᘁ : C)) ▷ D.T ≫ E c ≫
          (D.Tᘁ : C) ◁ rowProj (fun j => ((c j).outᘁ : C)) ▷ D.T)))
    fun x₀ x₁ c => ?_
  have hsum : ∀ y, ∑ z : Σ a, {i : Fin (d y).n // (d y).idx i = a},
      (1 : k) • (((d y).proj z.1 z.2 ≫ (u z.1).hom) ≫ (u z.1).inv ≫ (d y).incl z.1 z.2) =
        𝟙 (R y).X := fun y => by
    simp only [one_smul, Category.assoc, Iso.hom_inv_id_assoc, Fintype.sum_sigma]
    exact (d y).sum_proj_incl
  refine Eq.trans ?_ (spare_bracket_segments (fun _ => 1) _ _ (hsum x₀) (fun _ => 1) _ _
    (hsum x₁) (fun j => ((c j).outᘁ : C)) (E c))
  simp only [one_mul, one_smul]

include σ e in
/-- **Averaged regions with nothing between their segments, on pipes of duals.** -/
theorem exists_middleFamily_dualRegion_zero (hD : D.IsSimple) (band : k)
    (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C))
    (K' : ∀ c : Fin 2 → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((c j).outᘁ : C))
    (hK' : ∀ c : Fin 2 → TensorCat.SimpleClass C,
      K' c = (rowBlockObjectZero fun j => ((c j).outᘁ : C)).hom ≫ CrossingObject.averageMap
        (segmentsInclZero D ((c 0).outᘁ : C) ((c 1).outᘁ : C) ≫
          regionEmbed D ((c 0).outᘁ : C) ((c 1).outᘁ : C) E ≫
            segmentsProjZero D ((c 0).outᘁ : C) ((c 1).outᘁ : C)) ≫
          (rowBlockObjectZero fun j => ((c j).outᘁ : C)).inv) :
    ∃ (K : ∀ a : Fin 2 → TensorCat.SimpleClass C,
        slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
      (F : ∀ x : Fin 0 → I, slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j)),
      (∀ a, K a ≫ slotsMap (fun j => (pipeMapIso D (u (a j))).hom) =
        slotsMap (fun j => (pipeMapIso D (u (a j))).hom) ≫
          (band • K' fun j => TensorCat.SimpleClass.dual k (a j))) ∧
      ∀ x : Fin 2 → I,
        compressedFamily (fun a => pipeObject D a.out)
            (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
            (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
            (pipeBasis R d) (pipeDual R d)
            (fun x => endScalar k (ribbonTrace θ
                (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
              ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
          windowOp 1 0 1 (by omega) (fun i => R (x i)) (F fun j => x ⟨j + 1, by omega⟩) := by
  refine exists_middleFamily_of_dual R d σ e u hD band ((D.phi ^ (-4 : ℤ) : kˣ) : k) K'
    (fun a₀ _ a₁ => CrossingObject.averageMap
      (segmentsInclZero D (a₀.outᘁ : C) (a₁.outᘁ : C) ≫
        regionEmbed D (a₀.outᘁ : C) (a₁.outᘁ : C) E ≫
          segmentsProjZero D (a₀.outᘁ : C) (a₁.outᘁ : C)))
    (fun c => ?_) (fun _ => CrossingObject.averageMap
      (regionClosure D.unitObject
        ((D.Tᘁ : C) ◁ unitLineIncl D ≫ E ≫ (D.Tᘁ : C) ◁ unitLineProj D)))
    fun x₀ x₁ c => ?_
  · have h := endsSplit_eq_rowBlockObjectZero (D := D) fun j => ((c j).outᘁ : C)
    have h' : endsSplit (fun j => pipeObject D ((c j).outᘁ : C)) =
        rowBlockObjectZero fun j => ((c j).outᘁ : C) := Iso.ext h
    rw [hK', h']
    rfl
  have hsum : ∀ y, ∑ z : Σ a, {i : Fin (d y).n // (d y).idx i = a},
      (1 : k) • (((d y).proj z.1 z.2 ≫ (u z.1).hom) ≫ (u z.1).inv ≫ (d y).incl z.1 z.2) =
        𝟙 (R y).X := fun y => by
    simp only [one_smul, Category.assoc, Iso.hom_inv_id_assoc, Fintype.sum_sigma]
    exact (d y).sum_proj_incl
  refine Eq.trans ?_ (spare_bracket (Y := D.unitObject) (fun _ => 1) _ _ (hsum x₀) (fun _ => 1) _ _
    (hsum x₁) _)
  simp only [one_mul, one_smul, segmentsInclZero, segmentsProjZero, regionEmbed_comp,
    Category.assoc]
  rfl

include σ e in
/-- **Averaged regions of any length on pipes of duals.** -/
theorem exists_middleFamily_windowAverage (hD : D.IsSimple) : ∀ {g : ℕ} (band : k)
    (E : ∀ c : Fin g → TensorCat.SimpleClass C,
      regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C)) ⟶
        regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C))),
    ∃ (K : ∀ a : Fin (g + 2) → TensorCat.SimpleClass C,
        slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
      (F : ∀ x : Fin g → I, slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j)),
      (∀ a, K a ≫ slotsMap (fun j => (pipeMapIso D (u (a j))).hom) =
        slotsMap (fun j => (pipeMapIso D (u (a j))).hom) ≫
          (band • windowAverage (fun j => ((TensorCat.SimpleClass.dual k (a j)).outᘁ : C))
            (E fun j => TensorCat.SimpleClass.dual k (a ⟨j + 1, by omega⟩)))) ∧
      ∀ x : Fin (g + 2) → I,
        compressedFamily (fun a => pipeObject D a.out)
            (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
            (T := fun a x => {i : Fin (d x).n // (d x).idx i = a})
            (pipeBasis R d) (pipeDual R d)
            (fun x => endScalar k (ribbonTrace θ
                (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
              ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
          windowOp 1 g 1 (by omega) (fun i => R (x i)) (F fun j => x ⟨j + 1, by omega⟩)
  | 0, band, E => exists_middleFamily_dualRegion_zero R d σ e u hD band (E Fin.elim0)
      (fun c => windowAverage (fun j => ((c j).outᘁ : C)) (E fun j => c ⟨j + 1, by omega⟩))
      fun c => by
        refine (windowAverage_zero _ _).trans ?_
        rw [show (fun j : Fin 0 => c ⟨j + 1, by omega⟩) = Fin.elim0 from funext fun j => j.elim0]
  | m + 1, band, E => exists_middleFamily_dualRegion R d σ e u hD band E
      (fun c => windowAverage (fun j => ((c j).outᘁ : C)) (E fun j => c ⟨j + 1, by omega⟩))
      fun c => windowAverage_succ _ _

end FieldTheoryResults.Orbifold

end
