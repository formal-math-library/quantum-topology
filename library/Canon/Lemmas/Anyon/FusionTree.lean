/-
Fusion trees of a state of a block of anyons.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.FusionTreeWitness
import Canon.Lemmas.Anyon.LineProtocol

/-!
# Definite charges of intervals and fusion trees

The projection of an interval of a line at either end and of the whole line, the charges that are
definite in every state, and the elementary properties of fusion trees.

## Main results

* `Anyon.intervalProj_zero_left`, `Anyon.intervalProj_zero_right`, `Anyon.intervalProj_all`.
* `Anyon.hasDefiniteCharge_one`, `Anyon.hasDefiniteCharge_all`.
* `Anyon.HasFusionTree.spec`, `Anyon.HasFusionTree.split`, `Anyon.HasFusionTree.smul`.
* `Anyon.hasFusionTree_of_initial`: definite charges of the initial segments give the tree that
  fuses one anyon after another.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The projection of the first `j` anyons is the projection of the first factor of the split
line. -/
theorem intervalProj_zero_left (x : C) (c : SimpleClass C) (j l : ℕ) :
    intervalProj x c 0 j l =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add (j + l))) ≫
        ((lineSplit x j l).hom ≫ chargeProj c (chargeTensor (List.replicate j x)) ▷
          chargeTensor (List.replicate l x) ≫ (lineSplit x j l).inv) ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add (j + l)).symm)
            := by
  have h : ∀ n, (lineSplit x 0 n).hom =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add n)) ≫
        (λ_ (chargeTensor (List.replicate n x))).inv := by
    intro n
    rfl
  have h' : ∀ n, (lineSplit x 0 n).inv = (λ_ (chargeTensor (List.replicate n x))).hom ≫
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add n).symm) := fun n =>
    rfl
  rw [intervalProj, h, h']
  generalize (lineSplit x j l).hom ≫ _ = P
  change (eqToHom _ ≫ (λ_ _).inv) ≫ (𝟙_ C) ◁ P ≫ (λ_ _).hom ≫ eqToHom _ = _
  simp

/-- Conjugation by an isomorphism carries a charge projection to a charge projection. -/
theorem conj_chargeProj (c : SimpleClass C) {X Y : C} (e : X ≅ Y) :
    e.hom ≫ chargeProj c Y ≫ e.inv = chargeProj c X := by
  rw [← Category.assoc, chargeProj_natural, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Conjugation of a charge projection beside the vacuum on the right. -/
theorem conj_chargeProj_whiskerRight (c : SimpleClass C) {X Y : C} (e : X ≅ Y ⊗ 𝟙_ C) :
    e.hom ≫ chargeProj c Y ▷ 𝟙_ C ≫ e.inv = chargeProj c X := by
  rw [← conj_chargeProj c (e ≪≫ ρ_ Y)]
  simp

/-- Conjugation of a charge projection beside the vacuum on the left. -/
theorem conj_chargeProj_whiskerLeft (c : SimpleClass C) {X Y : C} (e : X ≅ 𝟙_ C ⊗ Y) :
    e.hom ≫ 𝟙_ C ◁ chargeProj c Y ≫ e.inv = chargeProj c X := by
  rw [← conj_chargeProj c (e ≪≫ λ_ Y)]
  simp

/-- The projection of the last `j` anyons is the projection of the second factor of the split
line. -/
theorem intervalProj_zero_right (x : C) (c : SimpleClass C) (i j : ℕ) :
    intervalProj x c i j 0 = (lineSplit x i (j + 0)).hom ≫
      chargeTensor (List.replicate i x) ◁ chargeProj c (chargeTensor (List.replicate (j + 0) x)) ≫
        (lineSplit x i (j + 0)).inv := by
  have h : (lineSplit x j 0).hom ≫ chargeProj c (chargeTensor (List.replicate j x)) ▷ 𝟙_ C ≫
      (lineSplit x j 0).inv = chargeProj c (chargeTensor (List.replicate (j + 0) x)) :=
    conj_chargeProj_whiskerRight c (lineSplit x j 0)
  rw [intervalProj]
  exact congrArg (fun P => (lineSplit x i (j + 0)).hom ≫ _ ◁ P ≫ (lineSplit x i (j + 0)).inv) h

/-- The projection of all anyons is their charge projection. -/
theorem intervalProj_all (x : C) (c : SimpleClass C) (k : ℕ) :
    intervalProj x c 0 k 0 = chargeProj c (chargeTensor (List.replicate (0 + (k + 0)) x)) := by
  rw [intervalProj_zero_right]
  exact conj_chargeProj_whiskerLeft c (lineSplit x 0 (k + 0))

/-- Where the charge of a block is certain, so is the projection of an interval. -/
theorem intervalProj_eq_id (x : C) (c : SimpleClass C) (i j l : ℕ)
    (h : chargeProj c (chargeTensor (List.replicate j x)) = 𝟙 _) :
    intervalProj x c i j l = 𝟙 _ := by
  simp [intervalProj, h]

/-- A simple object has its own charge for certain. -/
theorem chargeProj_mk_self (t : C) [Simple t] : chargeProj (SimpleClass.mk t) t = 𝟙 t := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  exact (cancel_epi e.hom).1 ((comp_chargeProj _ e.hom).trans (Category.comp_id _).symm)

/-- A state of simple total charge has that charge for certain. -/
theorem comp_chargeProj_mk {t X : C} [Simple t] (f : t ⟶ X) :
    f ≫ chargeProj (SimpleClass.mk t) X = f := by
  rw [chargeProj_natural, chargeProj_mk_self, Category.id_comp]

/-- A single anyon of a simple charge has a definite charge in every state. -/
theorem hasDefiniteCharge_one (x : C) [Simple x] {k : ℕ} {t : C}
    (v : t ⟶ chargeTensor (List.replicate k x)) {i : ℕ} (hi : i < k) :
    HasDefiniteCharge x v i 1 := by
  have : Simple (chargeTensor (List.replicate 1 x)) := Simple.of_iso (ρ_ x)
  refine ⟨k - i - 1, by omega, SimpleClass.mk (chargeTensor (List.replicate 1 x)), ?_⟩
  rw [intervalProj_eq_id _ _ _ _ _ (chargeProj_mk_self _), Category.comp_id]

/-- The whole block has the total charge for certain. -/
theorem hasDefiniteCharge_all (x : C) {k : ℕ} {t : C} [Simple t]
    (v : t ⟶ chargeTensor (List.replicate k x)) : HasDefiniteCharge x v 0 k := by
  refine ⟨0, by omega, SimpleClass.mk t, ?_⟩
  rw [intervalProj_all, ← Category.assoc, comp_chargeProj_mk]

/-- The anyons of a tree have a definite charge, and a tree has an anyon. -/
theorem HasFusionTree.spec {x : C} {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)}
    {i j : ℕ} (h : HasFusionTree x v i j) : HasDefiniteCharge x v i j ∧ 0 < j := by
  induction h with
  | leaf h => exact ⟨h, one_pos⟩
  | node _ _ h ihl _ => exact ⟨h, by have := ihl.2; omega⟩

/-- A tree on at least two anyons is two trees joined. -/
theorem HasFusionTree.split {x : C} {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)}
    {i j : ℕ} (h : HasFusionTree x v i j) (hj : 1 < j) :
    ∃ j' l, j = j' + l ∧ HasFusionTree x v i j' ∧ HasFusionTree x v (i + j') l := by
  cases h with
  | leaf _ => omega
  | @node _ j l hl hr _ => exact ⟨j, l, rfl, hl, hr⟩

/-- A non-zero multiple of a state has the trees of the state. -/
theorem HasFusionTree.smul {x : C} {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)}
    (z : ℂ) {i j : ℕ} (h : HasFusionTree x v i j) : HasFusionTree x (z • v) i j := by
  have hd : ∀ {i j}, HasDefiniteCharge x v i j → HasDefiniteCharge x (z • v) i j := by
    rintro i j ⟨l, hl, c, hc⟩
    exact ⟨l, hl, c, by rw [Linear.smul_comp, Linear.smul_comp, hc]⟩
  induction h with
  | leaf h => exact .leaf (hd h)
  | node _ _ h ihl ihr => exact .node ihl ihr (hd h)

/-- If every initial segment of a block of anyons of simple charge has a definite charge, the tree
that fuses one anyon after another has definite charges. -/
theorem hasFusionTree_of_initial (x : C) [Simple x] {k : ℕ} {t : C}
    (v : t ⟶ chargeTensor (List.replicate k x))
    (h : ∀ j l : ℕ, ∀ h : k = j + l, ∃ d : SimpleClass C,
      v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h) ≫
          (lineSplit x j l).hom ≫
            chargeProj d (chargeTensor (List.replicate j x)) ▷ chargeTensor (List.replicate l x) =
        v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h) ≫
          (lineSplit x j l).hom) :
    ∀ j, j < k → HasFusionTree x v 0 (j + 1) := by
  have hd : ∀ j, j ≤ k → HasDefiniteCharge x v 0 j := by
    intro j hj
    obtain ⟨d, hd⟩ := h j (k - j) (by omega)
    refine ⟨k - j, by omega, d, ?_⟩
    have h1 := congrArg (fun f => f ≫ (lineSplit x j (k - j)).inv) hd
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    rw [intervalProj_zero_left]
    simp only [Category.assoc, eqToHom_trans_assoc]
    simp only [← Category.assoc] at h1 ⊢
    rw [h1, Category.assoc, eqToHom_trans]
  intro j hj
  induction j with
  | zero => exact .leaf (hasDefiniteCharge_one x v hj)
  | succ j ih =>
    exact .node (l := 1) (ih (by omega))
      (.leaf (hasDefiniteCharge_one x v (by omega))) (hd _ (by omega))

end Anyon
