import Canon.Lemmas.CobordismProgram.HalfDualizable.Kernels
import Canon.Lemmas.CobordismProgram.HalfDualizable.Zigzag

/-!
# The three-point space in the symmetric monoidal homotopy category

A copy of the three-point space is dual to another.  A bimodule to nothing has a right adjoint,
its negative turned around, and such an adjoint of an evaluation is never a coevaluation.

## Main results

* `CobordismProgram.HalfDualizableTarget.exists_kernel_adjoint`
* `CobordismProgram.HalfDualizableTarget.Reading.nonempty_exactPairing_ofSet`
* `CobordismProgram.HalfDualizableTarget.Reading.not_bijective_and_bijective`
-/

open CategoryTheory MonoidalCategory Finset HigherCat

namespace CobordismProgram.HalfDualizableTarget

open Colouring

/-- A bimodule of sets is compared on the colour `1`. -/
theorem le_of_val_one {S T : Finset ℕ} {f g : single S ⟶ single T}
    (h : ∀ a b, f.val 1 a b ≤ g.val 1 a b) : Hom.val f ≤ g.val :=
  Fin.forall_fin_two.2 ⟨fun a b => by rw [f.val_zero, g.val_zero], h⟩

/-- Every bimodule to nothing has a right adjoint in the order. -/
theorem exists_kernel_adjoint {S : Finset ℕ} (e : single S ⟶ single ∅) :
    ∃ g : single ∅ ⟶ single S,
      Hom.val (𝟙 (single S)) ≤ (e ≫ g).val ∧ (g ≫ e).val ≤ Hom.val (𝟙 (single ∅)) := by
  refine ⟨kernelHom (fun a b => -e.val 1 b a) fun a a' b b' => ?_,
    le_of_val_one fun a b => ?_, le_of_val_one fun a b => ?_⟩
  · have h := e.le_add_dist 1 b' b a' a
    simp only [dist_single, sum_empty, add_zero] at h ⊢
    have : ∑ i ∈ S, gap (b' i) (b i) = ∑ i ∈ S, gap (b i) (b' i) :=
      sum_congr rfl fun i _ => gap_comm _ _
    omega
  · refine le_trans ?_ (le_compVal e _ 1 a (fun _ => 0) b)
    have h := e.le_add_dist 1 b a (fun _ => 0) fun _ => 0
    rw [dist_self, dist_comm] at h
    simp only [id_val, kernelHom_val]
    omega
  · refine compVal_le fun y => le_of_eq ?_
    simp only [kernelHom_val, id_val, dist_single, sum_empty, neg_zero]
    rw [Hom.val_congr e (dist_self 1 y) (show (single ∅).dist 1 a b = 0 by simp [dist_single])]
    omega

/-- An endomorphism with which composition is bijective on one side is invertible. -/
theorem isIso_of_bijective_comp {D : Type*} [Category D] {A : D} (E : A ⟶ A)
    (hi : Function.Injective fun v : A ⟶ A => v ≫ E) (hs : ∃ v : A ⟶ A, v ≫ E = 𝟙 A) :
    IsIso E := by
  obtain ⟨v, hv⟩ := hs
  exact ⟨v, hi (by simp [hv]), hv⟩

/-- An endomorphism with which composition is bijective on the other side is invertible. -/
theorem isIso_of_bijective_comp' {D : Type*} [Category D] {A : D} (E : A ⟶ A)
    (hi : Function.Injective fun v : A ⟶ A => E ≫ v) (hs : ∃ v : A ⟶ A, E ≫ v = 𝟙 A) :
    IsIso E := by
  obtain ⟨v, hv⟩ := hs
  exact ⟨v, hv, hi (by simp [reassoc_of% hv])⟩

section Matrices

/-- The points `p` at `0` and `q` elsewhere. -/
def twoPoints (p q : Fin 3) (i : ℕ) : Fin 3 := if i = 0 then p else q

/-- The matrix of a bimodule out of two copies, as an endomorphism of one. -/
def downMatrix (e : single ({0} ∪ {1}) ⟶ single ∅) : single {0} ⟶ single {0} :=
  kernelHom (fun a b => e.val 1 (twoPoints (a 0) (b 0)) fun _ => 0) fun a a' b b' => by
    simpa [dist_single, twoPoints, sum_union, gap_self, add_assoc] using
      e.le_add_dist 1 (twoPoints (a 0) (b 0)) (twoPoints (a' 0) (b' 0)) (fun _ => 0) fun _ => 0

/-- The transposed matrix of a bimodule into two copies, as an endomorphism of one. -/
def upMatrix (g : single ∅ ⟶ single ({0} ∪ {1})) : single {0} ⟶ single {0} :=
  kernelHom (fun a b => g.val 1 (fun _ => 0) (twoPoints (b 0) (a 0))) fun a a' b b' => by
    have h := g.le_add_dist 1 (fun _ => 0) (fun _ => 0) (twoPoints (b 0) (a 0))
      (twoPoints (b' 0) (a' 0))
    simp [dist_single, twoPoints] at h
    simp only [sum_singleton]
    omega

/-- The values of a bimodule out of two copies are the entries of its matrix. -/
theorem downMatrix_entry (e : single ({0} ∪ {1}) ⟶ single ∅) (a z : ℕ → Fin 3) :
    entry (downMatrix e) (a 0) (a 1) = e.val 1 a z :=
  e.val_congr (by simp [dist_single, twoPoints, gap_self]) (by simp [dist_single])

/-- The values of a bimodule into two copies are the entries of its matrix. -/
theorem upMatrix_entry (g : single ∅ ⟶ single ({0} ∪ {1})) (a z : ℕ → Fin 3) :
    entry (upMatrix g) (z 1) (z 0) = g.val 1 a z :=
  g.val_congr (by simp [dist_single]) (by simp [dist_single, twoPoints, gap_self])

/-- A bimodule out of two copies is determined by its matrix. -/
theorem downMatrix_injective : Function.Injective downMatrix := fun e e' h =>
  Hom.ext_one fun a z => by rw [← downMatrix_entry e a z, h, downMatrix_entry]

/-- A bimodule into two copies is determined by its matrix. -/
theorem upMatrix_injective : Function.Injective upMatrix := fun g g' h =>
  Hom.ext_one fun a z => by rw [← upMatrix_entry g a z, h, upMatrix_entry]

/-- Every matrix is bent down. -/
theorem downMatrix_surjective : Function.Surjective downMatrix := fun M => by
  refine ⟨kernelHom (fun a _ => entry M (a 0) (a 1)) fun a a' b b' => ?_, Hom.ext_one fun a b => ?_⟩
  · simpa [sum_union, add_assoc] using entry_le_add M (a 0) (a' 0) (a 1) (a' 1)
  · rw [val_eq_entry M]
    rfl

/-- Every matrix is bent up. -/
theorem upMatrix_surjective : Function.Surjective upMatrix := fun M => by
  refine ⟨kernelHom (fun _ b => entry M (b 1) (b 0)) fun a a' b b' => ?_, Hom.ext_one fun a b => ?_⟩
  · have := entry_le_add M (b 1) (b' 1) (b 0) (b' 0)
    simp
    omega
  · rw [val_eq_entry M]
    rfl

variable (h01 : Disjoint ({0} : Finset ℕ) {1})

/-- An endomorphism before a bimodule out of two copies multiplies its matrix. -/
theorem downMatrix_sumHom (v : single {0} ⟶ single {0}) (e : single ({0} ∪ {1}) ⟶ single ∅) :
    downMatrix (sumHom h01 h01 v (𝟙 _) ≫ e) = v ≫ downMatrix e :=
  Hom.ext_one fun a z => by
    rw [show (downMatrix (sumHom h01 h01 v (𝟙 _) ≫ e)).val 1 a z =
      compVal (sumHom h01 h01 v (𝟙 _)) e 1 (twoPoints (a 0) (z 0)) fun _ => 0 from rfl]
    refine le_antisymm (compVal_le fun b => ?_) (compVal_le fun b => ?_)
    · refine le_trans ?_ (le_compVal v (downMatrix e) 1 a b z)
      rw [sumHom_val, val_eq_entry v, val_eq_entry v, val_eq_entry (downMatrix e),
        ← downMatrix_entry e b fun _ => 0, id_val, dist_single, sum_singleton]
      simp only [twoPoints]
      have := entry_le_add (downMatrix e) (b 0) (b 0) (b 1) (z 0)
      have := gap_comm (b 1) (z 0)
      simp only [gap_self, if_pos, if_neg (show ¬(1 = 0) by decide)] at *
      omega
    · refine le_trans ?_ (le_compVal _ e 1 _ (twoPoints (b 0) (z 0)) _)
      rw [sumHom_val, val_eq_entry v, val_eq_entry v, val_eq_entry (downMatrix e),
        ← downMatrix_entry e (twoPoints (b 0) (z 0)) fun _ => 0, id_val, dist_single, sum_singleton]
      simp [twoPoints, gap_self]

/-- An endomorphism after a bimodule into two copies multiplies its matrix. -/
theorem upMatrix_sumHom (g : single ∅ ⟶ single ({0} ∪ {1})) (v : single {0} ⟶ single {0}) :
    upMatrix (g ≫ sumHom h01 h01 v (𝟙 _)) = upMatrix g ≫ v :=
  Hom.ext_one fun a z => by
    rw [show (upMatrix (g ≫ sumHom h01 h01 v (𝟙 _))).val 1 a z =
      compVal g (sumHom h01 h01 v (𝟙 _)) 1 (fun _ => 0) (twoPoints (z 0) (a 0)) from rfl]
    refine le_antisymm (compVal_le fun b => ?_) (compVal_le fun b => ?_)
    · refine le_trans ?_ (le_compVal (upMatrix g) v 1 a b z)
      rw [sumHom_val, val_eq_entry v, val_eq_entry v, val_eq_entry (upMatrix g),
        ← upMatrix_entry g (fun _ => 0) b, id_val, dist_single, sum_singleton]
      simp only [twoPoints]
      have := entry_le_add (upMatrix g) (b 1) (a 0) (b 0) (b 0)
      simp only [gap_self, if_pos, if_neg (show ¬(1 = 0) by decide)] at *
      omega
    · refine le_trans ?_ (le_compVal g _ 1 _ (twoPoints (b 0) (a 0)) _)
      rw [sumHom_val, val_eq_entry v, val_eq_entry v, val_eq_entry (upMatrix g),
        ← upMatrix_entry g (fun _ => 0) (twoPoints (b 0) (a 0)), id_val, dist_single, sum_singleton]
      simp [twoPoints, gap_self]

/-- An adjoint pair has negative transposed matrices. -/
theorem upMatrix_eq_neg {e : single ({0} ∪ {1}) ⟶ single ∅} {g : single ∅ ⟶ single ({0} ∪ {1})}
    (hu : Hom.val (𝟙 (single ({0} ∪ {1}))) ≤ (e ≫ g).val)
    (hc : (g ≫ e).val ≤ Hom.val (𝟙 (single ∅))) (p q : Fin 3) :
    entry (upMatrix g) p q = -entry (downMatrix e) q p := by
  let a := twoPoints q p
  obtain ⟨b, hb, -⟩ := exists_compVal_eq e g 1 a a
  have h₁ := hu 1 a a
  rw [comp_val, hb, id_val, dist_self, ← downMatrix_entry e a b, ← upMatrix_entry g b a] at h₁
  have h₂ := (le_compVal g e 1 (fun _ => 0) a fun _ => 0).trans (hc 1 _ _)
  rw [id_val, dist_self, ← downMatrix_entry e a fun _ => 0,
    ← upMatrix_entry g (fun _ => 0) a] at h₂
  simp only [a, twoPoints, if_pos, if_neg (show ¬(1 = 0) by decide)] at h₁ h₂
  omega

end Matrices

namespace Reading

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (R : Reading A)
variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (h : InducedComparisons A)

/-- The empty tuple of no sets. -/
def noSets : Colouring 0 := ⟨fun _ => 0, by simp⟩

/-- The unit is the empty set. -/
noncomputable def emptyIso : 𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ R.ofSet ∅ :=
  h.unitIso.app ((R.obj 0).obj noSets) ≪≫
    eqToIso (R.map_obj (SegalGamma.unitHom (1 : ℕ)) noSets (Colouring.ext (funext fun _ =>
      (SegalGamma.unitHom (1 : ℕ)).hom.map_point.trans (by simp [single]))))

/-- The evaluation of two copies. -/
noncomputable def cap (i j : ℕ) (hij : i ≠ j) : R.ofSet {i} ⊗ R.ofSet {j} ⟶ 𝟙_ _ :=
  (R.unionIso h (disjoint_singleton.2 hij)).hom ≫ (R.obj 1).map (capHom i j hij) ≫
    (R.emptyIso h).inv

/-- The coevaluation of two copies. -/
noncomputable def cup (i j : ℕ) (hij : i ≠ j) : 𝟙_ _ ⟶ R.ofSet {i} ⊗ R.ofSet {j} :=
  (R.emptyIso h).hom ≫ (R.obj 1).map (cupHom i j hij) ≫
    (R.unionIso h (disjoint_singleton.2 hij)).inv

/-- The evaluation of renamed copies is the renamed evaluation. -/
theorem tensorHom_cap {i j i' j' : ℕ} (hij : i ≠ j) (hij' : i' ≠ j') :
    ((R.obj 1).map (renameHom i i') ⊗ₘ (R.obj 1).map (renameHom j j')) ≫ R.cap h i' j' hij' =
      R.cap h i j hij := by
  simp only [cap]
  rw [← Category.assoc, R.tensorHom_unionIso h (disjoint_singleton.2 hij), Category.assoc,
    ← Functor.map_comp_assoc, sumHom_comp_capHom hij hij']

/-- The first zigzag of three different copies is invertible. -/
theorem isIso_zig {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIso (R.cup h i j hij ▷ R.ofSet {k} ≫ (α_ _ _ _).hom ≫ R.ofSet {i} ◁ R.cap h j k hjk) := by
  let d₁ : Disjoint (∅ : Finset ℕ) {k} := disjoint_empty_left _
  let d₂ : Disjoint ({i} : Finset ℕ) ∅ := disjoint_empty_right _
  let dl : Disjoint ({i} ∪ {j} : Finset ℕ) {k} :=
    disjoint_union_left.2 ⟨disjoint_singleton.2 hik, disjoint_singleton.2 hjk⟩
  let dr : Disjoint ({i} : Finset ℕ) ({j} ∪ {k}) :=
    disjoint_union_right.2 ⟨disjoint_singleton.2 hij, disjoint_singleton.2 hik⟩
  have hM := sumHom_cupHom_capHom hij hjk hik
  have e₁ : (R.obj 1).map (cupHom i j hij) ▷ R.ofSet {k} =
      (R.unionIso h d₁).hom ≫ (R.obj 1).map (sumHom d₁ dl (cupHom i j hij) (𝟙 _)) ≫
        (R.unionIso h dl).inv := by
    rw [← Category.assoc, ← R.tensorHom_unionIso h d₁ dl, CategoryTheory.Functor.map_id,
      tensorHom_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : R.ofSet {i} ◁ (R.obj 1).map (capHom j k hjk) =
      (R.unionIso h dr).hom ≫ (R.obj 1).map (sumHom dr d₂ (𝟙 _) (capHom j k hjk)) ≫
        (R.unionIso h d₂).inv := by
    rw [← Category.assoc, ← R.tensorHom_unionIso h dr d₂, CategoryTheory.Functor.map_id,
      id_tensorHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₃ : (R.unionIso h dl).inv ≫ (R.unionIso h (disjoint_singleton.2 hij)).inv ▷ R.ofSet {k} ≫
      (α_ _ _ _).hom ≫ R.ofSet {i} ◁ (R.unionIso h (disjoint_singleton.2 hjk)).hom ≫
        (R.unionIso h dr).hom = (R.obj 1).map (eqToHom (congrArg single (union_assoc _ _ _))) := by
    rw [eqToHom_map, ← cancel_mono (eqToHom (congrArg R.ofSet (union_assoc {i} {j} {k}).symm))]
    simp only [Category.assoc]
    rw [R.associator_unionIso h (disjoint_singleton.2 hij) (disjoint_singleton.2 hik)
      (disjoint_singleton.2 hjk), inv_hom_whiskerRight_assoc, Iso.inv_hom_id, eqToHom_trans]
    rfl
  simp only [cup, cap, comp_whiskerRight, whiskerLeft_comp, Category.assoc, e₁, e₂]
  rw [reassoc_of% e₃, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc]
  infer_instance

/-- The second zigzag of three different copies is invertible. -/
theorem isIso_zag {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIso (R.ofSet {i} ◁ R.cup h j k hjk ≫ (α_ _ _ _).inv ≫ R.cap h i j hij ▷ R.ofSet {k}) := by
  let d₁ : Disjoint ({i} : Finset ℕ) ∅ := disjoint_empty_right _
  let d₂ : Disjoint (∅ : Finset ℕ) {k} := disjoint_empty_left _
  let dl : Disjoint ({i} ∪ {j} : Finset ℕ) {k} :=
    disjoint_union_left.2 ⟨disjoint_singleton.2 hik, disjoint_singleton.2 hjk⟩
  let dr : Disjoint ({i} : Finset ℕ) ({j} ∪ {k}) :=
    disjoint_union_right.2 ⟨disjoint_singleton.2 hij, disjoint_singleton.2 hik⟩
  have hM := sumHom_capHom_cupHom hij hjk hik
  have e₁ : R.ofSet {i} ◁ (R.obj 1).map (cupHom j k hjk) =
      (R.unionIso h d₁).hom ≫ (R.obj 1).map (sumHom d₁ dr (𝟙 _) (cupHom j k hjk)) ≫
        (R.unionIso h dr).inv := by
    rw [← Category.assoc, ← R.tensorHom_unionIso h d₁ dr, CategoryTheory.Functor.map_id,
      id_tensorHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : (R.obj 1).map (capHom i j hij) ▷ R.ofSet {k} =
      (R.unionIso h dl).hom ≫ (R.obj 1).map (sumHom dl d₂ (capHom i j hij) (𝟙 _)) ≫
        (R.unionIso h d₂).inv := by
    rw [← Category.assoc, ← R.tensorHom_unionIso h dl d₂, CategoryTheory.Functor.map_id,
      tensorHom_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₃ : (R.unionIso h dr).inv ≫ R.ofSet {i} ◁ (R.unionIso h (disjoint_singleton.2 hjk)).inv ≫
      (α_ _ _ _).inv ≫ (R.unionIso h (disjoint_singleton.2 hij)).hom ▷ R.ofSet {k} ≫
        (R.unionIso h dl).hom =
      (R.obj 1).map (eqToHom (congrArg single (union_assoc _ _ _).symm)) := by
    rw [eqToHom_map, ← R.associator_unionIso h (disjoint_singleton.2 hij)
      (disjoint_singleton.2 hik) (disjoint_singleton.2 hjk), Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
  simp only [cup, cap, comp_whiskerRight, whiskerLeft_comp, Category.assoc, e₁, e₂]
  rw [reassoc_of% e₃, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc]
  infer_instance

include h in
/-- **The three-point space is dualizable.** -/
theorem nonempty_exactPairing_ofSet : Nonempty (ExactPairing (R.ofSet {0}) (R.ofSet {1})) := by
  have h10 : (1 : ℕ) ≠ 0 := by decide
  let r : ∀ i j : ℕ, R.ofSet {i} ≅ R.ofSet {j} := fun i j => (R.obj 1).mapIso (renameIso i j)
  have r_self : ∀ i, (r i i).hom = 𝟙 _ := fun i =>
    (congrArg (R.obj 1).map (renameHom_self i)).trans ((R.obj 1).map_id _)
  have c₁ : R.cap h 1 0 h10 = R.ofSet {1} ◁ (r 0 2).hom ≫ R.cap h 1 2 (by decide) := by
    rw [← R.tensorHom_cap h h10 (i' := 1) (j' := 2) (by decide), ← id_tensorHom, ← r_self 1]
    rfl
  have c₂ : R.cap h 1 0 h10 = (r 1 3).hom ▷ R.ofSet {0} ≫ R.cap h 3 0 (by decide) := by
    rw [← R.tensorHom_cap h h10 (i' := 3) (j' := 0) (by decide), ← tensorHom_id, ← r_self 0]
    rfl
  refine nonempty_exactPairing_of_isIso_zigzag (R.cup h 0 1 (by decide)) (R.cap h 1 0 h10) ?_ ?_
  · have := R.isIso_zig h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    rw [c₁, whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    infer_instance
  · have := R.isIso_zag h (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    rw [c₂, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc]
    infer_instance

variable [(R.obj 1).Full] [(R.obj 1).Faithful]

include h in
/-- **No coevaluation is right adjoint to an evaluation.** -/
theorem not_bijective_and_bijective (h01 : Disjoint ({0} : Finset ℕ) {1})
    (e : single ({0} ∪ {1}) ⟶ single ∅) (g : single ∅ ⟶ single ({0} ∪ {1}))
    (hu : Hom.val (𝟙 (single ({0} ∪ {1}))) ≤ (e ≫ g).val)
    (hc : (g ≫ e).val ≤ Hom.val (𝟙 (single ∅)))
    (he : Function.Bijective fun v : R.ofSet {0} ⟶ R.ofSet {0} => v ▷ R.ofSet {1} ≫
      (R.unionIso h h01).hom ≫ (R.obj 1).map e ≫ (R.emptyIso h).inv)
    (hg : Function.Bijective fun v : R.ofSet {0} ⟶ R.ofSet {0} =>
      ((R.emptyIso h).hom ≫ (R.obj 1).map g ≫ (R.unionIso h h01).inv) ≫ v ▷ R.ofSet {1}) :
    False := by
  have down : ∀ v : single {0} ⟶ single {0}, (R.obj 1).map v ▷ R.ofSet {1} ≫
      (R.unionIso h h01).hom ≫ (R.obj 1).map e ≫ (R.emptyIso h).inv =
      (R.unionIso h h01).hom ≫ (R.obj 1).map (sumHom h01 h01 v (𝟙 _) ≫ e) ≫
        (R.emptyIso h).inv := fun v => by
    rw [← tensorHom_id, ← CategoryTheory.Functor.map_id (R.obj 1), ← Category.assoc,
      R.tensorHom_unionIso h h01 h01, Category.assoc]
    exact congrArg ((R.unionIso h h01).hom ≫ ·)
      ((R.obj 1).map_comp_assoc (sumHom h01 h01 v (𝟙 _)) e (R.emptyIso h).inv).symm
  have up : ∀ v : single {0} ⟶ single {0},
      ((R.emptyIso h).hom ≫ (R.obj 1).map g ≫ (R.unionIso h h01).inv) ≫
        (R.obj 1).map v ▷ R.ofSet {1} =
      (R.emptyIso h).hom ≫ (R.obj 1).map (g ≫ sumHom h01 h01 v (𝟙 _)) ≫
        (R.unionIso h h01).inv := fun v => by
    rw [← cancel_mono (R.unionIso h h01).hom]
    rw [← tensorHom_id, ← CategoryTheory.Functor.map_id (R.obj 1)]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      R.tensorHom_unionIso h h01 h01, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.map_comp]
  have : IsIso (downMatrix e) := by
    refine isIso_of_bijective_comp _ (fun v w hvw => ?_) ?_
    · change v ≫ downMatrix e = w ≫ downMatrix e at hvw
      rw [← downMatrix_sumHom h01, ← downMatrix_sumHom h01] at hvw
      refine (R.obj 1).map_injective (he.1 ?_)
      simp only [down, downMatrix_injective hvw]
    · obtain ⟨k, hk⟩ := downMatrix_surjective (𝟙 _)
      obtain ⟨V, hV⟩ := he.2 ((R.unionIso h h01).hom ≫ (R.obj 1).map k ≫ (R.emptyIso h).inv)
      obtain ⟨v, rfl⟩ := (R.obj 1).map_surjective V
      simp only [down, cancel_epi, cancel_mono] at hV
      exact ⟨v, by rw [← downMatrix_sumHom h01, (R.obj 1).map_injective hV, hk]⟩
  refine not_isIso_of_eq_neg _ (upMatrix g) (upMatrix_eq_neg hu hc) ?_
  refine isIso_of_bijective_comp' _ (fun v w hvw => ?_) ?_
  · change upMatrix g ≫ v = upMatrix g ≫ w at hvw
    rw [← upMatrix_sumHom h01, ← upMatrix_sumHom h01] at hvw
    refine (R.obj 1).map_injective (hg.1 ?_)
    simp only [up, upMatrix_injective hvw]
  · obtain ⟨k, hk⟩ := upMatrix_surjective (𝟙 _)
    obtain ⟨V, hV⟩ := hg.2 ((R.emptyIso h).hom ≫ (R.obj 1).map k ≫ (R.unionIso h h01).inv)
    obtain ⟨v, rfl⟩ := (R.obj 1).map_surjective V
    simp only [up, cancel_epi, cancel_mono] at hV
    exact ⟨v, by rw [← upMatrix_sumHom h01, (R.obj 1).map_injective hV, hk]⟩

end Reading

end CobordismProgram.HalfDualizableTarget
