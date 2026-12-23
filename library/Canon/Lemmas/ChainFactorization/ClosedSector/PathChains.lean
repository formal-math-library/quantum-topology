/-
Tensors of the arrows of paths along a given sequence of objects.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor

/-!
# Tensors along a sequence of objects

In the category of an extended Calabi–Yau category the tensors of the arrows of paths along a
given sequence of objects carry the sum of the differentials of the single arrows.  The product of
the arrows, with the sign of the weight, is a quasi-isomorphism from these tensors to the value at
the intervals of the sequence: add one arrow at a time and use the comparison maps.

* `UnitalExtendedCalabiYau.sequenceWords`: the tensors along a sequence of objects.
* `UnitalExtendedCalabiYau.isHomologyIso_sequenceValue`: their comparison with the value.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver
open scoped TensorProduct

namespace ChainFactorization

noncomputable section

section Quiver

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K} {M : Type*} [AddCommGroup M]
  [Module K M]

/-- A linear map on tensors of arrows, from functions of paths that are linear in each arrow. -/
def ofPaths (F : ∀ X Y : Q.Obj, Path X Y → M) (hF : ∀ X Y, IsArrowLinear (F X Y)) :
    TensorAlgebra K (Arrows Q) →ₗ[K] M :=
  extend ⟨fun q => q.elim 0 fun p => F p.1 p.2.1 p.2.2, fun X Y => hF X Y⟩

theorem ofPaths_pathWord (F : ∀ X Y : Q.Obj, Path X Y → M) (hF : ∀ X Y, IsArrowLinear (F X Y))
    {X Y : Q.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    ofPaths F hF (pathWord t) = F X Y t := by
  rcases t with _ | ⟨p, e⟩
  · exact absurd rfl ht
  · exact extend_pathWord p e _

theorem IsArrowLinear.iteLengthEq {X Y : Q.Obj} {G : Path X Y → M} (hG : IsArrowLinear G)
    (m : ℕ) : IsArrowLinear fun t => if t.length = m then G t else 0 := fun _ _ _ p c f g s => by
  beta_reduce
  simp only [Path.length_comp, Path.length_cons]
  split_ifs
  · exact hG.map_combination p c f g s
  · simp

variable (A : AInfinityCategory Q)

/-- The sum over the blocks of one arrow of a path. -/
def singleBlocks {X Y : Q.Obj} (t : Path X Y) : TensorAlgebra K (Arrows Q) :=
  splitSum t fun _ u r => splitSum r fun _ v x => if v.length = 1 then blockTerm A u v x else 0

theorem isArrowLinear_singleBlocks {X Y : Q.Obj} :
    IsArrowLinear (singleBlocks A : Path X Y → _) := by
  refine isArrowLinear_splitSum (fun U r => ?_) (fun U u => ?_)
  · intro Z W n p c f g s
    beta_reduce
    rw [← splitSum_smul, ← splitSum_add]
    refine splitSum_congr r fun W v x => ?_
    split_ifs
    · have h := isArrowLinear_pathWord.map_combination p c f g s
      simp only [blockTerm]
      rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s, h, add_mul, add_mul,
        smul_add, smul_mul_assoc, smul_mul_assoc, smul_comm]
    · simp
  · refine isArrowLinear_splitSum (fun W x => ?_) (fun W v => ?_)
    · exact IsArrowLinear.iteLengthEq (isArrowLinear_const_smul
        (((isArrowLinear_mu A).map (letter Q U W)).map
          (LinearMap.mulRight K (pathWord x) ∘ₗ LinearMap.mulLeft K (pathWord u))) _) 1
    · by_cases h : v.length = 1
      · simp only [if_pos h]
        exact isArrowLinear_const_smul (isArrowLinear_pathWord.map
          (LinearMap.mulLeft K (pathWord u * letter Q U W (A.μ v)))) _
      · simp only [if_neg h]
        exact isArrowLinear_zero

/-- The differentials of the single arrows of a tensor, with the signs of the suspension. -/
def singleD : Module.End K (TensorAlgebra K (Arrows Q)) :=
  ofPaths (fun _ _ t => singleBlocks A t) fun _ _ => isArrowLinear_singleBlocks A

theorem singleD_pathWord {X Y : Q.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    singleD A (pathWord t) = singleBlocks A t :=
  ofPaths_pathWord _ _ t ht

variable (Q) in
/-- The sign of the suspended degree of a tensor. -/
def tensorSign : Module.End K (TensorAlgebra K (Arrows Q)) :=
  ofPaths (fun _ _ t => ((shiftedSign t).negOnePow : ℤ) • pathWord t) fun _ _ =>
    isArrowLinear_pathWord.signSmul fun i => (i.negOnePow : ℤ)

theorem tensorSign_pathWord {X Y : Q.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    tensorSign Q (pathWord t) = ((shiftedSign t).negOnePow : ℤ) • pathWord t :=
  ofPaths_pathWord _ _ t ht

theorem length_cons_ne_zero {X Y Z : Q.Obj} (p : Path X Y) (e : Y ⟶ Z) :
    (p.cons e).length ≠ 0 :=
  Nat.succ_ne_zero _

/-- The last arrow of a path split off. -/
def splitLast {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y →
    TensorAlgebra K (Arrows Q) ⊗[K] Arrows Q
  | _, .nil => 0
  | _, .cons (b := Y) p e => pathWord p ⊗ₜ arrowsIncl Q Y _ e.2.1

theorem isArrowLinear_splitLast {X Y : Q.Obj} :
    IsArrowLinear (splitLast : Path X Y → _) := fun Z W n p c f g s => by
  rcases s with _ | ⟨s, e⟩
  · simp only [Path.comp_nil, splitLast, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  · simp only [Path.comp_cons, splitLast]
    rw [isArrowLinear_pathWord.map_combination p c f g s, TensorProduct.add_tmul,
      TensorProduct.smul_tmul']

/-- What holds for homogeneous morphisms and is additive holds for all. -/
theorem hom_induction {Y Z : Q.Obj} {P : Q.Hom Y Z → Prop} (h₀ : P 0)
    (hadd : ∀ e f, P e → P f → P (e + f)) (hh : ∀ n (f : Q.homDeg Y Z n), P f)
    (e : Q.Hom Y Z) : P e := by
  classical
  have he : e ∈ ⨆ n, Q.homDeg Y Z n :=
    (Q.isInternal Y Z).submodule_iSup_eq_top ▸ Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := P) he (fun n f hf => hh n ⟨f, hf⟩) h₀ hadd

end Quiver

namespace UnitalExtendedCalabiYau

section Ring

variable {K : Type w} [CommRing K] {Λ : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

variable (Φ) in
/-- The tensors of the arrows of paths along the objects `L`. -/
def sequenceWords (L : List Λ) : Submodule K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  Submodule.span K {w | ∃ (X Y : Φ.intervalQuiver.Obj) (t : Path X Y),
    t.length ≠ 0 ∧ pathObjs t = L ∧ w = pathWord t}

theorem pathWord_mem_sequenceWords {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (ht : t.length ≠ 0) {L : List Λ} (hL : pathObjs t = L) :
    pathWord t ∈ Φ.sequenceWords L :=
  Submodule.subset_span ⟨X, Y, t, ht, hL, rfl⟩

theorem sequenceWords_induction {L : List Λ} {P : TensorAlgebra K (Arrows Φ.intervalQuiver) → Prop}
    (h₀ : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : K) a, P a → P (c • a))
    (hword : ∀ (X Y : Φ.intervalQuiver.Obj) (t : Path X Y), t.length ≠ 0 → pathObjs t = L →
      P (pathWord t))
    {w : TensorAlgebra K (Arrows Φ.intervalQuiver)} (hw : w ∈ Φ.sequenceWords L) : P w := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨X, Y, t, ht, hL, rfl⟩ := hw; exact hword X Y t ht hL
  | zero => exact h₀
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

theorem sequenceWords_ext {L : List Λ} {N : Type*} [AddCommGroup N] [Module K N]
    {f g : Φ.sequenceWords L →ₗ[K] N}
    (h : ∀ (X Y : Φ.intervalQuiver.Obj) (t : Path X Y) (ht : t.length ≠ 0)
      (hL : pathObjs t = L), f ⟨_, pathWord_mem_sequenceWords t ht hL⟩ =
        g ⟨_, pathWord_mem_sequenceWords t ht hL⟩) : f = g := by
  refine LinearMap.ext fun ⟨w, hw⟩ => ?_
  have key : ∀ hw' : w ∈ Φ.sequenceWords L, f ⟨w, hw'⟩ = g ⟨w, hw'⟩ := by
    refine sequenceWords_induction (P := fun w => ∃ hw' : w ∈ Φ.sequenceWords L,
      f ⟨w, hw'⟩ = g ⟨w, hw'⟩) ⟨zero_mem _, ?_⟩ ?_ ?_
      (fun X Y t ht hL => ⟨_, h X Y t ht hL⟩) hw |>.elim fun _ e _ => e
    · exact (map_zero f).trans (map_zero g).symm
    · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨add_mem ha hb, (map_add f ⟨a, ha⟩ ⟨b, hb⟩).trans ((congrArg₂ (· + ·) ea eb).trans
        (map_add g ⟨a, ha⟩ ⟨b, hb⟩).symm)⟩
    · rintro c a ⟨ha, ea⟩
      exact ⟨Submodule.smul_mem _ c ha, (map_smul f c ⟨a, ha⟩).trans
        ((congrArg (c • ·) ea).trans (map_smul g c ⟨a, ha⟩).symm)⟩
  exact key hw

theorem singleBlocks_mem {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    singleBlocks Φ.toAInfinityCategory t ∈ Φ.sequenceWords (pathObjs t) := by
  refine splitSum_mem _ t fun U u r hu => splitSum_mem _ r fun V v x hv => ?_
  split_ifs with h
  · rw [blockTerm_eq]
    refine zsmul_mem (pathWord_mem_sequenceWords _ (by
      rw [Path.length_comp, Path.length_cons]; omega) ?_) _
    subst hu hv
    rcases v with _ | ⟨_ | ⟨_, _⟩, f⟩
    · simp at h
    · rw [← Path.comp_assoc, Path.comp_cons, Path.comp_nil, pathObjs_cons_comp,
        pathObjs_cons_comp]
    · simp at h
  · exact zero_mem _

theorem singleD_mem {L : List Λ} (w : TensorAlgebra K (Arrows Φ.intervalQuiver))
    (hw : w ∈ Φ.sequenceWords L) :
    singleD Φ.toAInfinityCategory w ∈ Φ.sequenceWords L := by
  refine sequenceWords_induction (P := fun w => singleD Φ.toAInfinityCategory w ∈
    Φ.sequenceWords L) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) (fun X Y t ht hL => ?_) hw
  rw [singleD_pathWord _ t ht, ← hL]
  exact singleBlocks_mem t

theorem tensorSign_mem {L : List Λ} (w : TensorAlgebra K (Arrows Φ.intervalQuiver))
    (hw : w ∈ Φ.sequenceWords L) :
    tensorSign Φ.intervalQuiver w ∈ Φ.sequenceWords L := by
  refine sequenceWords_induction (P := fun w => tensorSign Φ.intervalQuiver w ∈
    Φ.sequenceWords L) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) (fun X Y t ht hL => ?_) hw
  rw [tensorSign_pathWord t ht]
  exact zsmul_mem (pathWord_mem_sequenceWords t ht hL) _

variable (Φ) in
/-- The differential of the tensors along `L`. -/
def sequenceD (L : List Λ) : Φ.sequenceWords L →ₗ[K] Φ.sequenceWords L :=
  (singleD Φ.toAInfinityCategory).restrict singleD_mem

variable (Φ) in
/-- The sign of the suspended degree on the tensors along `L`. -/
def sequenceSign (L : List Λ) : Φ.sequenceWords L →ₗ[K] Φ.sequenceWords L :=
  (tensorSign Φ.intervalQuiver).restrict tensorSign_mem

/-- The sign anticommutes with the differential, as every single operation raises the suspended
degree by one. -/
theorem sequenceD_sequenceSign (L : List Λ) :
    Φ.sequenceD L ∘ₗ Φ.sequenceSign L + Φ.sequenceSign L ∘ₗ Φ.sequenceD L = 0 := by
  refine sequenceWords_ext fun X Y t ht hL => Subtype.ext ?_
  simp only [sequenceD, sequenceSign, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, Submodule.coe_add, LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero,
    tensorSign_pathWord t ht, map_zsmul, singleD_pathWord _ t ht, singleBlocks]
  show ((((shiftedSign t).negOnePow : ℤ) • LinearMap.id + tensorSign Φ.intervalQuiver :
    Module.End K (TensorAlgebra K (Arrows Φ.intervalQuiver))).toAddMonoidHom) (splitSum t _) = 0
  rw [splitSum_map]
  refine (splitSum_congr_mem t fun U u r hu => ?_).trans (splitSum_zero t)
  rw [splitSum_map]
  refine (splitSum_congr_mem r fun V v x hv => ?_).trans (splitSum_zero r)
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  split_ifs with h
  · rw [blockTerm_eq, map_zsmul, tensorSign_pathWord _ (by
      rw [Path.length_comp, Path.length_cons]; omega), smul_smul, smul_smul, ← Units.val_mul,
      ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, ← add_smul]
    subst hu hv
    rw [shiftedSign_comp, shiftedSign_comp, shiftedSign_comp, shiftedSign_muArrow,
      show shiftedSign u + (shiftedSign u + shiftedSign v + 1 + shiftedSign x) =
        shiftedSign u + (shiftedSign v + shiftedSign x) + shiftedSign u + 1 by ring,
      negOnePow_succ, add_neg_cancel, zero_smul]
  · simp

variable (Φ) in
/-- The product of the arrows, with the sign of the weight. -/
def signedValue : TensorAlgebra K (Arrows Φ.intervalQuiver) →ₗ[K] Φ.Values :=
  ofPaths (fun _ _ t => ((weight t).negOnePow : ℤ) • pathValue t) fun X Y Z W n p c f g s => by
    have hw : ∀ f g : Φ.intervalQuiver.homDeg Z W n,
        weight ((p.cons ⟨n, f⟩).comp s) = weight ((p.cons ⟨n, g⟩).comp s) := fun f g => by
      simp only [weight_comp, weight, pathDeg]
    beta_reduce
    rw [hw (c • f + g) f, hw g f, pathValue_update, smul_add, smul_comm]

theorem signedValue_pathWord {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    Φ.signedValue (pathWord t) = ((weight t).negOnePow : ℤ) • pathValue t :=
  ofPaths_pathWord _ _ t ht

variable (Φ) in
/-- The comparison of the tensors along `L` with the value at its intervals. -/
def sequenceValue (L : List Λ) : Φ.sequenceWords L →ₗ[K] Φ.obj (arcs L) :=
  Φ.valueProj (arcs L) ∘ₗ Φ.signedValue ∘ₗ (Φ.sequenceWords L).subtype

/-- The comparison on the word of a path, from its product. -/
theorem sequenceValue_pathWord {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0)
    {L : List Λ} (hL : pathObjs t = L) {x : Φ.obj (arcs L)}
    (hx : pathValue t = Φ.valueIncl (arcs L) x) :
    Φ.sequenceValue L ⟨_, pathWord_mem_sequenceWords t ht hL⟩ =
      ((weight t).negOnePow : ℤ) • x := by
  rw [sequenceValue, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    signedValue_pathWord t ht, hx, map_zsmul, valueProj_incl]

theorem exists_pathValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0)
    {L : List Λ} (hL : pathObjs t = L) :
    ∃ x ∈ Φ.deg (arcs L) (-pathDeg t), pathValue t = Φ.valueIncl (arcs L) x :=
  (isValue_pathValue t ht).congr (by rw [← hL, arcs_pathObjs]) rfl

/-- The single operation of one arrow is the differential. -/
theorem mu_single {Y Z : Φ.intervalQuiver.Obj} (e : Y ⟶ Z) :
    Φ.toAInfinityCategory.μ (Path.nil.cons e) =
      Φ.toComplexFamily.d ([(Y, Z)] : List (Λ × Λ)) e.2.1 := by
  refine valueIncl_injective (Φ := Φ) _ ?_
  show Φ.valueIncl _ (((weight (Path.nil.cons e)).negOnePow : ℤ) • keller (Path.nil.cons e)) = _
  rw [map_zsmul, valueIncl_keller, opValue, dif_neg (by simp), if_pos (by simp), pathValue,
    leftMul, LinearMap.id_apply, arrowValue]
  erw [dValues_incl]
  simp [weight, pathDeg]

/-- Splitting off the last arrow. -/
theorem singleBlocks_cons {X Y Z : Φ.intervalQuiver.Obj} (p : Path X Y) (e : Y ⟶ Z) :
    singleBlocks Φ.toAInfinityCategory (p.cons e) =
      singleBlocks Φ.toAInfinityCategory p * letter Φ.intervalQuiver Y Z e.2.1 +
        ((shiftedSign p).negOnePow : ℤ) • (pathWord p * letter Φ.intervalQuiver Y Z
          (Φ.toComplexFamily.d ([(Y, Z)] : List (Λ × Λ)) e.2.1)) := by
  rw [singleBlocks, splitSum_cons]
  simp only [splitSum_cons, splitSum_add]
  rw [show splitSum (Path.nil : Path Z Z) (fun _ v x => if v.length = 1 then
      blockTerm Φ.toAInfinityCategory (p.cons e) v x else 0) = 0 by
    simp [splitSum, splits], add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [singleBlocks, ← LinearMap.mulRight_apply K, ← LinearMap.toAddMonoidHom_coe, splitSum_map]
    refine splitSum_congr p fun U u r => ?_
    rw [splitSum_map]
    refine splitSum_congr r fun V v x => ?_
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.mulRight_apply]
    split_ifs
    · simp only [blockTerm, pathWord, smul_mul_assoc, mul_assoc]
    · rw [zero_mul]
  · simp only [Path.length_cons, Nat.add_eq_right]
    rw [splitSum_last p fun U u r =>
      blockTerm Φ.toAInfinityCategory u (r.cons e) Path.nil]
    rw [blockTerm, mu_single, pathWord, mul_one]

/-- The product map to the tensors along one more object. -/
def mulLetter (L : List Λ) (b c : Φ.intervalQuiver.Obj) :
    Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c →ₗ[K]
      TensorAlgebra K (Arrows Φ.intervalQuiver) :=
  LinearMap.mul' K _ ∘ₗ
    TensorProduct.map (Φ.sequenceWords L).subtype (letter Φ.intervalQuiver b c)

theorem mulLetter_tmul (L : List Λ) (b c : Φ.intervalQuiver.Obj) (x : Φ.sequenceWords L)
    (e : Φ.intervalQuiver.Hom b c) :
    mulLetter L b c (x ⊗ₜ e) = x.1 * letter Φ.intervalQuiver b c e := by
  simp [mulLetter]

theorem end_eq_of_pathObjs {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) {L : List Λ}
    (hL : pathObjs t = L) (hne : L ≠ []) : Y = L.getLast hne := by
  subst hL
  exact (congrArg Prod.snd (span_pathObjs t hne)).symm

theorem range_mulLetter {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj) :
    LinearMap.range (mulLetter L b c) = Φ.sequenceWords (L ++ ([c] : List Λ)) := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
    | tmul x e =>
      obtain ⟨x, hx⟩ := x
      rw [mulLetter_tmul]
      refine sequenceWords_induction (P := fun x => x * letter Φ.intervalQuiver b c e ∈
        Φ.sequenceWords (L ++ ([c] : List Λ))) (by simp)
        (fun a a' ha ha' => by rw [add_mul]; exact add_mem ha ha')
        (fun k a ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ k ha)
        (fun X Y t ht htL => ?_) hx
      obtain rfl : Y = b := (end_eq_of_pathObjs t htL _).trans hb
      exact hom_induction (Q := Φ.intervalQuiver)
        (P := fun e => pathWord t * letter Φ.intervalQuiver Y c e ∈
          Φ.sequenceWords (L ++ ([c] : List Λ)))
        (by simp) (fun f g hf hg => by rw [map_add, mul_add]; exact add_mem hf hg)
        (fun n f => pathWord_mem_sequenceWords (t.cons ⟨n, f⟩) (length_cons_ne_zero _ _)
          (congrArg (fun M : List Λ => M ++ ([c] : List Λ)) htL)) e
  · refine sequenceWords_induction (P := fun w => w ∈ LinearMap.range (mulLetter L b c))
      (zero_mem _) (fun a a' ha ha' => add_mem ha ha')
      (fun k a ha => Submodule.smul_mem _ k ha) (fun X Z t ht htL => ?_) hw
    rcases t with _ | ⟨p, e⟩
    · exact absurd rfl ht
    · rename_i Y
      obtain ⟨hp, hZ⟩ := List.append_inj' htL rfl
      obtain rfl : Z = c := (List.cons.inj hZ).1
      have hp₀ : p.length ≠ 0 := by
        have := length_pathObjs p
        rw [hp] at this
        omega
      obtain rfl : Y = b := (end_eq_of_pathObjs p hp _).trans hb
      exact ⟨⟨_, pathWord_mem_sequenceWords p hp₀ hp⟩ ⊗ₜ e.2.1, mulLetter_tmul _ _ _ _ _⟩

/-- The differential of one interval, on the morphisms between its ends. -/
def homD (b c : Φ.intervalQuiver.Obj) :
    Φ.intervalQuiver.Hom b c →ₗ[K] Φ.intervalQuiver.Hom b c :=
  Φ.toComplexFamily.d ([(b, c)] : List (Λ × Λ))

/-- Splitting off the last arrow of a product gives back the factors. -/
theorem splitLast_mulLetter {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj) :
    ofPaths (fun _ _ t => splitLast t) (fun _ _ => isArrowLinear_splitLast) ∘ₗ mulLetter L b c =
      TensorProduct.map (Φ.sequenceWords L).subtype (arrowsIncl Φ.intervalQuiver b c) := by
  refine TensorProduct.ext' fun x e => ?_
  obtain ⟨x, hx⟩ := x
  rw [LinearMap.comp_apply, mulLetter_tmul, TensorProduct.map_tmul, Submodule.subtype_apply]
  refine sequenceWords_induction (P := fun x => ofPaths (fun _ _ t => splitLast t)
    (fun _ _ => isArrowLinear_splitLast) (x * letter Φ.intervalQuiver b c e) =
      x ⊗ₜ arrowsIncl Φ.intervalQuiver b c e) (by simp)
    (fun a a' ha ha' => by rw [add_mul, map_add, ha, ha', TensorProduct.add_tmul])
    (fun k a ha => by rw [smul_mul_assoc, map_smul, ha, TensorProduct.smul_tmul'])
    (fun X Y t _ htL => ?_) hx
  obtain rfl : Y = b := (end_eq_of_pathObjs t htL _).trans hb
  exact hom_induction (Q := Φ.intervalQuiver)
    (P := fun e => ofPaths (fun _ _ t => splitLast t) (fun _ _ => isArrowLinear_splitLast)
      (pathWord t * letter Φ.intervalQuiver Y c e) =
        pathWord t ⊗ₜ arrowsIncl Φ.intervalQuiver Y c e)
    (by simp) (fun f g hf hg => by
      rw [map_add, mul_add, map_add, hf, hg, map_add, TensorProduct.tmul_add])
    (fun n f => ofPaths_pathWord _ _ (t.cons ⟨n, f⟩) (length_cons_ne_zero _ _)) e

/-- Adding one arrow, on the differentials. -/
theorem mulLetter_singleD {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj)
    (z : Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c) :
    singleD Φ.toAInfinityCategory (mulLetter L b c z) =
      mulLetter L b c ((TensorProduct.map (Φ.sequenceD L) LinearMap.id +
        TensorProduct.map (Φ.sequenceSign L) (homD b c) :
          Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c →ₗ[K] _) z) := by
  refine LinearMap.congr_fun (f := singleD Φ.toAInfinityCategory ∘ₗ mulLetter L b c)
    (g := mulLetter L b c ∘ₗ (TensorProduct.map (Φ.sequenceD L) LinearMap.id +
      TensorProduct.map (Φ.sequenceSign L) (homD b c))) (TensorProduct.ext' fun x e => ?_) z
  obtain ⟨x, hx⟩ := x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    mulLetter_tmul, LinearMap.id_apply, sequenceD, sequenceSign, LinearMap.coe_restrict_apply]
  refine sequenceWords_induction (P := fun x =>
    singleD Φ.toAInfinityCategory (x * letter Φ.intervalQuiver b c e) =
      singleD Φ.toAInfinityCategory x * letter Φ.intervalQuiver b c e +
        tensorSign Φ.intervalQuiver x * letter Φ.intervalQuiver b c (homD b c e)) (by simp)
    (fun a a' ha ha' => by simp only [add_mul, map_add, ha, ha']; abel)
    (fun k a ha => by simp only [smul_mul_assoc, map_smul, ha, smul_add])
    (fun X Y t ht htL => ?_) hx
  obtain rfl : Y = b := (end_eq_of_pathObjs t htL _).trans hb
  refine hom_induction (Q := Φ.intervalQuiver)
    (P := fun e => singleD Φ.toAInfinityCategory (pathWord t * letter Φ.intervalQuiver Y c e) =
      singleD Φ.toAInfinityCategory (pathWord t) * letter Φ.intervalQuiver Y c e +
        tensorSign Φ.intervalQuiver (pathWord t) * letter Φ.intervalQuiver Y c (homD Y c e))
    (by simp) (fun f g hf hg => by simp only [map_add, mul_add, hf, hg]; abel) (fun n f => ?_) e
  show singleD Φ.toAInfinityCategory (pathWord (t.cons ⟨n, f⟩)) = _
  rw [singleD_pathWord _ _ (length_cons_ne_zero _ _), singleBlocks_cons, singleD_pathWord _ t ht,
    tensorSign_pathWord t ht, smul_mul_assoc]
  rfl

/-- Adding one arrow, on the values. -/
theorem signedValue_mulLetter {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj)
    (x : Φ.sequenceWords L) (e : Φ.intervalQuiver.Hom b c) :
    Φ.signedValue (mulLetter L b c (x ⊗ₜ e)) =
      Φ.valueIncl (arcs L ++ ([(b, c)] : List (Λ × Λ))) (Φ.comparison _ _
        (degreeSign Φ.toComplexFamily (arcs L) (Φ.sequenceValue L x) ⊗ₜ e)) := by
  obtain ⟨x, hx⟩ := x
  rw [mulLetter_tmul]
  let F : TensorAlgebra K (Arrows Φ.intervalQuiver) →ₗ[K] Φ.Values :=
    Φ.signedValue ∘ₗ LinearMap.mulRight K (letter Φ.intervalQuiver b c e)
  let G : TensorAlgebra K (Arrows Φ.intervalQuiver) →ₗ[K] Φ.Values :=
    Φ.valueIncl (arcs L ++ ([(b, c)] : List (Λ × Λ))) ∘ₗ Φ.comparison _ _ ∘ₗ
      (TensorProduct.mk K (Φ.obj (arcs L)) (Φ.obj ([(b, c)] : List (Λ × Λ)))).flip e ∘ₗ
        degreeSign Φ.toComplexFamily (arcs L) ∘ₗ Φ.valueProj (arcs L) ∘ₗ Φ.signedValue
  show F x = G x
  refine sequenceWords_induction (P := fun x => F x = G x) (by rw [map_zero, map_zero])
    (fun a a' ha ha' => by rw [map_add, map_add, ha, ha'])
    (fun k a ha => by rw [map_smul, map_smul, ha]) (fun X Y t ht htL => ?_) hx
  obtain rfl : Y = b := (end_eq_of_pathObjs t htL _).trans hb
  obtain ⟨a, ha, hae⟩ := exists_pathValue t ht htL
  let F' : Φ.intervalQuiver.Hom Y c →ₗ[K] Φ.Values :=
    Φ.signedValue ∘ₗ LinearMap.mulLeft K (pathWord t) ∘ₗ letter Φ.intervalQuiver Y c
  let G' : Φ.intervalQuiver.Hom Y c →ₗ[K] Φ.Values :=
    Φ.valueIncl (arcs L ++ ([(Y, c)] : List (Λ × Λ))) ∘ₗ Φ.comparison _ _ ∘ₗ
      TensorProduct.mk K (Φ.obj (arcs L)) (Φ.obj ([(Y, c)] : List (Λ × Λ)))
        (degreeSign Φ.toComplexFamily (arcs L) (Φ.valueProj (arcs L)
          (Φ.signedValue (pathWord t))))
  show F' e = G' e
  refine hom_induction (Q := Φ.intervalQuiver) (P := fun e => F' e = G' e)
    (by rw [map_zero, map_zero]) (fun f g hf hg => by rw [map_add, map_add, hf, hg])
    (fun n f => ?_) e
  show Φ.signedValue (pathWord (t.cons ⟨n, f⟩)) = G' f.1
  rw [signedValue_pathWord _ (length_cons_ne_zero _ _), pathValue_cons _ _ ht, hae]
  simp only [G', LinearMap.comp_apply, signedValue_pathWord t ht, hae, map_zsmul, valueProj_incl,
    degreeSign_apply _ ha, Units.smul_def, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add]
  refine Eq.trans (congrArg₂ (fun (i : ℤˣ) z => (i : ℤ) • z) ?_ (mulValues_incl a f.1))
    (((LinearMap.map_smul_of_tower (Φ.valueIncl _ ∘ₗ Φ.comparison _ _) _ _)).symm)
  simp only [weight]
  rw [Int.negOnePow_eq_iff]
  exact ⟨pathDeg t, by ring⟩

end Ring

end UnitalExtendedCalabiYau

namespace UnitalExtendedCalabiYau

section Field

variable {K : Type w} [Field K] {Λ : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

theorem mulLetter_injective {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj) :
    Function.Injective (mulLetter (Φ := Φ) L b c) := by
  classical
  have hinj : Function.Injective (TensorProduct.map (Φ.sequenceWords L).subtype
      (arrowsIncl Φ.intervalQuiver b c)) := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _
      (DirectSum.of_injective _)).comp
        (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  refine Function.Injective.of_comp (f := ofPaths (fun _ _ t => splitLast t)
    (fun _ _ => isArrowLinear_splitLast)) ?_
  rw [← LinearMap.coe_comp, splitLast_mulLetter hL hb c]
  exact hinj

/-- The tensors of one arrow. -/
theorem sequenceValue_two (a b : Φ.intervalQuiver.Obj) :
    Φ.sequenceD ([a, b] : List Λ) ∘ₗ Φ.sequenceD ([a, b] : List Λ) = 0 ∧
      IsHomologyIso (Φ.sequenceD ([a, b] : List Λ))
        ((((2 : ℕ) : ℤ).negOnePow : ℤ) • Φ.toComplexFamily.d (arcs ([a, b] : List Λ)))
        (Φ.sequenceValue ([a, b] : List Λ)) := by
  let ι : Φ.intervalQuiver.Hom a b →ₗ[K] Φ.sequenceWords ([a, b] : List Λ) :=
    (letter Φ.intervalQuiver a b).codRestrict _ fun e => hom_induction
      (P := fun e => letter Φ.intervalQuiver a b e ∈ Φ.sequenceWords ([a, b] : List Λ))
      (by simp) (fun f g hf hg => by rw [map_add]; exact add_mem hf hg)
      (fun n f => by
        have := pathWord_mem_sequenceWords (Path.nil.cons (⟨n, f⟩ : a ⟶ b))
          (length_cons_ne_zero _ _) (L := ([a, b] : List Λ)) rfl
        rwa [pathWord, pathWord, one_mul] at this) e
  have hval : ∀ e, Φ.sequenceValue ([a, b] : List Λ) (ι e) = e := fun e => by
    refine hom_induction (P := fun e => Φ.sequenceValue ([a, b] : List Λ) (ι e) = e)
      (by simp; rfl) (fun f g hf hg => by rw [map_add, map_add, hf, hg]; rfl) (fun n f => ?_) e
    have hι : (ι f.1) = ⟨pathWord (Path.nil.cons (⟨n, f⟩ : a ⟶ b)),
        pathWord_mem_sequenceWords _ (length_cons_ne_zero _ _) rfl⟩ :=
      Subtype.ext (one_mul _).symm
    rw [hι]
    refine (sequenceValue_pathWord (Path.nil.cons (⟨n, f⟩ : a ⟶ b)) (length_cons_ne_zero _ _)
      (L := ([a, b] : List Λ)) rfl (x := f.1) rfl).trans ?_
    exact one_zsmul _
  have hι : Function.Surjective ι := fun ⟨w, hw⟩ => by
    suffices h : w ∈ LinearMap.range (letter Φ.intervalQuiver a b) from
      h.elim fun e he => ⟨e, Subtype.ext he⟩
    refine sequenceWords_induction (P := fun w => w ∈ LinearMap.range (letter Φ.intervalQuiver a b))
      (zero_mem _) (fun _ _ h h' => add_mem h h') (fun k _ h => Submodule.smul_mem _ k h)
      (fun X Y t ht htL => ?_) hw
    rcases t with _ | ⟨_ | ⟨p, f⟩, e⟩
    · exact absurd rfl ht
    · obtain ⟨hX, hY⟩ := List.cons.inj htL
      obtain rfl : X = a := hX
      obtain rfl : Y = b := (List.cons.inj hY).1
      exact ⟨e.2.1, (one_mul _).symm⟩
    · have := congrArg List.length htL
      rw [length_pathObjs, Path.length_cons, Path.length_cons] at this
      change p.length + 1 + 1 + 1 = 2 at this
      omega
  have hbij : Function.Bijective (Φ.sequenceValue ([a, b] : List Λ)) := by
    refine ⟨fun x y h => ?_, fun e => ⟨ι e, hval e⟩⟩
    obtain ⟨e, rfl⟩ := hι x
    obtain ⟨f, rfl⟩ := hι y
    rw [hval, hval] at h
    rw [h]
  have hd : ∀ e, Φ.sequenceValue ([a, b] : List Λ) (Φ.sequenceD _ (ι e)) = homD a b e :=
    fun e => by
      refine hom_induction (P := fun e =>
        Φ.sequenceValue ([a, b] : List Λ) (Φ.sequenceD _ (ι e)) = homD a b e)
        (by simp; rfl) (fun f g hf hg => by simp only [map_add, hf, hg]; rfl) (fun n f => ?_) e
      rw [← hval (homD a b f.1)]
      refine congrArg _ (Subtype.ext ?_)
      show singleD Φ.toAInfinityCategory (letter Φ.intervalQuiver a b f.1) =
        letter Φ.intervalQuiver a b (homD a b f.1)
      have := singleD_pathWord Φ.toAInfinityCategory (Path.nil.cons (⟨n, f⟩ : a ⟶ b))
        (length_cons_ne_zero _ _)
      rw [singleBlocks_cons] at this
      simp only [pathWord, one_mul] at this
      rw [this]
      simp [singleBlocks, splitSum, splits, shiftedSign, pathDeg]
      rfl
  have hcomm : Φ.sequenceValue ([a, b] : List Λ) ∘ₗ Φ.sequenceD _ =
      ((((2 : ℕ) : ℤ).negOnePow : ℤ) • Φ.toComplexFamily.d (arcs ([a, b] : List Λ))) ∘ₗ
        Φ.sequenceValue _ := LinearMap.ext fun x => by
    obtain ⟨e, rfl⟩ := hι x
    rw [LinearMap.comp_apply, hd, LinearMap.comp_apply, hval]
    simp [homD]
    rfl
  refine ⟨LinearMap.ext fun x => hbij.1 ?_, IsHomologyIso.of_bijective hcomm hbij⟩
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := Φ.sequenceValue _), hcomm,
    LinearMap.comp_apply, LinearMap.smul_apply, ← LinearMap.comp_apply (f := Φ.sequenceValue _),
    hcomm, LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, Φ.toComplexFamily.d_d]
  simp

/-- A sign on both differentials keeps a quasi-isomorphism. -/
theorem isHomologyIso_sign {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {dM : M →ₗ[K] M} {dN : N →ₗ[K] N} {f : M →ₗ[K] N} (h : IsHomologyIso dM dN f)
    (σ : ℤˣ) : IsHomologyIso ((σ : ℤ) • dM) ((σ : ℤ) • dN) f := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h
  · convert h.twist (LinearEquiv.neg K) (LinearEquiv.neg K) (fun x => by simp) (fun x => by simp)
      (fun x => by simp) using 1 <;> exact LinearMap.ext fun x => by simp

/-- The sign of the degree is an involution. -/
theorem degreeSign_degreeSign (α : List (Λ × Λ)) :
    degreeSign Φ.toComplexFamily α ∘ₗ degreeSign Φ.toComplexFamily α = LinearMap.id := by
  let := Φ.toComplexFamily.decomposition α
  refine LinearMap.ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn (Φ.deg α) with
  | zero => simp
  | homogeneous x =>
    rw [LinearMap.comp_apply, degreeSign_apply _ x.2, Units.smul_def, map_zsmul,
      degreeSign_apply _ x.2, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self]
    simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The sign of the degree anticommutes with the differential. -/
theorem d_degreeSign (α : List (Λ × Λ)) :
    Φ.toComplexFamily.d α ∘ₗ degreeSign Φ.toComplexFamily α +
      degreeSign Φ.toComplexFamily α ∘ₗ Φ.toComplexFamily.d α = 0 := by
  let := Φ.toComplexFamily.decomposition α
  refine LinearMap.ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn (Φ.deg α) with
  | zero => simp
  | @homogeneous i x =>
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, degreeSign_apply _ x.2,
      Units.smul_def, map_zsmul, degreeSign_apply _ (Φ.toComplexFamily.d_mem x.2), Units.smul_def,
      ← add_smul, show i.negOnePow = -(i - 1).negOnePow by
        rw [← Int.negOnePow_succ, sub_add_cancel], Units.val_neg, neg_add_cancel, zero_smul]
    rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- An involution of the first factor that anticommutes with its differential carries a twisted
differential of a tensor product to the signed one. -/
theorem isHomologyIso_involution {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] {d S : A →ₗ[K] A} (dB : B →ₗ[K] B) (σ : ℤˣ) (hS : S ∘ₗ S = LinearMap.id)
    (hd : d ∘ₗ S + S ∘ₗ d = 0) :
    IsHomologyIso (TensorProduct.map (((-σ : ℤˣ) : ℤ) • d) LinearMap.id +
        TensorProduct.map ((σ : ℤ) • S) dB)
      ((σ : ℤ) • (TensorProduct.map d LinearMap.id + TensorProduct.map S dB))
      (TensorProduct.map S LinearMap.id) := by
  have hi : ∀ x, S (S x) = x := fun x => LinearMap.congr_fun hS x
  have ha : ∀ x, d (S x) = -S (d x) := fun x =>
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun hd x)
  refine IsHomologyIso.of_bijective (TensorProduct.ext' fun x y => ?_)
    (Function.Involutive.bijective fun z => ?_)
  · simp [ha, hi, TensorProduct.neg_tmul, TensorProduct.smul_tmul', smul_add]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hi]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- One more arrow. -/
theorem sequenceValue_append {L : List Λ} (hL : 2 ≤ L.length) {b : Φ.intervalQuiver.Obj}
    (hb : L.getLast (List.ne_nil_of_length_pos (by omega)) = b) (c : Φ.intervalQuiver.Obj)
    (hsq : Φ.sequenceD L ∘ₗ Φ.sequenceD L = 0)
    (h : IsHomologyIso (Φ.sequenceD L) (((L.length : ℤ).negOnePow : ℤ) •
      Φ.toComplexFamily.d (arcs L)) (Φ.sequenceValue L)) :
    Φ.sequenceD (L ++ ([c] : List Λ)) ∘ₗ Φ.sequenceD (L ++ ([c] : List Λ)) = 0 ∧
      IsHomologyIso (Φ.sequenceD (L ++ ([c] : List Λ)))
        ((((L ++ ([c] : List Λ)).length : ℤ).negOnePow : ℤ) •
          Φ.toComplexFamily.d (arcs (L ++ ([c] : List Λ))))
        (Φ.sequenceValue (L ++ ([c] : List Λ))) := by
  have harcs : arcs L ++ ([(b, c)] : List (Λ × Λ)) = arcs (L ++ ([c] : List Λ)) := by
    erw [arcs_append L ([c] : List Λ) (List.ne_nil_of_length_pos (by omega))
      (List.cons_ne_nil _ _), hb]
    rfl
  let e : Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c ≃ₗ[K]
      Φ.sequenceWords (L ++ ([c] : List Λ)) :=
    (LinearEquiv.ofInjective (mulLetter L b c) (mulLetter_injective hL hb c)).trans
      (LinearEquiv.ofEq _ _ (range_mulLetter hL hb c))
  let D : Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c →ₗ[K]
      Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c :=
    TensorProduct.map (Φ.sequenceD L) LinearMap.id +
      TensorProduct.map (Φ.sequenceSign L) (homD b c)
  have he : ∀ z, e (D z) = Φ.sequenceD _ (e z) := fun z =>
    Subtype.ext (mulLetter_singleD hL hb c z).symm
  have hdd : homD (Φ := Φ) b c ∘ₗ homD b c = 0 :=
    LinearMap.ext fun x => Φ.toComplexFamily.d_d x
  refine ⟨LinearMap.ext fun x => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective x
    rw [LinearMap.comp_apply, ← he, ← he,
      show D (D z) = 0 from LinearMap.congr_fun
        (twistedTensorD_sq hsq hdd (Φ.sequenceD_sequenceSign L)) z, map_zero]
    rfl
  obtain ⟨σ, hσe⟩ : ∃ σ : ℤˣ, ((L ++ ([c] : List Λ)).length : ℤ).negOnePow = σ := ⟨_, rfl⟩
  rw [hσe]
  have hlen : (L ++ ([c] : List Λ)).length = L.length + 1 := List.length_append.trans rfl
  have hσ : (L.length : ℤ).negOnePow = -σ := by
    simp only [← hσe, hlen, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, neg_neg]
  have h' : IsHomologyIso (Φ.sequenceD L) (((L.length : ℤ).negOnePow : ℤ) •
      Φ.toComplexFamily.d (arcs L)) (Φ.sequenceValue L) := h
  let dA' := ((L.length : ℤ).negOnePow : ℤ) • Φ.toComplexFamily.d (arcs L)
  let εA' := (σ : ℤ) • degreeSign Φ.toComplexFamily (arcs L)
  have hA' : dA' ∘ₗ dA' = 0 := LinearMap.ext fun x => by
    simp only [dA', LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, LinearMap.zero_apply,
      Φ.toComplexFamily.d_d, smul_zero]
  have hanti' : dA' ∘ₗ εA' + εA' ∘ₗ dA' = 0 := by
    simp only [dA', εA', LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, mul_comm (σ : ℤ),
      ← smul_add, d_degreeSign, smul_zero]
  have hinv : εA' ∘ₗ εA' = LinearMap.id := by
    simp only [εA', LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, degreeSign_degreeSign,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hfε : Φ.sequenceValue L ∘ₗ Φ.sequenceSign L = εA' ∘ₗ Φ.sequenceValue L := by
    refine sequenceWords_ext fun X Y t ht htL => ?_
    obtain ⟨a, ha, hae⟩ := exists_pathValue t ht htL
    have hsign : Φ.sequenceSign L ⟨_, pathWord_mem_sequenceWords t ht htL⟩ =
        ((shiftedSign t).negOnePow : ℤ) • ⟨_, pathWord_mem_sequenceWords t ht htL⟩ :=
      Subtype.ext (tensorSign_pathWord t ht)
    rw [LinearMap.comp_apply, hsign, map_zsmul, LinearMap.comp_apply,
      sequenceValue_pathWord t ht htL hae, map_zsmul, LinearMap.smul_apply,
      degreeSign_apply _ ha, Units.smul_def, smul_smul, smul_smul, smul_smul, ← hσe,
      ← Units.val_mul,
      ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    refine congrArg (fun i : ℤˣ => (i : ℤ) • a) ((Int.negOnePow_eq_iff _ _).2 ?_)
    rw [hlen, ← htL, length_pathObjs]
    exact ⟨pathDeg t - t.length - 1, by
      simp only [shiftedSign, Nat.cast_add, Nat.cast_one]
      ring⟩
  have k₁ := IsHomologyIso.tensorMap (dB := homD b c) (dB' := homD b c) (g := LinearMap.id)
    hsq hA' hdd hdd (Φ.sequenceD_sequenceSign L) hanti' hinv hfε h'
    (IsHomologyIso.of_bijective (by rw [LinearMap.id_comp, LinearMap.comp_id])
      Function.bijective_id)
  have k₂ := isHomologyIso_involution (homD (Φ := Φ) b c) σ
    (degreeSign_degreeSign (Φ := Φ) (arcs L))
    (d_degreeSign (Φ := Φ) (arcs L))
  rw [show (-σ : ℤˣ) = (L.length : ℤ).negOnePow from hσ.symm] at k₂
  have k₃ := isHomologyIso_sign
    (Φ.isHomologyIso_comparison (arcs L) ([(b, c)] : List (Λ × Λ))) σ
  let P := Φ.perm (IntervalPerm.ofEq harcs)
  have k₄ : IsHomologyIso ((σ : ℤ) • Φ.toComplexFamily.d (arcs L ++ ([(b, c)] : List (Λ × Λ))))
      ((σ : ℤ) • Φ.toComplexFamily.d (arcs (L ++ ([c] : List Λ)))) P :=
    isHomologyIso_sign (IsHomologyIso.of_bijective
      (LinearMap.ext fun x => (Φ.d_perm _ x).symm)
      ⟨Function.LeftInverse.injective (perm_ofEq_ofEq harcs harcs.symm),
        Function.LeftInverse.surjective
          (g := Φ.perm (IntervalPerm.ofEq harcs.symm)) (perm_ofEq_ofEq harcs.symm harcs)⟩) σ
  have k₁₂ := k₁.comp k₂
  have k₃₄ := k₃.comp k₄
  have key : ∀ x y, Φ.sequenceValue (L ++ ([c] : List Λ)) (e (x ⊗ₜ y)) =
      P (Φ.comparison _ _
        (degreeSign Φ.toComplexFamily (arcs L) (Φ.sequenceValue L x) ⊗ₜ y)) := fun x y => by
    show Φ.valueProj _ (Φ.signedValue (mulLetter L b c (x ⊗ₜ y))) = _
    rw [signedValue_mulLetter hL hb, ← valueIncl_ofEq harcs, valueProj_incl]
  have hc : e.symm.toLinearMap ∘ₗ Φ.sequenceD (L ++ ([c] : List Λ)) =
      D ∘ₗ e.symm.toLinearMap := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    show e.symm (Φ.sequenceD _ (e z)) = D (e.symm (e z))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]
  have k₀ : IsHomologyIso (N := Φ.sequenceWords L ⊗[K] Φ.intervalQuiver.Hom b c)
      (Φ.sequenceD (L ++ ([c] : List Λ))) D e.symm.toLinearMap := by
    apply IsHomologyIso.of_bijective
    · exact hc
    · exact e.symm.bijective
  have k := (k₀.comp k₁₂).comp k₃₄
  have hmap : Φ.sequenceValue (L ++ ([c] : List Λ)) ∘ₗ e.toLinearMap =
      ((P ∘ₗ Φ.comparison (arcs L) ([(b, c)] : List (Λ × Λ))) ∘ₗ
        TensorProduct.map (degreeSign Φ.toComplexFamily (arcs L)) LinearMap.id) ∘ₗ
          TensorProduct.map (Φ.sequenceValue L) LinearMap.id :=
    TensorProduct.ext' key
  have hfun : Φ.sequenceValue (L ++ ([c] : List Λ)) =
      (Φ.sequenceValue (L ++ ([c] : List Λ)) ∘ₗ e.toLinearMap) ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun x => congrArg _ (e.apply_symm_apply x).symm
  rw [hfun, hmap]
  exact k

variable (Φ) in
/-- **The product of the arrows is a quasi-isomorphism from the tensors along a sequence of
objects to the value at its intervals.** -/
theorem isHomologyIso_sequenceValue :
    ∀ L : List Λ, 2 ≤ L.length →
      Φ.sequenceD L ∘ₗ Φ.sequenceD L = 0 ∧
        IsHomologyIso (Φ.sequenceD L) (((L.length : ℤ).negOnePow : ℤ) •
          Φ.toComplexFamily.d (arcs L)) (Φ.sequenceValue L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton L c ih =>
    intro h
    rw [List.length_append, List.length_singleton] at h
    by_cases hL : 2 ≤ L.length
    · exact sequenceValue_append hL rfl c (ih hL).1 (ih hL).2
    · obtain ⟨a, rfl⟩ : ∃ a, L = [a] := List.length_eq_one_iff.1 (by omega)
      exact sequenceValue_two a c

end Field

end UnitalExtendedCalabiYau

end

end ChainFactorization
