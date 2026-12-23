/-
The Hochschild chains of the associated category and the values at cyclic words.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.Lemmas.ChainFactorization.ClosedSector.CyclicBar
import Canon.Lemmas.ChainFactorization.ClosedSector.WordValues
import Mathlib.Algebra.BigOperators.Intervals

/-!
# From Hochschild chains to values at cyclic words

A closed path of the category of an extended Calabi–Yau category goes to the product of its
arrows, placed at its word of objects and with the sign of its weight.  This turns the operations
of the category on blocks of the path, also on those past the end, into the operations on words.

* `UnitalExtendedCalabiYau.toWords`: the part of all values that lies at cyclic words.
* `UnitalExtendedCalabiYau.wordsMap`: the comparison on tensors of arrows.
* `UnitalExtendedCalabiYau.wordsMap_boundary`: it carries the Hochschild boundary to the cyclic
  bar differential.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver
open scoped TensorProduct

namespace ChainFactorization

noncomputable section

variable {Λ : Type u}

theorem ClosedWord.eq_of_arcs {W W' : ClosedWord Λ} (h : arcs W.1 = arcs W'.1) : W = W' := by
  have hl : W.1.length = W'.1.length := by
    rw [W.length_eq, W'.length_eq, ← W.length_arcs_val, ← W'.length_arcs_val, h]
  have hlast : ∀ (i : ℕ), i < W.1.length - 1 → W.1[i]? = W'.1[i]? := fun i hi => by
    have h₁ := congrArg (fun L : List (Λ × Λ) => L[i]?) h
    have e : ∀ (L : List Λ), i < L.length - 1 → (arcs L)[i]?.map Prod.fst = L[i]? := fun L hL => by
      rw [arcs, List.getElem?_eq_getElem (by rw [List.length_zip, List.length_tail]; omega),
        List.getElem?_eq_getElem (by omega), Option.map_some, List.getElem_zip]
    rw [← e _ hi, ← e _ (hl ▸ hi)]
    exact congrArg (Option.map Prod.fst) h₁
  refine Subtype.ext (List.ext_getElem? fun i => ?_)
  by_cases hi : i < W.1.length - 1
  · exact hlast i hi
  · by_cases hi' : i = W.1.length - 1
    · subst hi'
      have h₁ := W.getElem?_size
      have h₂ := W'.getElem?_size
      simp only [ClosedWord.size] at h₁ h₂
      rw [h₁, hl, h₂]
      exact hlast 0 (by have := W.2.1; omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} {Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

variable (Φ) in
open Classical in
/-- The part of all values that lies at cyclic words. -/
def toWords : Φ.Values →ₗ[K] Φ.WordValues :=
  DirectSum.toModule K _ _ fun γ =>
    if h : ∃ W : ClosedWord Λ, arcs W.1 = γ then
      Φ.wordIncl h.choose ∘ₗ Φ.perm (IntervalPerm.ofEq h.choose_spec.symm)
    else 0

theorem toWords_incl (W : ClosedWord Λ) {γ : List (Λ × Λ)} (h : arcs W.1 = γ) (x : Φ.obj γ) :
    Φ.toWords (Φ.valueIncl γ x) = Φ.wordIncl W (Φ.perm (IntervalPerm.ofEq h.symm) x) := by
  classical
  have key : ∀ (V : ClosedWord Λ) (e : arcs V.1 = γ), V = W →
      Φ.wordIncl V (Φ.perm (IntervalPerm.ofEq e.symm) x) =
        Φ.wordIncl W (Φ.perm (IntervalPerm.ofEq h.symm) x) := by
    rintro V e rfl
    rfl
  have hW : ∃ V : ClosedWord Λ, arcs V.1 = γ := ⟨W, h⟩
  rw [toWords, valueIncl, DirectSum.toModule_lof, dif_pos hW]
  exact key _ hW.choose_spec (ClosedWord.eq_of_arcs (hW.choose_spec.trans h.symm))

/-- The word of a closed path. -/
def loopWord {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) : ClosedWord Λ :=
  ⟨pathObjs t, by rw [length_pathObjs]; omega, by
    have h := span_pathObjs t (pathObjs_ne_nil t)
    rw [List.head?_eq_some_head (pathObjs_ne_nil t),
      List.getLast?_eq_some_getLast (pathObjs_ne_nil t)]
    exact congrArg some ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)⟩

theorem size_loopWord {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    (loopWord t ht).size = t.length := by
  simp only [ClosedWord.size, loopWord, length_pathObjs, Nat.add_sub_cancel]

/-- The product of a path at its word, with the sign of the weight. -/
def wordValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) : Φ.WordValues :=
  ((weight t).negOnePow : ℤ) • Φ.toWords (pathValue t)

theorem isArrowLinear_wordValue {X Y : Φ.intervalQuiver.Obj} :
    IsArrowLinear (wordValue : Path X Y → Φ.WordValues) := fun Z W n p c f g s => by
  have hw : ∀ f g : Φ.intervalQuiver.homDeg Z W n,
      weight ((p.cons ⟨n, f⟩).comp s) = weight ((p.cons ⟨n, g⟩).comp s) := fun f g => by
    simp only [weight_comp, weight, pathDeg]
  rw [wordValue, wordValue, wordValue, hw (c • f + g) f, hw g f, pathValue_update, map_add,
    map_smul, smul_add, smul_comm]

variable (Φ) in
/-- The comparison, as a function of paths. -/
def wordsState : states Φ.intervalQuiver Φ.WordValues :=
  ⟨fun q => q.elim 0 fun p => wordValue p.2.2, fun _ _ => isArrowLinear_wordValue⟩

variable (Φ) in
/-- The comparison on tensors of arrows. -/
def wordsMap : TensorAlgebra K (Arrows Φ.intervalQuiver) →ₗ[K] Φ.WordValues :=
  extend Φ.wordsState

theorem wordsMap_pathWord {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    Φ.wordsMap (pathWord t) = wordValue t := by
  rcases t with _ | ⟨p, e⟩
  · exact absurd rfl ht
  · exact extend_pathWord p e _

/-- The internal differential on the product of a closed path. -/
theorem wordD_wordValue {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    Φ.wordD (wordValue t) =
      ((t.length - 1 + weight t : ℤ).negOnePow : ℤ) • Φ.toWords (Φ.dValues (pathValue t)) := by
  obtain ⟨x, -, hx⟩ := isValue_pathValue t ht
  rw [wordValue, map_zsmul, hx, dValues_incl,
    toWords_incl (loopWord t ht) (arcs_pathObjs t), toWords_incl (loopWord t ht) (arcs_pathObjs t),
    wordD_incl, size_loopWord, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg₂ (fun (i : ℤˣ) z => (i : ℤ) • Φ.wordIncl _ z)
    (by rw [add_comm]) (Φ.d_perm _ x)

/-- An operation on a block of the product of a closed path. -/
theorem wordOp_toWords {X U V : Φ.intervalQuiver.Obj} (u : Path X U) (v : Path U V) (x : Path V X)
    (hv : 2 ≤ v.length) :
    Φ.wordOp u.length v.length (Φ.toWords (pathValue (u.comp (v.comp x)))) =
      ((u.length + v.length * x.length + pathDeg u * v.length : ℤ).negOnePow : ℤ) •
        Φ.toWords (leftMul u (rightMul x (opValue v (pathValue v)))) := by
  have hlen : (u.comp (v.comp x)).length = u.length + v.length + x.length := by
    rw [Path.length_comp, Path.length_comp]
    omega
  obtain ⟨y, -, hy⟩ := isValue_pathValue (u.comp (v.comp x)) (by omega)
  have hB : 3 ≤ (pathObjs v).length := by rw [length_pathObjs]; omega
  have e : pathArcs (u.comp (v.comp x)) = (pathArcs u ++ arcs (pathObjs v)) ++ pathArcs x := by
    rw [arcs_pathObjs, pathArcs_comp, pathArcs_comp, List.append_assoc]
  have hblock : block (pathObjs (u.comp (v.comp x))) u.length v.length = pathObjs v := by
    rw [block, drop_pathObjs, take_pathObjs]
  have hout : outer (pathObjs (u.comp (v.comp x))) u.length v.length =
      pathObjs ((u.cons (⟨0, 0⟩ : U ⟶ V)).comp x) := by
    rw [outer, take_pathObjs, ← List.drop_drop, drop_pathObjs, drop_pathObjs, pathObjs_cons_comp]
  have hl : ((u.cons (⟨0, 0⟩ : U ⟶ V)).comp x).length ≠ 0 := by
    rw [Path.length_comp, Path.length_cons]; omega
  have e' : (pathArcs u ++ [span (pathObjs v) (pathObjs_ne_nil v)]) ++ pathArcs x =
      arcs (loopWord _ hl).1 := by
    show _ = arcs (pathObjs _)
    rw [arcs_pathObjs, pathArcs_comp, pathArcs, span_pathObjs]
  have hW := arcs_pathObjs (u.comp (v.comp x))
  have hA : (pathArcs u).length = u.length := by
    rw [← arcs_pathObjs, length_arcs, length_pathObjs, Nat.add_sub_cancel]
  rw [hy, toWords_incl (loopWord (u.comp (v.comp x)) (by omega)) hW,
    Φ.wordOp_incl hv (by rw [size_loopWord]; omega) hB hblock (W' := loopWord _ hl) hout
      (A := pathArcs u) (C := pathArcs x) hA (hW.trans e) e', size_loopWord]
  rw [opValue_of_two_le v hv hB rfl]
  have key := valueIncl_actBetween (.mult (pathObjs v) hB) u v x (by omega) rfl rfl
    (arcs_pathObjs v) (Φ.perm (IntervalPerm.ofEq e) y) ((valueIncl_ofEq e y).trans hy.symm)
  have hsq := congrArg (fun z => (((pathDeg u * (Disc.mult (pathObjs v) hB).deg dim).negOnePow
    : ℤˣ) : ℤ) • Φ.toWords z) key
  simp only [map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul] at hsq
  have hyy : Φ.perm (IntervalPerm.ofEq (hW.trans e)) (Φ.perm (IntervalPerm.ofEq hW.symm) y) =
      Φ.perm (IntervalPerm.ofEq e) y :=
    (Φ.perm_trans _ _ y).symm.trans (Φ.perm_eq_perm (fun i _ => by simp) y)
  rw [← hsq, toWords_incl (loopWord _ hl)
    (γ := (pathArcs u ++ (Disc.mult (pathObjs v) hB).target) ++
    pathArcs x) e'.symm, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  erw [hyy]
  refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
  simp only [Disc.deg, length_pathObjs]
  rw [hlen]
  exact ⟨pathDeg u - pathDeg u * v.length, by push_cast; ring⟩

/-- The comparison of the summand of a block. -/
theorem wordsMap_blockTerm {X Y U V : Φ.intervalQuiver.Obj} (u : Path X U) (v : Path U V)
    (x : Path V Y) :
    Φ.wordsMap (blockTerm Φ.toAInfinityCategory u v x) =
      ((u.length + v.length * x.length + pathDeg u * v.length +
          weight (u.comp (v.comp x)) : ℤ).negOnePow : ℤ) •
        Φ.toWords (leftMul u (rightMul x (opValue v (pathValue v)))) := by
  have hval : arrowValue (muArrow Φ.toAInfinityCategory v) =
      ((weight v).negOnePow : ℤ) • opValue v (pathValue v) :=
    (map_zsmul (Φ.valueIncl _) _ (keller v)).trans (by rw [valueIncl_keller])
  rw [blockTerm_eq, map_zsmul,
    wordsMap_pathWord _ (by rw [Path.length_comp, Path.length_cons]; omega), wordValue,
    pathValue_comp_right _ x (by simp), pathValue, ← leftMul_rightMul, hval]
  simp only [map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
  simp only [weight_comp, weight, pathDeg, Path.length_comp, shiftedSign]
  push_cast
  exact ⟨pathDeg u - u.length + x.length - v.length * x.length - pathDeg u * v.length, by ring⟩

/-- Moving the last arrow to the front. -/
theorem wordRot_wordValue {X Z : Φ.intervalQuiver.Obj} (p : Path X Z) (e : Z ⟶ X) :
    Φ.wordRot (wordValue (p.cons e)) =
      (((e.1 - 1) * shiftedSign p : ℤ).negOnePow : ℤ) •
        wordValue ((Path.nil.cons e).comp p) := by
  have h₁ : (p.cons e).length ≠ 0 := by simp
  have h₂ : ((Path.nil.cons e).comp p).length ≠ 0 := by
    rw [Path.length_comp, Path.length_cons]; omega
  have hrot : (loopWord _ h₂).1 = (loopWord _ h₁).rot.1 := by
    have key : ∀ (L : List Λ) (hL : L ≠ []) (a z : Λ) (_ : L.getLast hL = z)
        (h' : (L ++ [a]).dropLast ≠ []),
        z :: L = (L ++ [a]).dropLast.getLast h' :: (L ++ [a]).dropLast := by
      intro L hL a z hz h'
      simp [hz]
    show pathObjs _ = _ :: _
    rw [pathObjs_cons_comp]
    exact key (pathObjs p) (pathObjs_ne_nil p) X Z
      (congrArg Prod.snd (span_pathObjs p (pathObjs_ne_nil p))) _
  by_cases hp : p.length = 0
  · rcases p with _ | ⟨p, f⟩
    · obtain ⟨y, -, hy⟩ := isValue_pathValue (Path.nil.cons e) h₁
      rw [Path.comp_nil, wordValue, map_zsmul, hy,
        toWords_incl (loopWord _ h₁) (arcs_pathObjs _),
        Φ.wordRot_incl hrot (σ := IntervalPerm.ofEq rfl) (fun i hi => by
          rw [size_loopWord] at hi ⊢
          simp only [Path.length_cons, Path.length_nil] at hi ⊢
          simp [show i = 0 by omega]), size_loopWord]
      erw [Φ.perm_refl]
      simp [shiftedSign, pathDeg]
      rfl
    · simp at hp
  obtain ⟨a, ha, hae⟩ := isValue_pathValue p hp
  have hv₁ : pathValue (p.cons e) =
      Φ.valueIncl (pathArcs p ++ ([(Z, X)] : List (Λ × Λ))) (Φ.comparison _ _ (a ⊗ₜ e.2.1)) := by
    rw [pathValue_cons p e hp, hae]
    exact mulValues_incl a e.2.1
  have hv₂ : pathValue ((Path.nil.cons e).comp p) =
      Φ.valueIncl (([(Z, X)] : List (Λ × Λ)) ++ pathArcs p) (Φ.comparison _ _ (e.2.1 ⊗ₜ a)) := by
    rw [pathValue_comp _ p hp, hae]
    exact mulValues_incl e.2.1 a
  have a₁ : arcs (loopWord _ h₁).1 = pathArcs p ++ ([(Z, X)] : List (Λ × Λ)) :=
    arcs_pathObjs (p.cons e)
  have a₂ : arcs (loopWord _ h₂).1 = ([(Z, X)] : List (Λ × Λ)) ++ pathArcs p :=
    (arcs_pathObjs _).trans (by rw [pathArcs_comp]; rfl)
  have hl : (pathArcs p).length = p.length := by
    rw [← arcs_pathObjs, length_arcs, length_pathObjs]; omega
  rw [wordValue, map_zsmul, hv₁, toWords_incl (loopWord _ h₁) a₁,
    Φ.wordRot_incl hrot (σ := ((IntervalPerm.ofEq a₁).trans
      (IntervalPerm.swap _ _)).trans (IntervalPerm.ofEq a₂.symm)) (fun i hi => by
        rw [size_loopWord, Path.length_cons] at hi ⊢
        simp only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap, hl,
          List.length_singleton]
        split_ifs <;> omega),
    wordValue, hv₂, toWords_incl (loopWord _ h₂) a₂, size_loopWord,
    ← Φ.perm_trans, Φ.perm_eq_perm (τ := (IntervalPerm.swap _ _).trans
      (IntervalPerm.ofEq a₂.symm)) (fun i _ => by simp), Φ.perm_trans,
    Φ.comparison_symm ha e.2.2]
  simp only [Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
  simp only [weight_comp, weight, pathDeg, shiftedSign, Path.length_cons]
  push_cast
  exact ⟨pathDeg p, by ring⟩

/-- Moving the end `x` of a closed path to the front. -/
theorem wordRot_pow_wordValue {X Z : Φ.intervalQuiver.Obj} (p : Path X Z) (x : Path Z X) :
    (Φ.wordRot ^ x.length) (wordValue (p.comp x)) =
      ((shiftedSign x * shiftedSign p).negOnePow : ℤ) • wordValue (x.comp p) := by
  induction x with
  | nil => simp [shiftedSign, pathDeg]
  | cons x e ih =>
    rw [Path.comp_cons, Path.length_cons, pow_succ, Module.End.mul_apply, wordRot_wordValue,
      map_zsmul, ← Path.comp_assoc, ih ((Path.nil.cons e).comp p), smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Path.comp_assoc, Path.comp_cons, Path.comp_nil]
    refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
    rw [shiftedSign_comp, shiftedSign_comp]
    simp only [shiftedSign, pathDeg, Path.length_cons, Path.length_nil]
    push_cast
    exact ⟨(e.1 - 1) * (pathDeg x - x.length), by ring⟩

/-- An operation on the value of a closed path is the value of the summand of that block. -/
theorem wordOp_wordValue {X U V : Φ.intervalQuiver.Obj} (u : Path X U) (v : Path U V)
    (x : Path V X) (hv : 2 ≤ v.length) :
    Φ.wordOp u.length v.length (wordValue (u.comp (v.comp x))) =
      Φ.wordsMap (blockTerm Φ.toAInfinityCategory u v x) := by
  rw [wordsMap_blockTerm, wordValue, map_zsmul, wordOp_toWords u v x hv, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (fun i : ℤ => (i.negOnePow : ℤ) • _) (by ring)

theorem wordsMap_blockTerm_nil {X Y U : Φ.intervalQuiver.Obj} (u : Path X U) (x : Path U Y) :
    Φ.wordsMap (blockTerm Φ.toAInfinityCategory u Path.nil x) = 0 := by
  rw [wordsMap_blockTerm]
  simp [pathValue]

/-- The blocks of one arrow make the internal differential. -/
theorem wordD_eq_splitSum {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    Φ.wordD (wordValue t) = splitSum t fun _ u r => splitSum r fun _ v x =>
      if v.length = 1 then Φ.wordsMap (blockTerm Φ.toAInfinityCategory u v x) else 0 := by
  rw [wordD_wordValue t ht, dValues_pathValue]
  change ((((t.length - 1 + weight t : ℤ).negOnePow : ℤ) • Φ.toWords).toAddMonoidHom) _ = _
  simp only [splitSum_map]
  refine splitSum_congr_mem t fun U u r hu => splitSum_congr_mem r fun V v x hv => ?_
  split_ifs with h
  · subst hv hu
    rw [wordsMap_blockTerm, show opValue v = Φ.dValues by
      rw [opValue, dif_neg (by omega), if_pos h], LinearMap.toAddMonoidHom_coe,
      LinearMap.smul_apply, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun i : ℤ => (i.negOnePow : ℤ) • _) ?_
    rw [Path.length_comp, Path.length_comp, h]
    push_cast
    ring
  · rw [map_zero]

/-- A block past the end is a block at the front of the rotated word. -/
theorem wordsMap_wrapTerm {X Z W : Φ.intervalQuiver.Obj} (x : Path Z X) (u : Path X W)
    (v : Path W Z) (hu : u.length ≠ 0) :
    Φ.wordsMap (wrapTerm Φ.toAInfinityCategory x u v) =
      ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
        Φ.wordsMap (blockTerm Φ.toAInfinityCategory (Path.nil : Path Z Z) (x.comp u) v) := by
  rw [wrapTerm_eq, if_neg hu, blockTerm_eq, map_zsmul, map_zsmul,
    show shiftedSign (Path.nil : Path Z Z) = 0 from rfl, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- **The comparison carries the Hochschild boundary to the cyclic bar differential.** -/
theorem wordsMap_boundary {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    Φ.wordsMap (boundary Φ.toAInfinityCategory t) =
      Φ.wordD (wordValue t) + ∑ s ∈ Finset.Icc 2 t.length,
        ∑ p ∈ (Finset.range (t.length + 1) ×ˢ Finset.range t.length).filter
          (fun p => p.1 + s ≤ t.length ∧
            CyclicBar.collapse p.1 s p.2 = 0),
          Φ.wordOp p.1 s ((Φ.wordRot ^ p.2) (wordValue t)) := by
  let A := Φ.toAInfinityCategory
  let n := t.length
  let G : ℕ → ℕ → Φ.WordValues := fun i s =>
    if 1 ≤ i ∧ 2 ≤ s ∧ i + s ≤ n then Φ.wordOp i s (wordValue t) else 0
  let H : ℕ → ℕ → Φ.WordValues := fun j s =>
    if j < s ∧ 2 ≤ s ∧ s ≤ n then Φ.wordOp 0 s ((Φ.wordRot ^ j) (wordValue t)) else 0
  -- blocks that avoid the first arrow
  have h₁ : Φ.wordsMap (splitSum t fun Z u r => splitSum r fun W v x =>
        if u.length = 0 then 0 else blockTerm A u v x) =
      (splitSum t fun _ u r => splitSum r fun _ v x =>
        if u.length = 0 then 0 else if v.length = 1 then Φ.wordsMap (blockTerm A u v x) else 0) +
      ∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), G i s := by
    change Φ.wordsMap.toAddMonoidHom _ = _
    rw [← splitSum_eq_sum_range t fun i => ∑ s ∈ Finset.range (n + 1), G i s]
    simp only [splitSum_map, ← splitSum_add]
    refine splitSum_congr_mem t fun U u r hu => ?_
    have hr : n = u.length + r.length := by rw [← Path.length_comp, hu]
    rw [← Finset.sum_subset (Finset.range_mono (show r.length + 1 ≤ n + 1 by omega))
        (fun s _ hs => show G u.length s = 0 from if_neg (by rw [Finset.mem_range] at hs; omega)),
      ← splitSum_eq_sum_range r fun s => G u.length s, ← splitSum_add]
    refine splitSum_congr_mem r fun V v x hv => ?_
    have hl : r.length = v.length + x.length := by rw [← Path.length_comp, hv]
    subst hv hu
    simp only [LinearMap.toAddMonoidHom_coe, G]
    by_cases hu : u.length = 0
    · rw [if_pos hu, map_zero, if_pos hu, if_neg (by omega), add_zero]
    · rw [if_neg hu, if_neg hu]
      by_cases h1 : v.length = 1
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : 2 ≤ v.length
        · rw [if_pos ⟨by omega, h2, by omega⟩, wordOp_wordValue u v x h2]
        · rw [if_neg (by omega)]
          rcases v with _ | ⟨v, e⟩
          · exact wordsMap_blockTerm_nil u x
          · simp only [Path.length_cons] at h1 h2
            omega
  -- blocks that contain it
  have h₂ : Φ.wordsMap (splitSum t fun Z P x => splitSum P fun W u v => wrapTerm A x u v) =
      (splitSum t fun Z P x => if x.length = 0 then splitSum P fun W u v => if u.length = 1 then
        Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0 else 0) +
      ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), H j s := by
    change Φ.wordsMap.toAddMonoidHom _ = _
    rw [← Finset.sum_range_reflect (fun j => ∑ s ∈ Finset.range (n + 1), H j s) (n + 1),
      ← splitSum_eq_sum_range t fun i => ∑ s ∈ Finset.range (n + 1), H (n + 1 - 1 - i) s]
    simp only [splitSum_map, ← splitSum_add]
    refine splitSum_congr_mem t fun Z P x hP => ?_
    have hn : n = P.length + x.length := by rw [← Path.length_comp, hP]
    have hH : (∑ s ∈ Finset.range (n + 1), H (n + 1 - 1 - P.length) s) =
        splitSum P fun _ u _ => H x.length (x.length + u.length) := by
      rw [splitSum_eq_sum_range P fun k => H x.length (x.length + k),
        show n + 1 - 1 - P.length = x.length by omega,
        show P.length + 1 = n + 1 - x.length by omega, ← Finset.sum_Ico_eq_sum_range]
      refine (Finset.sum_subset (fun s hs => ?_) (fun s hs hs' => ?_)).symm
      · rw [Finset.mem_Ico] at hs
        exact Finset.mem_range.2 hs.2
      · refine if_neg ?_
        rw [Finset.mem_range] at hs
        rw [Finset.mem_Ico] at hs'
        omega
    rw [hH, show (if x.length = 0 then splitSum P fun W u v => if u.length = 1 then
        Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0 else 0) =
      splitSum P fun W u v => if x.length = 0 then if u.length = 1 then
        Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0 else 0 by
      split_ifs
      · rfl
      · exact (splitSum_zero P).symm, ← splitSum_add]
    refine splitSum_congr_mem P fun W u v hu => ?_
    have hl : P.length = u.length + v.length := by rw [← Path.length_comp, hu]
    subst hu
    simp only [LinearMap.toAddMonoidHom_coe, H]
    by_cases hu : u.length = 0
    · rw [wrapTerm, if_pos hu, map_zero, if_neg (by omega : ¬u.length = 1),
        if_neg (show ¬(x.length < x.length + u.length ∧
          2 ≤ x.length + u.length ∧ x.length + u.length ≤ n) by omega)]
      simp
    · rw [wordsMap_wrapTerm x u v hu]
      by_cases hxu : x.length + u.length = 1
      · rcases x with _ | ⟨x, e⟩
        · simp only [Path.length_nil, Nat.zero_add] at hxu ⊢
          rw [if_pos trivial, if_pos hxu, if_neg (show ¬(0 < u.length ∧ 2 ≤ u.length ∧ u.length ≤ n)
            by omega), add_zero, Path.nil_comp]
          simp [shiftedSign, pathDeg, A]
        · simp only [Path.length_cons] at hxu
          omega
      · have hxu' : (if x.length = 0 then if u.length = 1 then
            Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0 else 0) = 0 := by
          split_ifs <;> first | omega | rfl
        rw [hxu', zero_add, if_pos ⟨by omega, by omega, by omega⟩, ← hP, wordRot_pow_wordValue,
          map_zsmul]
        refine congrArg (fun z => ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) • z) ?_
        have h := wordOp_wordValue (Path.nil : Path Z Z) (x.comp u) v
          (by rw [Path.length_comp]; omega)
        rw [Path.nil_comp, Path.comp_assoc, Path.length_nil, Path.length_comp] at h
        exact h.symm
  -- blocks of one arrow
  have h₃ : (splitSum t fun _ u r => splitSum r fun _ v x =>
        if u.length = 0 then 0 else if v.length = 1 then Φ.wordsMap (blockTerm A u v x) else 0) +
      (splitSum t fun Z P x => if x.length = 0 then splitSum P fun W u v => if u.length = 1 then
        Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0 else 0) =
      Φ.wordD (wordValue t) := by
    rw [splitSum_last t fun Z P _ => splitSum P fun W u v => if u.length = 1 then
        Φ.wordsMap (blockTerm A (Path.nil : Path X X) u v) else 0,
      ← splitSum_first t fun U u r => splitSum r fun _ v x => if v.length = 1 then
        Φ.wordsMap (blockTerm A u v x) else 0,
      ← splitSum_add, wordD_eq_splitSum t ht]
    refine splitSum_congr t fun U u r => ?_
    split_ifs
    · rw [splitSum_zero, zero_add]
    · rw [add_zero]
  -- all the blocks
  have h₄ : (∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), G i s) +
      (∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), H j s) =
      ∑ s ∈ Finset.Icc 2 n, ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range n).filter
          (fun p => p.1 + s ≤ n ∧
            CyclicBar.collapse p.1 s p.2 = 0),
          Φ.wordOp p.1 s ((Φ.wordRot ^ p.2) (wordValue t)) := by
    rw [Finset.sum_comm (f := G), Finset.sum_comm (f := H), ← Finset.sum_add_distrib,
      ← Finset.sum_subset (s₁ := Finset.Icc 2 n) (fun s hs => ?_) fun s hs hs' => ?_]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Icc] at hs
      have hn : H n s = 0 := if_neg (by omega)
      rw [Finset.sum_range_succ (fun j => H j s), hn, add_zero, Finset.sum_filter,
        Finset.sum_product]
      symm
      refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        show _ = (if j = 0 then G i s else 0) + (if i = 0 then H j s else 0) from ?_).trans ?_
      · simp only [G, H, CyclicBar.collapse]
        rw [Finset.mem_range] at hj
        split_ifs <;> first | omega | simp only [add_zero, zero_add]
        all_goals subst_vars
        all_goals first | omega | rfl
      · simp only [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
    · rw [Finset.mem_Icc] at hs
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_range] at hs
      rw [Finset.mem_Icc] at hs'
      simp only [G, H]
      rw [Finset.sum_eq_zero fun i _ => if_neg (by omega),
        Finset.sum_eq_zero fun j _ => if_neg (by omega), add_zero]
  rw [boundary_eq, map_add, h₁, h₂, add_add_add_comm, h₃, h₄]

end UnitalExtendedCalabiYau

end

end ChainFactorization
