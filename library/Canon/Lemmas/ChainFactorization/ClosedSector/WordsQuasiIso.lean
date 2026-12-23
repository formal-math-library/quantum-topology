/-
Hochschild chains and values at cyclic words.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.HochschildComparison
import Canon.Lemmas.ChainFactorization.ClosedSector.PathChains
import Canon.Lemmas.ChainFactorization.ClosedSector.WordCyclicBar

/-!
# Hochschild chains compute the cyclic bar complex of the values

Filter both complexes by the lengths of the words.  On the chains of one length the Hochschild
boundary is the sum of the differentials of the single arrows, and the comparison is, word by
word, the quasi-isomorphism of `PathChains`; so it is a quasi-isomorphism.

* `UnitalExtendedCalabiYau.closedChains`: all Hochschild chains.
* `UnitalExtendedCalabiYau.isHomologyIso_closedWordsMap`: they compute the cyclic bar complex.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver
open scoped TensorProduct

namespace ChainFactorization

noncomputable section

namespace UnitalExtendedCalabiYau

variable {K : Type w} [Field K] {Λ : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim}

variable (Φ) in
/-- The tensors of closed paths of `n` arrows. -/
def lengthChains (n : ℕ) : Submodule K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  Submodule.span K {w | ∃ (X : Φ.intervalQuiver.Obj) (t : Path X X),
    t.length ≠ 0 ∧ t.length = n ∧ w = pathWord t}

theorem pathWord_mem_lengthChains {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    pathWord t ∈ Φ.lengthChains t.length :=
  Submodule.subset_span ⟨X, t, ht, rfl, rfl⟩

theorem lengthChains_induction {n : ℕ} {P : TensorAlgebra K (Arrows Φ.intervalQuiver) → Prop}
    (h₀ : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : K) a, P a → P (c • a))
    (hword : ∀ (X : Φ.intervalQuiver.Obj) (t : Path X X), t.length ≠ 0 → t.length = n →
      P (pathWord t))
    {w : TensorAlgebra K (Arrows Φ.intervalQuiver)} (hw : w ∈ Φ.lengthChains n) : P w := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨X, t, ht, hn, rfl⟩ := hw; exact hword X t ht hn
  | zero => exact h₀
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

variable (Φ) in
/-- The chains of length less than `n`. -/
def shorterChains (n : ℕ) : Submodule K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  ⨆ m ∈ Finset.range n, Φ.lengthChains m

variable (Φ) in
/-- All Hochschild chains. -/
def closedChains : Submodule K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  ⨆ n, Φ.lengthChains n

theorem lengthChains_le_shorterChains {m n : ℕ} (h : m < n) :
    Φ.lengthChains m ≤ Φ.shorterChains n :=
  le_iSup₂_of_le m (Finset.mem_range.2 h) le_rfl

theorem shorterChains_mono {m n : ℕ} (h : m ≤ n) : Φ.shorterChains m ≤ Φ.shorterChains n :=
  iSup₂_le fun _ hk => lengthChains_le_shorterChains (lt_of_lt_of_le (Finset.mem_range.1 hk) h)

theorem shorterChains_succ (n : ℕ) :
    Φ.shorterChains (n + 1) ≤ Φ.lengthChains n ⊔ Φ.shorterChains n :=
  iSup₂_le fun k hk => by
    by_cases h : k = n
    · exact h ▸ le_sup_left
    · exact le_sup_of_le_right
        (lengthChains_le_shorterChains (by have := Finset.mem_range.1 hk; omega))

/-- The parts of the boundary that keep the length are the differentials of the single arrows. -/
theorem boundary_sub_singleBlocks {X : Φ.intervalQuiver.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    boundary Φ.toAInfinityCategory t - singleBlocks Φ.toAInfinityCategory t ∈
      Φ.shorterChains t.length := by
  let A := Φ.toAInfinityCategory
  let S := Φ.shorterChains t.length
  have hmem : ∀ {Z : Φ.intervalQuiver.Obj} (p : Path Z Z), p.length ≠ 0 → p.length < t.length →
      S.mkQ.toAddMonoidHom (pathWord p) = 0 := fun p hp h =>
    (Submodule.Quotient.mk_eq_zero S).2
      (lengthChains_le_shorterChains h (pathWord_mem_lengthChains p hp))
  rw [← Submodule.Quotient.mk_eq_zero S, Submodule.Quotient.mk_sub, sub_eq_zero]
  show S.mkQ.toAddMonoidHom (boundary A t) = S.mkQ.toAddMonoidHom (singleBlocks A t)
  rw [boundary_eq, singleBlocks, map_add, splitSum_map, splitSum_map, splitSum_map]
  have h₁ : (splitSum t fun Z u r => S.mkQ.toAddMonoidHom (splitSum r fun W v x =>
        if u.length = 0 then 0 else blockTerm A u v x)) =
      splitSum t fun Z u r => if u.length = 0 then 0 else splitSum r fun W v x =>
        if v.length = 1 then S.mkQ.toAddMonoidHom (blockTerm A u v x) else 0 := by
    refine splitSum_congr_mem t fun U u r hu => ?_
    rw [splitSum_map]
    split_ifs with hu₀
    · simp only [map_zero, splitSum_zero]
    refine splitSum_congr_mem r fun V v x hv => ?_
    split_ifs with h
    · rfl
    · subst hu hv
      rcases v with _ | ⟨v, f⟩
      · rw [blockTerm, A.μ_nil, map_zero, mul_zero, zero_mul, smul_zero, map_zero]
      · rw [blockTerm_eq, map_zsmul, hmem _ (by rw [Path.length_comp, Path.length_cons]; omega)
          (by simp only [Path.length_comp, Path.length_cons] at h ⊢; omega), smul_zero]
  have h₂ : (splitSum t fun Z P x => S.mkQ.toAddMonoidHom (splitSum P fun W u v =>
        wrapTerm A x u v)) =
      splitSum t fun Z P x => if x.length = 0 then splitSum P fun W u v => if u.length = 1 then
        S.mkQ.toAddMonoidHom (blockTerm A (Path.nil : Path X X) u v) else 0 else 0 := by
    refine splitSum_congr_mem t fun Z P x hP => ?_
    rw [splitSum_map]
    split_ifs with hx
    · refine splitSum_congr_mem P fun W u v hu => ?_
      rcases x with _ | ⟨x, e⟩
      · subst hP hu
        by_cases hu₀ : u.length = 0
        · rw [wrapTerm, if_pos hu₀, map_zero, if_neg (by omega)]
        · rw [wrapTerm_eq, if_neg hu₀, blockTerm_eq]
          split_ifs with h
          · simp [shiftedSign, pathDeg, Path.nil_comp]
          · rw [map_zsmul, hmem _ (by rw [Path.length_comp, Path.length_cons]; omega)
              (by simp only [Path.nil_comp, Path.length_comp, Path.length_cons,
                Path.length_nil] at h ⊢; omega), smul_zero]
      · simp at hx
    · refine (splitSum_congr_mem P fun W u v hu => ?_).trans (splitSum_zero P)
      subst hP hu
      by_cases hu₀ : u.length = 0
      · rw [wrapTerm, if_pos hu₀, map_zero]
      · rw [wrapTerm_eq, if_neg hu₀, map_zsmul,
          hmem _ (by rw [Path.length_comp, Path.length_cons]; omega)
            (by simp only [Path.length_comp, Path.length_cons, Path.length_nil]; omega),
          smul_zero]
  rw [h₁, h₂, splitSum_last t fun Z P _ => splitSum P fun W u v => if u.length = 1 then
      S.mkQ.toAddMonoidHom (blockTerm A (Path.nil : Path X X) u v) else 0,
    ← splitSum_first t fun U u r => splitSum r fun _ v x => if v.length = 1 then
      S.mkQ.toAddMonoidHom (blockTerm A u v x) else 0, ← splitSum_add]
  refine splitSum_congr t fun U u r => ?_
  rw [splitSum_map]
  have hm : ∀ (W : Φ.intervalQuiver.Obj) (v : Path U W) (x : Path W X),
      S.mkQ.toAddMonoidHom (if v.length = 1 then blockTerm A u v x else 0) =
        if v.length = 1 then S.mkQ.toAddMonoidHom (blockTerm A u v x) else 0 := fun W v x => by
    split_ifs
    · rfl
    · rw [map_zero]
  rw [splitSum_congr r fun W v x => hm W v x]
  split_ifs
  · rw [zero_add]
  · rw [add_zero]

theorem singleD_mem_lengthChains {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) : singleD Φ.toAInfinityCategory x ∈ Φ.lengthChains n := by
  refine lengthChains_induction
    (P := fun x => singleD Φ.toAInfinityCategory x ∈ Φ.lengthChains n) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) (fun X t ht hn => ?_) hx
  rw [singleD_pathWord _ t ht, singleBlocks]
  refine splitSum_mem _ t fun U u r hu => splitSum_mem _ r fun V v x hv => ?_
  split_ifs with h
  · rw [blockTerm_eq]
    subst hu hv
    have hl : ((u.cons (muArrow Φ.toAInfinityCategory v)).comp x).length = n := by
      simp only [Path.length_comp, Path.length_cons] at hn ⊢
      omega
    exact zsmul_mem (hl ▸ pathWord_mem_lengthChains _ (by rw [hl, ← hn]; exact ht)) _
  · exact zero_mem _

theorem boundaryMap_sub_singleD {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) :
    boundaryMap Φ.toAInfinityCategory x - singleD Φ.toAInfinityCategory x ∈
      Φ.shorterChains n :=
  lengthChains_induction (P := fun x => boundaryMap Φ.toAInfinityCategory x -
      singleD Φ.toAInfinityCategory x ∈ Φ.shorterChains n) (by simp)
    (fun a b ha hb => by rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ c ha)
    (fun X t ht hn => by
      rw [boundaryMap_pathWord _ t ht, singleD_pathWord _ t ht, ← hn]
      exact boundary_sub_singleBlocks t ht) hx

theorem boundaryMap_mem_shorterChains {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.shorterChains n) :
    boundaryMap Φ.toAInfinityCategory x ∈ Φ.shorterChains n := by
  refine (iSup₂_le fun m hm y hy => ?_ :
    Φ.shorterChains n ≤ (Φ.shorterChains n).comap (boundaryMap Φ.toAInfinityCategory)) hx
  have hmn := Finset.mem_range.1 hm
  have h := add_mem (shorterChains_mono (Nat.le_of_lt hmn) (boundaryMap_sub_singleD hy))
    (lengthChains_le_shorterChains hmn (singleD_mem_lengthChains hy))
  rwa [sub_add_cancel] at h

theorem shorterChains_le_closedChains (n : ℕ) : Φ.shorterChains n ≤ Φ.closedChains :=
  iSup₂_le fun m _ => le_iSup _ m

theorem exists_mem_shorterChains {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.closedChains) : ∃ n, x ∈ Φ.shorterChains n :=
  (Submodule.mem_iSup_of_directed _
      (Monotone.directed_le fun _ _ h => shorterChains_mono h)).1
    ((iSup_le fun n => le_iSup_of_le (n + 1) (lengthChains_le_shorterChains n.lt_succ_self) :
      Φ.closedChains ≤ ⨆ n, Φ.shorterChains n) hx)

theorem boundaryMap_mem_closedChains (x : TensorAlgebra K (Arrows Φ.intervalQuiver))
    (hx : x ∈ Φ.closedChains) : boundaryMap Φ.toAInfinityCategory x ∈ Φ.closedChains := by
  obtain ⟨n, hn⟩ := exists_mem_shorterChains hx
  exact shorterChains_le_closedChains n (boundaryMap_mem_shorterChains hn)

variable (Φ) in
/-- The Hochschild boundary on all chains. -/
def closedBoundary : Φ.closedChains →ₗ[K] Φ.closedChains :=
  (boundaryMap Φ.toAInfinityCategory).restrict boundaryMap_mem_closedChains

theorem closedBoundary_sq : Φ.closedBoundary ∘ₗ Φ.closedBoundary = 0 := by
  refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
  refine Submodule.iSup_induction Φ.lengthChains
    (motive := fun x => boundaryMap Φ.toAInfinityCategory (boundaryMap Φ.toAInfinityCategory x) = 0)
    hx (fun n y hy => ?_) (by simp) (fun y z hy hz => by rw [map_add, map_add, hy, hz, add_zero])
  exact lengthChains_induction (P := fun x =>
      boundaryMap Φ.toAInfinityCategory (boundaryMap Φ.toAInfinityCategory x) = 0) (by simp)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero])
    (fun c a ha => by rw [map_smul, map_smul, ha, smul_zero])
    (fun X t ht _ => by rw [boundaryMap_pathWord _ t ht, boundaryMap_boundary]) hy

theorem wordsMap_mem_wordLength {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) : Φ.wordsMap x ∈ Φ.wordLength n :=
  lengthChains_induction (P := fun x => Φ.wordsMap x ∈ Φ.wordLength n) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
    (fun X t ht hn => by
      obtain ⟨a, -, hae⟩ := exists_pathValue t ht (L := (loopWord t ht).1) rfl
      rw [wordsMap_pathWord t ht, wordValue, hae, toWords_incl (loopWord t ht) rfl, ← hn,
        ← size_loopWord t ht]
      exact zsmul_mem (Φ.wordIncl_mem _ _) _) hx

theorem wordsMap_boundaryMap {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.closedChains) :
    Φ.wordsMap (boundaryMap Φ.toAInfinityCategory x) =
      Φ.wordCyclicBar.boundary (Φ.wordsMap x) :=
  Submodule.iSup_induction Φ.lengthChains
    (motive := fun x => Φ.wordsMap (boundaryMap Φ.toAInfinityCategory x) =
      Φ.wordCyclicBar.boundary (Φ.wordsMap x))
    hx (fun n y hy => lengthChains_induction
      (P := fun x => Φ.wordsMap (boundaryMap Φ.toAInfinityCategory x) =
        Φ.wordCyclicBar.boundary (Φ.wordsMap x)) (by simp)
      (fun a b ha hb => by simp only [map_add, ha, hb])
      (fun c a ha => by simp only [map_smul, ha])
      (fun X t ht _ => by
        rw [boundaryMap_pathWord _ t ht, wordsMap_boundary t ht,
          Φ.wordCyclicBar.boundary_apply
            (wordsMap_mem_wordLength (pathWord_mem_lengthChains t ht)),
          wordsMap_pathWord t ht, CyclicBar.boundaryTerm, LinearMap.add_apply,
          LinearMap.sum_apply]
        simp only [CyclicBar.slotSum_apply]
        rfl) hy)
    (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])

variable (Φ) in
/-- The component at a word of the values. -/
def wordComponent (W : ClosedWord Λ) : Φ.WordValues →ₗ[K] Φ.obj (arcs W.1) :=
  open Classical in DirectSum.component K _ (fun W : ClosedWord Λ => Φ.obj (arcs W.1)) W

open Classical in
theorem wordComponent_incl (W W' : ClosedWord Λ) (x : Φ.obj (arcs W'.1)) :
    Φ.wordComponent W (Φ.wordIncl W' x) = if h : W' = W then h ▸ x else 0 :=
  DirectSum.component.of ..

theorem wordComponent_incl_self (W : ClosedWord Λ) (x : Φ.obj (arcs W.1)) :
    Φ.wordComponent W (Φ.wordIncl W x) = x := by
  classical
  rw [wordComponent_incl, dif_pos rfl]

theorem wordComponent_incl_of_ne {W W' : ClosedWord Λ} (h : W' ≠ W) (x : Φ.obj (arcs W'.1)) :
    Φ.wordComponent W (Φ.wordIncl W' x) = 0 := by
  classical
  rw [wordComponent_incl, dif_neg h]

theorem wordComponent_wordD (W : ClosedWord Λ) (y : Φ.WordValues) :
    Φ.wordComponent W (Φ.wordD y) =
      ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • Φ.d _ (Φ.wordComponent W y) := by
  refine LinearMap.congr_fun (f := Φ.wordComponent W ∘ₗ Φ.wordD)
    (g := ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • (Φ.d (arcs W.1) ∘ₗ Φ.wordComponent W))
    (Φ.words_ext fun W' x => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, wordD_incl, map_zsmul]
  by_cases h : W' = W
  · subst h
    rw [wordComponent_incl_self, wordComponent_incl_self]
  · rw [wordComponent_incl_of_ne h, wordComponent_incl_of_ne h, map_zero, smul_zero, smul_zero]

variable (Φ) in
open Classical in
/-- The part of a chain along a word. -/
def wordPart (W : ClosedWord Λ) : Module.End K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  ofPaths (fun _ _ t => if pathObjs t = W.1 then pathWord t else 0)
    fun X Y Z V n p c f g s => by
      beta_reduce
      simp only [pathObjs_cons_comp]
      split_ifs
      · exact isArrowLinear_pathWord.map_combination p c f g s
      · simp

theorem wordPart_pathWord_of_eq {W : ClosedWord Λ} {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (ht : t.length ≠ 0) (h : pathObjs t = W.1) : Φ.wordPart W (pathWord t) = pathWord t :=
  (ofPaths_pathWord _ _ t ht).trans (if_pos h)

theorem wordPart_pathWord_of_ne {W : ClosedWord Λ} {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (ht : t.length ≠ 0) (h : pathObjs t ≠ W.1) : Φ.wordPart W (pathWord t) = 0 :=
  (ofPaths_pathWord _ _ t ht).trans (if_neg h)

theorem wordPart_mem {W : ClosedWord Λ} {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) : Φ.wordPart W x ∈ Φ.sequenceWords W.1 :=
  lengthChains_induction (P := fun x => Φ.wordPart W x ∈ Φ.sequenceWords W.1) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
    (fun X t ht _ => by
      by_cases h : pathObjs t = W.1
      · rw [wordPart_pathWord_of_eq t ht h]
        exact pathWord_mem_sequenceWords t ht h
      · rw [wordPart_pathWord_of_ne t ht h]
        exact zero_mem _) hx

/-- The part of a chain along a word gives the component of its value there. -/
theorem sequenceValue_wordPart {W : ClosedWord Λ} {n : ℕ}
    {x : TensorAlgebra K (Arrows Φ.intervalQuiver)} (hx : x ∈ Φ.lengthChains n) :
    Φ.valueProj (arcs W.1) (Φ.signedValue (Φ.wordPart W x)) =
      Φ.wordComponent W (Φ.wordsMap x) :=
  lengthChains_induction (P := fun x => Φ.valueProj (arcs W.1) (Φ.signedValue (Φ.wordPart W x)) =
      Φ.wordComponent W (Φ.wordsMap x)) (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha])
    (fun X t ht _ => by
      obtain ⟨a, -, hae⟩ := exists_pathValue t ht (L := (loopWord t ht).1) rfl
      rw [wordsMap_pathWord t ht, wordValue, map_zsmul, hae, toWords_incl (loopWord t ht) rfl]
      by_cases h : loopWord t ht = W
      · subst h
        rw [wordPart_pathWord_of_eq t ht rfl, signedValue_pathWord t ht, map_zsmul, hae,
          wordComponent_incl_self]
        refine congrArg _ ((valueProj_incl _ a).trans ?_)
        exact (Φ.perm_refl _ a).symm
      · rw [wordPart_pathWord_of_ne t ht fun e => h (Subtype.ext e),
          wordComponent_incl_of_ne h, map_zero, map_zero, smul_zero]) hx

theorem wordPart_singleD {W : ClosedWord Λ} {n : ℕ}
    {x : TensorAlgebra K (Arrows Φ.intervalQuiver)} (hx : x ∈ Φ.lengthChains n) :
    Φ.wordPart W (singleD Φ.toAInfinityCategory x) =
      singleD Φ.toAInfinityCategory (Φ.wordPart W x) :=
  lengthChains_induction (P := fun x => Φ.wordPart W (singleD Φ.toAInfinityCategory x) =
      singleD Φ.toAInfinityCategory (Φ.wordPart W x)) (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha])
    (fun X t ht _ => by
      have h' := singleBlocks_mem t
      rw [singleD_pathWord _ t ht]
      by_cases h : pathObjs t = W.1
      · rw [wordPart_pathWord_of_eq t ht h, singleD_pathWord _ t ht]
        exact sequenceWords_induction
          (P := fun y => Φ.wordPart W y = y) (map_zero _)
          (fun a b ha hb => by rw [map_add, ha, hb]) (fun c a ha => by rw [map_smul, ha])
          (fun Y Z p hp hpL => wordPart_pathWord_of_eq p hp (hpL.trans h)) h'
      · rw [wordPart_pathWord_of_ne t ht h, map_zero]
        exact sequenceWords_induction
          (P := fun y => Φ.wordPart W y = 0) (map_zero _)
          (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c a ha => by rw [map_smul, ha, smul_zero])
          (fun Y Z p hp hpL => wordPart_pathWord_of_ne p hp (hpL ▸ h)) h') hx

/-- A chain of one length is the sum of its parts along finitely many words. -/
theorem exists_wordPart_sum {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) :
    ∃ S : Finset (ClosedWord Λ), (∀ W ∈ S, W.size = n) ∧
      ∀ S' : Finset (ClosedWord Λ), S ⊆ S' → ∑ W ∈ S', Φ.wordPart W x = x := by
  classical
  refine lengthChains_induction (P := fun x => ∃ S : Finset (ClosedWord Λ),
    (∀ W ∈ S, W.size = n) ∧ ∀ S' : Finset (ClosedWord Λ), S ⊆ S' →
      ∑ W ∈ S', Φ.wordPart W x = x) ⟨∅, by simp, fun S' _ => by simp⟩ ?_ ?_ ?_ hx
  · rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
    refine ⟨S ∪ T, fun W hW => (Finset.mem_union.1 hW).elim (hS W) (hT W), fun S' h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [ha S' (Finset.union_subset_left h), hb S' (Finset.union_subset_right h)]
  · rintro c a ⟨S, hS, ha⟩
    exact ⟨S, hS, fun S' h => by simp only [map_smul, ← Finset.smul_sum, ha S' h]⟩
  · intro X t ht hn
    refine ⟨{loopWord t ht}, by simp [size_loopWord, hn], fun S' h => ?_⟩
    rw [Finset.sum_eq_single_of_mem (loopWord t ht) (h (Finset.mem_singleton_self _))
      fun W _ hW => wordPart_pathWord_of_ne t ht fun e => hW (Subtype.ext e.symm)]
    exact wordPart_pathWord_of_eq t ht rfl

theorem sequenceWords_le_lengthChains (W : ClosedWord Λ) :
    Φ.sequenceWords W.1 ≤ Φ.lengthChains W.size := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨X, Y, t, ht, hL, rfl⟩
  have hne := pathObjs_ne_nil t
  have hs := span_pathObjs t hne
  obtain rfl : Y = X := by
    have h := W.2.2
    rw [← hL, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at h
    exact (congrArg Prod.snd hs).symm.trans ((Option.some.inj h).symm.trans (congrArg Prod.fst hs))
  have hn : t.length = W.size := by rw [ClosedWord.size, ← hL, length_pathObjs]; rfl
  exact hn ▸ pathWord_mem_lengthChains t ht

/-- **Injectivity on one length.** -/
theorem exists_singleD_eq {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) (hdx : singleD Φ.toAInfinityCategory x = 0) {u : Φ.WordValues}
    (hfx : Φ.wordsMap x = Φ.wordD u) :
    ∃ a ∈ Φ.lengthChains n, singleD Φ.toAInfinityCategory a = x := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_wordPart_sum hx
  have h : ∀ W ∈ S, ∃ a ∈ Φ.lengthChains n,
      singleD Φ.toAInfinityCategory a = Φ.wordPart W x := fun W hW => by
    have hl := W.length_eq
    obtain ⟨⟨a, ha⟩, hae⟩ := (Φ.isHomologyIso_sequenceValue W.1
      (by have := W.one_le_size; omega)).2.2.1 ⟨_, wordPart_mem (W := W) hx⟩
      (Subtype.ext (by
        show singleD Φ.toAInfinityCategory (Φ.wordPart W x) = 0
        rw [← wordPart_singleD hx, hdx, map_zero]))
      ⟨Φ.wordComponent W u, by
        show _ = Φ.valueProj (arcs W.1) (Φ.signedValue (Φ.wordPart W x))
        rw [sequenceValue_wordPart hx, hfx, wordComponent_wordD, LinearMap.smul_apply, hl,
          negOnePow_eq_of_even (i := ((W.size + 1 : ℕ) : ℤ)) (j := (W.size : ℤ) - 1)
            ⟨1, by push_cast; ring⟩]⟩
    exact ⟨a, hS W hW ▸ sequenceWords_le_lengthChains W ha, congrArg Subtype.val hae⟩
  choose a ha hae using h
  refine ⟨∑ W ∈ S.attach, a W.1 W.2, sum_mem fun W _ => ha _ _, ?_⟩
  rw [map_sum]
  simp only [hae]
  rw [Finset.sum_attach S fun W => Φ.wordPart W x]
  exact hsum S (Finset.Subset.refl S)

/-- The values at words of `n` intervals are sums of their components. -/
theorem exists_wordIncl_sum {n : ℕ} {u : Φ.WordValues} (hu : u ∈ Φ.wordLength n) :
    ∃ S : Finset (ClosedWord Λ), (∀ W ∈ S, W.size = n) ∧
      ∀ S' : Finset (ClosedWord Λ), S ⊆ S' →
        ∑ W ∈ S', Φ.wordIncl W (Φ.wordComponent W u) = u := by
  classical
  refine Φ.wordLength_induction (P := fun u => ∃ S : Finset (ClosedWord Λ),
    (∀ W ∈ S, W.size = n) ∧ ∀ S' : Finset (ClosedWord Λ), S ⊆ S' →
      ∑ W ∈ S', Φ.wordIncl W (Φ.wordComponent W u) = u) ⟨∅, by simp, fun S' _ => by simp⟩ ?_ ?_ hu
  · rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
    refine ⟨S ∪ T, fun W hW => (Finset.mem_union.1 hW).elim (hS W) (hT W), fun S' h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [ha S' (Finset.union_subset_left h), hb S' (Finset.union_subset_right h)]
  · intro W hn x
    refine ⟨{W}, by simp [hn], fun S' h => ?_⟩
    rw [Finset.sum_eq_single_of_mem W (h (Finset.mem_singleton_self _))
      fun V _ hV => by rw [wordComponent_incl_of_ne hV.symm, map_zero], wordComponent_incl_self]

theorem wordsMap_sequenceWords {W : ClosedWord Λ} (a : Φ.sequenceWords W.1) :
    Φ.wordsMap a.1 = Φ.wordIncl W (Φ.sequenceValue W.1 a) := by
  refine LinearMap.congr_fun (f := Φ.wordsMap ∘ₗ (Φ.sequenceWords W.1).subtype)
    (g := Φ.wordIncl W ∘ₗ Φ.sequenceValue W.1) (sequenceWords_ext fun X Y t ht hL => ?_) a
  have hne := pathObjs_ne_nil t
  obtain rfl : Y = X := by
    have h := W.2.2
    have hs := span_pathObjs t hne
    rw [← hL, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at h
    exact (congrArg Prod.snd hs).symm.trans ((Option.some.inj h).symm.trans (congrArg Prod.fst hs))
  obtain rfl : loopWord t ht = W := Subtype.ext hL
  obtain ⟨x, -, hxe⟩ := exists_pathValue t ht (L := (loopWord t ht).1) rfl
  show Φ.wordsMap (pathWord t) = Φ.wordIncl _ (Φ.sequenceValue _ _)
  rw [wordsMap_pathWord t ht, wordValue,
    sequenceValue_pathWord t ht (L := (loopWord t ht).1) rfl hxe, hxe,
    toWords_incl (loopWord t ht) rfl, map_zsmul]
  exact congrArg (fun y => _ • Φ.wordIncl _ y) (Φ.perm_refl _ x)

/-- **Surjectivity on one length.** -/
theorem exists_singleD_eq_zero {n : ℕ} {u : Φ.WordValues} (hu : u ∈ Φ.wordLength n)
    (hdu : Φ.wordD u = 0) :
    ∃ a ∈ Φ.lengthChains n, singleD Φ.toAInfinityCategory a = 0 ∧
      ∃ c ∈ Φ.wordLength n, Φ.wordD c = u - Φ.wordsMap a := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_wordIncl_sum hu
  have h : ∀ W ∈ S, ∃ a : Φ.sequenceWords W.1, singleD Φ.toAInfinityCategory a.1 = 0 ∧
      ∃ c, Φ.wordD (Φ.wordIncl W c) =
        Φ.wordIncl W (Φ.wordComponent W u) - Φ.wordsMap a.1 := fun W hW => by
    have hl := W.length_eq
    have hd : ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) •
        Φ.d _ (Φ.wordComponent W u) = 0 := by
      rw [← wordComponent_wordD, hdu, map_zero]
    have hsign : (((W.1.length : ℤ).negOnePow : ℤˣ) : ℤ) =
        ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) := by
      rw [hl]
      exact negOnePow_eq_of_even ⟨1, by push_cast; ring⟩
    obtain ⟨a, hda, c, hc⟩ := (Φ.isHomologyIso_sequenceValue W.1
      (by have := W.one_le_size; omega)).2.2.2 (Φ.wordComponent W u)
      (by rw [LinearMap.smul_apply, hsign, hd])
    refine ⟨a, congrArg Subtype.val hda, c, ?_⟩
    rw [wordsMap_sequenceWords, wordD_incl, ← map_sub, ← map_zsmul, ← hsign]
    exact congrArg _ hc
  choose a hda c hc using h
  refine ⟨∑ W ∈ S.attach, (a W.1 W.2).1,
    sum_mem fun W _ => hS W.1 W.2 ▸ sequenceWords_le_lengthChains W.1 (a W.1 W.2).2, ?_,
    ∑ W ∈ S.attach, Φ.wordIncl W.1 (c W.1 W.2),
    sum_mem fun W _ => hS W.1 W.2 ▸ Φ.wordIncl_mem W.1 _, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun W _ => hda _ _
  · rw [map_sum, map_sum]
    simp only [hc]
    rw [Finset.sum_sub_distrib, Finset.sum_attach S fun W => Φ.wordIncl W (Φ.wordComponent W u),
      hsum S (Finset.Subset.refl S)]

theorem eq_zero_of_mem_lengthChains {n : ℕ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ Φ.lengthChains n) (hx' : x ∈ Φ.shorterChains n) : x = 0 := by
  obtain ⟨S, hS, hsum⟩ := exists_wordPart_sum hx
  rw [← hsum S (Finset.Subset.refl S)]
  refine Finset.sum_eq_zero fun W hW => ?_
  refine (iSup₂_le fun m hm y hy => ?_ :
    Φ.shorterChains n ≤ LinearMap.ker (Φ.wordPart W)) hx'
  rw [LinearMap.mem_ker]
  refine lengthChains_induction (P := fun y => Φ.wordPart W y = 0) (map_zero _)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a ha => by rw [map_smul, ha, smul_zero])
    (fun X t ht hm' => wordPart_pathWord_of_ne t ht fun e => ?_) hy
  have := congrArg List.length e
  rw [length_pathObjs, W.length_eq, hS W hW, hm'] at this
  have := Finset.mem_range.1 hm
  omega

variable (Φ) in
/-- The comparison on all Hochschild chains. -/
def closedWordsMap : Φ.closedChains →ₗ[K] Φ.WordValues :=
  Φ.wordsMap ∘ₗ Φ.closedChains.subtype

variable (Φ) in
/-- **The Hochschild chains compute the cyclic bar complex of the values at cyclic words.** -/
theorem isHomologyIso_closedWordsMap :
    IsHomologyIso Φ.closedBoundary Φ.wordCyclicBar.boundary Φ.closedWordsMap := by
  refine IsHomologyIso.of_filtration closedBoundary_sq Φ.wordCyclicBar.boundary_boundary
    (LinearMap.ext fun x => wordsMap_boundaryMap x.2)
    (fun n => (Φ.shorterChains n).comap Φ.closedChains.subtype)
    (CyclicBar.shorter Φ.wordCyclicBar) ?_ (by simp [CyclicBar.shorter])
    (fun _ _ h => Submodule.comap_mono (shorterChains_mono h))
    (fun _ _ h => CyclicBar.shorter_mono h) (fun x => exists_mem_shorterChains x.2)
    CyclicBar.exists_mem_shorter (fun n x hx => ?_) ?_ ?_
  · simp [shorterChains]
  · exact (iSup₂_le fun m hm y hy => CyclicBar.le_shorter (Finset.mem_range.1 hm)
        (wordsMap_mem_wordLength hy) :
      Φ.shorterChains n ≤ (CyclicBar.shorter Φ.wordCyclicBar n).comap Φ.wordsMap) hx
  · rintro n ⟨x, hxc⟩ hx hdx w hw hfw
    obtain ⟨v, hv, x', hx', rfl⟩ := Submodule.mem_sup.1 (shorterChains_succ n hx)
    obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.1 (CyclicBar.shorter_succ n hw)
    have hdv : singleD Φ.toAInfinityCategory v = 0 :=
      eq_zero_of_mem_lengthChains (singleD_mem_lengthChains hv) (by
        have h : boundaryMap Φ.toAInfinityCategory (v + x') ∈ Φ.shorterChains n := hdx
        rw [map_add] at h
        have h' := sub_mem (sub_mem h (boundaryMap_mem_shorterChains hx'))
          (boundaryMap_sub_singleD hv)
        rwa [add_sub_cancel_right, sub_sub_cancel] at h')
    have hfv : Φ.wordsMap v = Φ.wordD u := sub_eq_zero.1 (CyclicBar.eq_zero_of_mem_shorter
      (B := Φ.wordCyclicBar) (sub_mem (wordsMap_mem_wordLength hv) (Φ.wordD_mem hu)) (by
        have hf : Φ.wordsMap x' ∈ CyclicBar.shorter Φ.wordCyclicBar n :=
          (iSup₂_le fun m hm y hy => CyclicBar.le_shorter (Finset.mem_range.1 hm)
            (wordsMap_mem_wordLength hy) :
            Φ.shorterChains n ≤ (CyclicBar.shorter Φ.wordCyclicBar n).comap Φ.wordsMap) hx'
        have h := add_mem (sub_mem (add_mem hfw (CyclicBar.boundary_mem_shorter hw')) hf)
          (CyclicBar.boundary_sub_d (B := Φ.wordCyclicBar) hu)
        convert h using 1
        simp only [closedWordsMap, LinearMap.comp_apply, Submodule.subtype_apply, map_add]
        show _ = _ + (_ - Φ.wordD u)
        abel))
    obtain ⟨a, ha, hae⟩ := exists_singleD_eq hv hdv hfv
    refine ⟨⟨a, le_iSup Φ.lengthChains n ha⟩, lengthChains_le_shorterChains n.lt_succ_self ha, ?_⟩
    show v + x' - boundaryMap Φ.toAInfinityCategory a ∈ Φ.shorterChains n
    have h := sub_mem hx' (boundaryMap_sub_singleD ha)
    rw [← hae]
    convert h using 1
    abel
  · intro n z hz hdz
    obtain ⟨u, hu, z', hz', rfl⟩ := Submodule.mem_sup.1 (CyclicBar.shorter_succ n hz)
    have hdu : Φ.wordD u = 0 :=
      CyclicBar.eq_zero_of_mem_shorter (B := Φ.wordCyclicBar) (Φ.wordD_mem hu) (by
        rw [map_add] at hdz
        have h := sub_mem (sub_mem hdz (CyclicBar.boundary_mem_shorter hz'))
          (CyclicBar.boundary_sub_d (B := Φ.wordCyclicBar) hu)
        rwa [add_sub_cancel_right, sub_sub_cancel] at h)
    obtain ⟨a, ha, hda, c, hc, hce⟩ := exists_singleD_eq_zero hu hdu
    refine ⟨⟨a, le_iSup Φ.lengthChains n ha⟩, lengthChains_le_shorterChains n.lt_succ_self ha,
      ?_, c, CyclicBar.le_shorter n.lt_succ_self hc, ?_⟩
    · show boundaryMap Φ.toAInfinityCategory a ∈ Φ.shorterChains n
      simpa [hda] using boundaryMap_sub_singleD ha
    · have h := sub_mem hz' (CyclicBar.boundary_sub_d (B := Φ.wordCyclicBar) hc)
      convert h using 1
      show u + z' - Φ.wordsMap a - _ = z' - (_ - Φ.wordD c)
      rw [hce]
      abel

end UnitalExtendedCalabiYau

end

end ChainFactorization
