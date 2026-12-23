import Canon.Lemmas.Blob.CyclicNerve
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Linearised loops of a linear category

For a linear category the morphisms of a loop enter a monotone pull-back multilinearly, so the
loops linearise to a simplicial module: the sum over the objects on the loop of the tensor product
of the morphism spaces, here indexed by `Option (Fin n)` with `none` for the closing morphism.

## Main results

* `Blob.CyclicBar.pullLin_ι`: the linear pull-back extends the pull-back of loops.
* `Blob.CyclicBar.faceData`: the simplicial identities on the linearised loops.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

namespace Blob.CyclicBar

universe v u

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The morphism spaces of a loop on given objects; `none` is the closing one. -/
def Slot {n : ℕ} (u : Fin (n + 1) → C) : Option (Fin n) → Type v
  | none => u (Fin.last n) ⟶ u 0
  | some r => u r.castSucc ⟶ u r.succ

instance {n : ℕ} (u : Fin (n + 1) → C) : ∀ o, AddCommGroup (Slot u o)
  | none => inferInstanceAs (AddCommGroup (u (Fin.last n) ⟶ u 0))
  | some r => inferInstanceAs (AddCommGroup (u r.castSucc ⟶ u r.succ))

instance {n : ℕ} (u : Fin (n + 1) → C) : ∀ o, Module k (Slot u o)
  | none => inferInstanceAs (Module k (u (Fin.last n) ⟶ u 0))
  | some r => inferInstanceAs (Module k (u r.castSucc ⟶ u r.succ))

variable (C) in
/-- The linearised loops. -/
abbrev Bar (n : ℕ) := ⨁ u : Fin (n + 1) → C, ⨂[k] o : Option (Fin n), Slot u o

/-- The loop of a family of morphisms. -/
noncomputable def toLoop {n : ℕ} (u : Fin (n + 1) → C) (f : ∀ o, Slot u o) : Loop C n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc u fun r => f (some r), f none⟩

/-- The morphisms of a loop. -/
def ofLoop {n : ℕ} (x : Loop C n) : ∀ o, Slot x.chain.obj o
  | none => x.back
  | some r => x.chain.map' r (r + 1)

omit [Preadditive C] in
theorem ofLoop_toLoop {n : ℕ} (u : Fin (n + 1) → C) (f : ∀ o, Slot u o) :
    ofLoop (toLoop u f) = f := by
  funext o
  cases o with
  | none => rfl
  | some r => exact ComposableArrows.mkOfObjOfMapSucc_map_succ u (fun r => f (some r)) r r.isLt

omit [Preadditive C] in
theorem toLoop_ofLoop {n : ℕ} (x : Loop C n) : toLoop x.chain.obj (ofLoop x) = x := by
  obtain ⟨c, b⟩ := x
  have h : ComposableArrows.mkOfObjOfMapSucc c.obj (fun r => c.map' r (r + 1)) = c :=
    ComposableArrows.ext (fun _ => rfl) fun i hi => by
      rw [ComposableArrows.mkOfObjOfMapSucc_map_succ c.obj
        (fun r : Fin n => c.map' r (r + 1)) i hi]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have key : ∀ (c' : ComposableArrows C n) (b' : c'.obj (Fin.last n) ⟶ c'.obj 0), c' = c →
      HEq b' b → Loop.mk c' b' = Loop.mk c b := by
    rintro c' b' rfl hb
    rw [eq_of_heq hb]
  exact key _ _ h HEq.rfl

open Classical in
/-- A loop as an element of the linearisation. -/
noncomputable def ι {n : ℕ} (x : Loop C n) : Bar k C n :=
  DirectSum.lof k _ (fun u => ⨂[k] o, Slot u o) x.chain.obj (PiTensorProduct.tprod k (ofLoop x))

theorem span_range_ι (n : ℕ) : Submodule.span k (Set.range (ι k (C := C) (n := n))) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | of u t =>
    rw [← DirectSum.lof_eq_of k]
    have ht : t ∈ Submodule.span k (Set.range (PiTensorProduct.tprod k (s := Slot u))) := by
      rw [PiTensorProduct.span_tprod_eq_top]
      trivial
    have := Submodule.apply_mem_span_image_of_mem_span
      (DirectSum.lof k _ (fun u => ⨂[k] o, Slot u o) u) ht
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨toLoop u f, ?_⟩
    rw [ι, ofLoop_toLoop]
    rfl

section Chain

variable {n : ℕ} (u : Fin (n + 1) → C)

/-- The composite of consecutive morphisms from `p` to `q`. -/
noncomputable def span (e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) {p q : Fin (n + 1)} (h : p ≤ q) :
    u p ⟶ u q :=
  (ComposableArrows.mkOfObjOfMapSucc u e).map (homOfLE h)

omit [Preadditive C] in
theorem span_comp (e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) {p q r : Fin (n + 1)} (h : p ≤ q)
    (h' : q ≤ r) : span u e h ≫ span u e h' = span u e (h.trans h') :=
  ((ComposableArrows.mkOfObjOfMapSucc u e).map_comp _ _).symm

omit [Preadditive C] in
theorem span_self (e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) (p : Fin (n + 1)) :
    span u e (le_refl p) = 𝟙 _ :=
  (ComposableArrows.mkOfObjOfMapSucc u e).map_id p

omit [Preadditive C] in
theorem span_succ (e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) (r : Fin n) :
    span u e (Fin.castSucc_lt_succ (i := r)).le = e r :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ u e r r.isLt

omit [Preadditive C] in
theorem span_congr (e e' : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) {p q : Fin (n + 1)} (h : p ≤ q)
    (he : ∀ r : Fin n, p ≤ r.castSucc → r.succ ≤ q → e r = e' r) :
    span u e h = span u e' h := by
  induction q using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le p)
    rw [span_self, span_self]
  | succ q ih =>
    rcases eq_or_lt_of_le h with rfl | h'
    · rw [span_self, span_self]
    · have h'' : p ≤ q.castSucc := Fin.le_castSucc_iff.2 h'
      rw [← span_comp u e h'' Fin.castSucc_lt_succ.le, ← span_comp u e' h'' Fin.castSucc_lt_succ.le,
        span_succ, span_succ, ih h'' fun r hr hr' => he r hr (hr'.trans Fin.castSucc_lt_succ.le),
        he q h'' le_rfl]

omit [Preadditive C] in
theorem span_update (e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ) (r : Fin n)
    (x : u r.castSucc ⟶ u r.succ) {p q : Fin (n + 1)} (hp : p ≤ r.castSucc) (hq : r.succ ≤ q) :
    span u (Function.update e r x) ((hp.trans Fin.castSucc_lt_succ.le).trans hq) =
      span u e hp ≫ x ≫ span u e hq := by
  rw [← span_comp u _ (hp.trans Fin.castSucc_lt_succ.le) hq,
    ← span_comp u _ hp Fin.castSucc_lt_succ.le, span_succ, Function.update_self, Category.assoc]
  congr 1
  · exact span_congr u _ _ hp fun s _ hs =>
      Function.update_of_ne (Fin.castSucc_lt_castSucc_iff.1
        (Fin.castSucc_lt_succ.trans_le hs)).ne _ _
  · congr 1
    exact span_congr u _ _ hq fun s hs _ =>
      Function.update_of_ne (Fin.castSucc_lt_castSucc_iff.1
        (Fin.castSucc_lt_succ.trans_le hs)).ne' _ _

end Chain

section Pull

variable {n m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (u : Fin (n + 1) → C)

/-- The morphisms of the pull-back. -/
noncomputable def pullSlots (f : ∀ o, Slot u o) : ∀ o', Slot (u ∘ θ) o'
  | none => span u (fun r => f (some r)) (Fin.le_last (θ (Fin.last m))) ≫ (f none :) ≫
      span u (fun r => f (some r)) (Fin.zero_le (θ 0))
  | some _ => span u (fun r => f (some r)) (θ.monotone Fin.castSucc_lt_succ.le)

open Classical in
theorem tprod_pullSlots (f : ∀ o, Slot u o) :
    ι k (Loop.pull θ (toLoop u f)) =
      DirectSum.lof k _ (fun u => ⨂[k] o, Slot u o) (u ∘ θ)
        (PiTensorProduct.tprod k (pullSlots θ u f)) := by
  refine congrArg (fun g => DirectSum.lof k _ (fun u => ⨂[k] o, Slot u o) (u ∘ θ)
    (PiTensorProduct.tprod k g)) (funext fun o => ?_)
  cases o with
  | none => rfl
  | some s => rfl

open Classical in
/-- Changing one morphism changes one factor of the pull-back, linearly. -/
theorem exists_pullSlots_update (f : ∀ o, Slot u o) (o : Option (Fin n)) :
    ∃ (o' : Option (Fin m)) (L : Slot u o →ₗ[k] Slot (u ∘ θ) o'),
      ∀ x, pullSlots θ u (Function.update f o x) =
        Function.update (pullSlots θ u f) o' (L x) := by
  let e : ∀ r : Fin n, u r.castSucc ⟶ u r.succ := fun r => f (some r)
  cases o with
  | none =>
    refine ⟨none, ((Linear.rightComp k _ (span u e (Fin.zero_le (θ 0)))).comp LinearMap.id
      |> fun R => (Linear.leftComp k _ (span u e (Fin.le_last (θ (Fin.last m))))).comp R),
      fun x => funext fun o' => ?_⟩
    have he : ∀ r, Function.update f none x (some r) = e r := fun r =>
      Function.update_of_ne (by simp) _ _
    cases o' with
    | none =>
      simp only [pullSlots, he, Function.update_self]
      rfl
    | some s =>
      simp only [pullSlots, he, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      rfl
  | some r =>
    have he : ∀ x, (fun s => Function.update f (some r) x (some s)) = Function.update e r x :=
      fun x => funext fun s => by
        by_cases h : s = r
        · subst h
          exact (Function.update_self ..).trans (Function.update_self (β := fun r : Fin n =>
            u r.castSucc ⟶ u r.succ) ..).symm
        · exact (Function.update_of_ne (by simpa using h) _ _).trans
            (Function.update_of_ne (β := fun r : Fin n => u r.castSucc ⟶ u r.succ) h _ e).symm
    have hn : ∀ x, Function.update f (some r) x none = f none := fun x =>
      Function.update_of_ne (by simp) _ _
    have hdisj : ∀ x {p q : Fin (n + 1)} (h : p ≤ q), r.succ ≤ p ∨ q ≤ r.castSucc →
        span u (Function.update e r x) h = span u e h := fun x p q h hr =>
      span_congr u _ _ h fun s hs hs' => Function.update_of_ne (by
        rintro rfl
        rcases hr with hr | hr
        · exact (Fin.castSucc_lt_succ.trans_le (hr.trans hs)).false
        · exact (Fin.castSucc_lt_succ.trans_le (hs'.trans hr)).false) _ _
    by_cases h0 : r.succ ≤ θ 0
    · refine ⟨none, (Linear.leftComp k _ (span u e (Fin.le_last (θ (Fin.last m))))).comp
        ((Linear.leftComp k _ (f none :)).comp ((Linear.leftComp k _
          (span u e (Fin.zero_le r.castSucc))).comp (Linear.rightComp k _ (span u e h0)))),
        fun x => funext fun o' => ?_⟩
      cases o' with
      | none =>
        simp only [pullSlots, he, hn, Function.update_self]
        rw [hdisj x (Fin.le_last (θ (Fin.last m))) (Or.inl (h0.trans (θ.monotone (Fin.zero_le _)))),
          span_update u e r x (Fin.zero_le _) h0]
        rfl
      | some s =>
        simp only [pullSlots, he, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
        exact hdisj x _ (Or.inl (h0.trans (θ.monotone (Fin.zero_le _))))
    by_cases hl : θ (Fin.last m) ≤ r.castSucc
    · refine ⟨none, (Linear.leftComp k _ (span u e hl)).comp ((Linear.rightComp k _
        (span u e (Fin.le_last r.succ) ≫ (f none :) ≫ span u e (Fin.zero_le (θ 0))))),
        fun x => funext fun o' => ?_⟩
      cases o' with
      | none =>
        simp only [pullSlots, he, hn, Function.update_self]
        rw [hdisj x (Fin.zero_le (θ 0)) (Or.inr ((θ.monotone (Fin.zero_le _)).trans hl)),
          span_update u e r x hl (Fin.le_last r.succ)]
        exact (Category.assoc _ _ _).trans (congrArg (span u e hl ≫ ·) (Category.assoc _ _ _))
      | some s =>
        simp only [pullSlots, he, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
        exact hdisj x _ (Or.inr ((θ.monotone (Fin.le_last _)).trans hl))
    obtain ⟨s, hs, hs'⟩ : ∃ s : Fin m, θ s.castSucc ≤ r.castSucc ∧ r.succ ≤ θ s.succ := by
      by_contra hc
      push Not at hc
      have : ∀ i : Fin (m + 1), θ i ≤ r.castSucc := by
        intro i
        induction i using Fin.induction with
        | zero => exact Fin.le_castSucc_iff.2 (not_le.1 h0)
        | succ i ih => exact Fin.le_castSucc_iff.2 (hc i ih)
      exact hl (this _)
    refine ⟨some s, (Linear.leftComp k _ (span u e hs)).comp (Linear.rightComp k _ (span u e hs')),
      fun x => funext fun o' => ?_⟩
    cases o' with
    | none =>
      simp only [pullSlots, he, hn, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      rw [hdisj x (Fin.le_last (θ (Fin.last m)))
          (Or.inl (hs'.trans (θ.monotone (Fin.le_last _)))),
        hdisj x (Fin.zero_le (θ 0)) (Or.inr ((θ.monotone (Fin.zero_le _)).trans hs))]
    | some t =>
      by_cases ht : t = s
      · subst ht
        simp only [pullSlots, he, Function.update_self]
        rw [span_update u e r x hs hs']
        rfl
      · rw [Function.update_of_ne (by simpa using ht)]
        simp only [pullSlots, he]
        refine hdisj x _ ?_
        rcases lt_or_gt_of_ne ht with ht | ht
        · exact Or.inr ((θ.monotone (Fin.succ_le_castSucc_iff.2 ht)).trans hs)
        · exact Or.inl (hs'.trans (θ.monotone (Fin.succ_le_castSucc_iff.2 ht)))

open Classical in
/-- The pull-back as a multilinear map. -/
noncomputable def pullMulti : MultilinearMap k (Slot u) (Bar k C m) where
  toFun f := ι k (Loop.pull θ (toLoop u f))
  map_update_add' := fun {inst} f o x y => by
    obtain ⟨o', L, hL⟩ := exists_pullSlots_update k θ u f o
    have hL' : ∀ x, pullSlots θ u (Function.update f o x) =
        Function.update (pullSlots θ u f) o' (L x) := fun x => by convert hL x
    simp only [tprod_pullSlots, hL', map_add, MultilinearMap.map_update_add]
  map_update_smul' := fun {inst} f o c x => by
    obtain ⟨o', L, hL⟩ := exists_pullSlots_update k θ u f o
    have hL' : ∀ x, pullSlots θ u (Function.update f o x) =
        Function.update (pullSlots θ u f) o' (L x) := fun x => by convert hL x
    simp only [tprod_pullSlots, hL', map_smul, MultilinearMap.map_update_smul]

open Classical in
/-- The linear pull-back along a monotone map. -/
noncomputable def pullLin : Bar k C n →ₗ[k] Bar k C m :=
  DirectSum.toModule k _ _ fun u => PiTensorProduct.lift (pullMulti k θ u)

/-- The linear pull-back extends the pull-back of loops. -/
theorem pullLin_ι (x : Loop C n) : pullLin k θ (ι k x) = ι k (Loop.pull θ x) := by
  classical
  rw [pullLin, ι, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
  exact congrArg (fun y => ι k (Loop.pull θ y)) (toLoop_ofLoop x)

end Pull

variable (C) in
/-- The simplicial identities on the linearised loops. -/
noncomputable def faceData : StrictChains.FaceData k (Bar k C) :=
  Loop.faceData (fun _ => ι k) (span_range_ι k)
    (fun _ i => pullLin k (Loop.conjRev (SimplexCategory.δ i).toOrderHom))
    (fun _ _ _ => pullLin_ι k _ _)
    (fun _ i => pullLin k (Loop.conjRev (SimplexCategory.σ i).toOrderHom))
    fun _ _ _ => pullLin_ι k _ _

end Blob.CyclicBar
