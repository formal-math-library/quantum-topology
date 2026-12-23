import Canon.Lemmas.DerivedGeometry.SmoothDescent.LabelledBaseChange
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# Tuples split along a partition of their positions

When two maps of labelled indices into `l` together hit every position of `l` once, the tuples
with the labels of `l` are the pairs of tuples with the labels of the two sources over one image.

## Main results

* `DerivedGeometry.isIso_labelledTuples_map`: one map hits every position.
* `DerivedGeometry.exists_isIso_labelledPart_split`: two maps share them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {U K : SSet.{u}} {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {Λ : Type u}
  {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)
  (f : U ⟶ K)

/-- A map of indices that is a bijection of positions gives an isomorphism of labelled tuples. -/
theorem isIso_labelledTuples_map {j l : LabelledIndex e Λ} (g : j ⟶ l)
    (hg : Function.Bijective (e.map g.1).toOrderHom) :
    IsIso ((labelledTuples e f c hc).map g.op) := by
  let s := (Equiv.ofBijective _ hg).symm
  have hs : ∀ a, (e.map g.1).toOrderHom (s a) = a := (Equiv.ofBijective _ hg).apply_symm_apply
  have hs' : ∀ b, s ((e.map g.1).toOrderHom b) = b := (Equiv.ofBijective _ hg).symm_apply_apply
  have : ∀ n, IsIso (((labelledTuples e f c hc).map g.op).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun p p' h => ?_, fun p => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · refine Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun q => q.1.1.1) h) (funext fun a => ?_)))
    exact (congrArg p.1.1.2 (hs a).symm).trans ((congrArg (fun q => q.1.1.2 (s a)) h).trans
      (congrArg p'.1.1.2 (hs a)))
  · refine ⟨⟨⟨(p.1.1.1, fun a => p.1.1.2 (s a)), fun a => p.1.2 (s a)⟩,
      fun a => (p.2 (s a)).trans ((g.2 (s a)).symm.trans (congrArg l.label (hs a)))⟩,
      Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun b => congrArg p.1.1.2 (hs' b))))⟩

open Limits in
/-- **The tuples of a partition.** -/
theorem exists_isIso_labelledPart_split {j k l : LabelledIndex e Λ} (g : j ⟶ l) (h : k ⟶ l)
    (hgh : Function.Bijective (Sum.elim (e.map g.1).toOrderHom (e.map h.1).toOrderHom)) :
    ∃ M : (labelledPart e f c hc l : SSet.{u}) ⟶
        pullback (labelledPartImage hc f k) (labelledPartImage hc f j),
      IsIso M ∧ M ≫ pullback.snd _ _ = (labelledTuples e f c hc).map g.op ∧
        M ≫ pullback.fst _ _ = (labelledTuples e f c hc).map h.op := by
  let M : (labelledPart e f c hc l : SSet.{u}) ⟶
      pullback (labelledPartImage hc f k) (labelledPartImage hc f j) :=
    pullback.lift ((labelledTuples e f c hc).map h.op) ((labelledTuples e f c hc).map g.op) rfl
  have hfst : M ≫ pullback.fst _ _ = (labelledTuples e f c hc).map h.op := pullback.lift_fst _ _ _
  have hsnd : M ≫ pullback.snd _ _ = (labelledTuples e f c hc).map g.op := pullback.lift_snd _ _ _
  let s := (Equiv.ofBijective _ hgh).symm
  have hs : ∀ a, Sum.elim (e.map g.1).toOrderHom (e.map h.1).toOrderHom (s a) = a :=
    (Equiv.ofBijective _ hgh).apply_symm_apply
  have hsg : ∀ b, s ((e.map g.1).toOrderHom b) = Sum.inl b := fun b =>
    (Equiv.ofBijective _ hgh).symm_apply_apply (Sum.inl b)
  have hsh : ∀ b, s ((e.map h.1).toOrderHom b) = Sum.inr b := fun b =>
    (Equiv.ofBijective _ hgh).symm_apply_apply (Sum.inr b)
  refine ⟨M, ?_, hsnd, hfst⟩
  have : ∀ n, IsIso (M.app n) := fun n => (isIso_iff_bijective _).2 ⟨fun p p' hp => ?_, fun w => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app hfst n) p).symm.trans
      ((congrArg ((pullback.fst _ _ : pullback _ (labelledPartImage hc f j) ⟶ _).app n) hp).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfst n) p'))
    have h₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd n) p).symm.trans
      ((congrArg ((pullback.snd (labelledPartImage hc f k) _).app n) hp).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd n) p'))
    refine Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun q => q.1.1.1) h₁) (funext fun a => ?_)))
    rw [← hs a]
    cases s a with
    | inl b => exact congrArg (fun q => q.1.1.2 b) h₂
    | inr b => exact congrArg (fun q => q.1.1.2 b) h₁
  · let x := (pullback.fst (labelledPartImage hc f k) (labelledPartImage hc f j)).app n w
    let y := (pullback.snd (labelledPartImage hc f k) (labelledPartImage hc f j)).app n w
    have hxy : x.1.1.1 = y.1.1.1 := by
      have h₀ : (labelledPartImage hc f k).app n x = (labelledPartImage hc f j).app n y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := labelledPartImage hc f k) (g := labelledPartImage hc f j)) n) w
      exact h₀
    let t : Fin ((e.obj l.obj).len + 1) → U.obj n := fun a => Sum.elim y.1.1.2 x.1.1.2 (s a)
    have ht : ∀ a, f.app n (t a) = y.1.1.1 ∧ c n (t a) = l.label a := fun a => by
      refine Eq.mp (congrArg (fun a' => f.app n (t a) = y.1.1.1 ∧ c n (t a) = l.label a') (hs a)) ?_
      simp only [t]
      cases s a with
      | inl b => exact ⟨y.1.2 b, (y.2 b).trans (g.2 b).symm⟩
      | inr b => exact ⟨(x.1.2 b).trans hxy, (x.2 b).trans (h.2 b).symm⟩
    refine ⟨⟨⟨(y.1.1.1, t), fun a => (ht a).1⟩, fun a => (ht a).2⟩, ?_⟩
    refine InfinityCat.pullback_app_ext (n := n.unop.len) ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hfst n) _).trans ?_
      exact Subtype.ext (Subtype.ext (Prod.ext hxy.symm
        (funext fun b => congrArg (Sum.elim y.1.1.2 x.1.1.2) (hsh b))))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd n) _).trans ?_
      exact Subtype.ext (Subtype.ext (Prod.ext rfl
        (funext fun b => congrArg (Sum.elim y.1.1.2 x.1.1.2) (hsg b))))

end DerivedGeometry
