import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# Parts of a weak equivalence with a given label

Let a space be labelled by a set, constantly on components. A weak equivalence to it restricts to a
weak equivalence of the parts with a given label, each part being a retract of its space as soon as
it has a point.

## Main results

* `Canon.IsWeakEquivalence.of_label`
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Canon

variable {T : Type} {A B A' B' : SSet.{0}}

/-- A part with a given label and a point is a retract. -/
theorem exists_retraction_of_label (q : B ⟶ discreteSSet T) (t : T) (j : B' ⟶ B)
    (hj : ∀ l, Function.Injective (j.app l) ∧ Set.range (j.app l) = {x | (q.app l x : T) = t})
    (b₀ : B' _⦋0⦌) :
    ∃ r : B ⟶ B', j ≫ r = 𝟙 B' ∧ ∀ l x, (q.app l x : T) ≠ t →
      r.app l x = B'.map (SimplexCategory.const l.unop ⦋0⦌ 0).op b₀ := by
  classical
  let c : ∀ l, B.obj l → B'.obj l := fun l x =>
    if h : (q.app l x : T) = t then ((hj l).2.superset h).choose
    else B'.map (SimplexCategory.const l.unop ⦋0⦌ 0).op b₀
  have hpos : ∀ l y, c l (j.app l y) = y := fun l y => by
    have h : (q.app l (j.app l y) : T) = t := (hj l).2.subset ⟨y, rfl⟩
    simp only [c, dif_pos h]
    exact (hj l).1 ((hj l).2.superset h).choose_spec
  refine ⟨{ app := fun l => ↾c l, naturality := fun l l' g => ConcreteCategory.hom_ext _ _ fun x => ?_ },
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ (hpos l), fun l x h => dif_neg h⟩
  have hq : (q.app l' (B.map g x) : T) = q.app l x := NatTrans.naturality_apply q g x
  by_cases h : (q.app l x : T) = t
  · obtain ⟨y, rfl⟩ := (hj l).2.superset h
    show c l' (B.map g (j.app l y)) = B'.map g (c l (j.app l y))
    rw [← NatTrans.naturality_apply, hpos, hpos]
  · show c l' (B.map g x) = B'.map g (c l x)
    simp only [c, dif_neg h, dif_neg (hq ▸ h : ¬ (q.app l' (B.map g x) : T) = t)]
    rw [← B'.map_comp_apply]
    exact congrArg (fun k => B'.map k b₀)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- **Parts of weak equivalences.** Let `f` be a weak equivalence to a labelled space, `i` and `j`
the parts with label `t` of source and target, and `g` a weak equivalence to the first part. A map
to the second part which in the whole target is homotopic to `g` followed by `f` is a weak
equivalence. -/
theorem IsWeakEquivalence.of_label (q : B ⟶ discreteSSet T) (t : T) {f : A ⟶ B}
    (hf : IsWeakEquivalence f) (i : A' ⟶ A) (j : B' ⟶ B)
    (hi : ∀ l, Function.Injective (i.app l) ∧
      Set.range (i.app l) = {x | (q.app l (f.app l x) : T) = t})
    (hj : ∀ l, Function.Injective (j.app l) ∧ Set.range (j.app l) = {x | (q.app l x : T) = t})
    {A'' : SSet.{0}} {g : A'' ⟶ A'} (hg : IsWeakEquivalence g) (u : A'' ⟶ B')
    (hu : IsHomotopic (u ≫ j) (g ≫ i ≫ f)) : IsWeakEquivalence u := by
  rcases isEmpty_or_nonempty (B' _⦋0⦌) with hB | ⟨⟨b₀⟩⟩
  · have hB' : ∀ l, IsEmpty (B'.obj l) := fun l =>
      ⟨fun y => hB.false (B'.map (SimplexCategory.const ⦋0⦌ l.unop 0).op y)⟩
    have : ∀ l, IsIso (u.app l) := fun l => (isIso_iff_bijective _).2
      ⟨fun a _ _ => ((hB' l).false (u.app l a)).elim, fun b => ((hB' l).false b).elim⟩
    have := NatIso.isIso_of_isIso_app u
    exact .of_isIso u
  -- the part of the source has a point
  obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk (j.app _ b₀))
  obtain ⟨a, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have ha : (q.app _ (f.app _ a) : T) = t := by
    refine (eq_of_π₀_mk_eq (T := T) ?_).trans ((hj _).2.subset ⟨b₀, rfl⟩)
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk q (j.app _ b₀), hc]
  obtain ⟨a₀, -⟩ := (hi _).2.superset ha
  have hmem : ∀ (l) (a : A'.obj l), ∃ b, j.app l b = f.app l (i.app l a) := fun l a =>
    (hj l).2.superset ((hi l).2.subset ⟨a, rfl⟩ : (q.app l (f.app l (i.app l a)) : T) = t)
  choose c hc using hmem
  let f' : A' ⟶ B' :=
    { app := fun l => ↾c l
      naturality := fun l l' φ => ConcreteCategory.hom_ext _ _ fun a => (hj l').1 <| by
        show j.app l' (c l' (A'.map φ a)) = j.app l' (B'.map φ (c l a))
        rw [hc, NatTrans.naturality_apply i, NatTrans.naturality_apply f,
          NatTrans.naturality_apply j, hc] }
  have hf' : f' ≫ j = i ≫ f := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a => hc l a
  obtain ⟨rA, hrA, hrA'⟩ := exists_retraction_of_label (f ≫ q) t i hi a₀
  obtain ⟨rB, hrB, hrB'⟩ := exists_retraction_of_label q t j hj (f'.app _ a₀)
  have wr : rA ≫ f' = f ≫ rB := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => by
    show f'.app l (rA.app l x) = rB.app l (f.app l x)
    by_cases h : (q.app l (f.app l x) : T) = t
    · obtain ⟨a, rfl⟩ := (hi l).2.superset h
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hrA l) a
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hf' l) a
      have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hrB l) (f'.app l a)
      exact (congrArg (f'.app l) e₁).trans (e₃.symm.trans (congrArg (rB.app l) e₂))
    · rw [hrA' l x h, hrB' l _ h, NatTrans.naturality_apply]
  have hWE : IsWeakEquivalence f' :=
    IsWeakEquivalence.of_weakRetract (hrA.symm ▸ .of_isIso (𝟙 A')) (hrB.symm ▸ .of_isIso (𝟙 B'))
      hf'.symm wr hf
  refine (hg.comp hWE).congr_isHomotopic ?_
  have h := (hu.postcomp rB).symm
  simp only [Category.assoc, hrB, Category.comp_id] at h
  rwa [← reassoc_of% hf', hrB, Category.comp_id] at h

end Canon

end
