/-
A morphism out of two members, beside a further member.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PairSelections

/-!
# Morphisms of pairs beside a member

A morphism from two marked surfaces to one is put before or after a further member that stays,
continuously. The result is determined by its two projections.

* `FactorizationHomology.Bridge.joinBefore`, `joinAfter`: the morphisms; their projections.
* `continuous_joinBefore`, `continuous_joinAfter`: continuity.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B C D : MarkedPointSurface.{w + 1}}

/-- The components of a morphism out of the first two of three members, beside the third. -/
def joinBeforeComponent (C : MarkedPointSurface.{w + 1}) (f : markedPair A B ⟶ markedOne D) :
    ∀ i : Fin 3, Fam.Component (markedTriple A B C).fam (markedPair D C).fam i
  | 0 => (f.1.1 (0 : Fin 2)).map id fun p => ⟨(0 : Fin 2), p.2⟩
  | 1 => (f.1.1 (1 : Fin 2)).map id fun p => ⟨(0 : Fin 2), p.2⟩
  | 2 => Sum.inr ⟨(1 : Fin 2), 𝟙 C⟩

theorem joinBeforeComponent_eq {f : markedPair A B ⟶ markedOne D} {i : Fin 3} {j : Fin 2}
    {g : (markedTriple A B C).fam.2 i ⟶ (markedPair D C).fam.2 j}
    (h : joinBeforeComponent C f i = Sum.inr ⟨j, g⟩) :
    (i = 2 ∧ j = 1) ∨ ∃ (i₀ : Fin 2) (g₀ : (markedPair A B).fam.2 i₀ ⟶ D),
      j = 0 ∧ i.val = i₀.val ∧ f.1.1 i₀ = Sum.inr ⟨(0 : Fin 1), g₀⟩ ∧
        HEq (range (MarkedPointSurface.forget.map g))
          (range (MarkedPointSurface.forget.map g₀)) := by
  revert g
  fin_cases i <;> intro g h
  · rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g₀⟩ <;>
      simp only [joinBeforeComponent, hc] at h
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq e
      exact Or.inr ⟨0, g₀, rfl, rfl, hc, HEq.rfl⟩
  · rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g₀⟩ <;>
      simp only [joinBeforeComponent, hc] at h
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq e
      exact Or.inr ⟨1, g₀, rfl, rfl, hc, HEq.rfl⟩
  · exact Or.inl ⟨rfl, (Sigma.mk.inj (Sum.inr.inj h)).1.symm⟩

/-- A morphism out of the first two of three members, beside the third. -/
def joinBefore (C : MarkedPointSurface.{w + 1}) (f : markedPair A B ⟶ markedOne D) :
    markedTriple A B C ⟶ markedPair D C :=
  ⟨⟨joinBeforeComponent C f, fun _ _ g _ => injective_markedForget_map g,
      fun i i' j g g' hne h h' => by
        rcases joinBeforeComponent_eq h with ⟨rfl, rfl⟩ | ⟨i₀, g₀, rfl, hi, he, hg⟩ <;>
          rcases joinBeforeComponent_eq h' with ⟨rfl, hj⟩ | ⟨i₁, g₁, hj, hi', he', hg'⟩
        · exact absurd rfl hne
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · have hij : i₀ ≠ i₁ := fun e => hne (Fin.ext
            (hi.trans ((congrArg Fin.val e).trans hi'.symm)))
          rw [eq_of_heq hg, eq_of_heq hg']
          exact f.1.2.2 i₀ i₁ _ g₀ g₁ hij he he'⟩,
    fun j q hq => by
      fin_cases j
      · obtain ⟨i, g, hi, hr⟩ := f.2 (0 : Fin 1) q hq
        fin_cases i
        · exact ⟨(0 : Fin 3), g, (congrArg (Sum.map id _) hi).trans rfl, hr⟩
        · exact ⟨(1 : Fin 3), g, (congrArg (Sum.map id _) hi).trans rfl, hr⟩
      · exact ⟨(2 : Fin 3), 𝟙 C, rfl, q, MarkedPointSurface.forget.map_id_apply C q⟩⟩

theorem joinBefore_inertTo_zero (C : MarkedPointSurface.{w + 1})
    (f : markedPair A B ⟶ markedOne D) :
    joinBefore C f ≫ inertTo (markedPair D C) (0 : Fin 2) = keepFirstTwo A B C ≫ f := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  change _ = Fam.compComponent ((keepFirstTwo A B C).1.1 i) f.1.1
  fin_cases i
  · change Fam.compComponent ((f.1.1 (0 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g⟩
    · exact (Fam.compComponent_inr_of_eq_inl _ hc).symm
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine (comp_member_self (Y := markedPair D C) (j := (0 : Fin 2)) g).trans ?_
      exact ((Fam.compComponent_inr_of_eq_inr (X := (markedTriple A B C).fam)
        (Y := (markedPair A B).fam) (Z := (markedOne D).fam) (i := (0 : Fin 3))
        (j := (0 : Fin 2)) (𝟙 A) hc).trans (congrArg (fun k => (Sum.inr ⟨(0 : Fin 1), k⟩ :
          Fam.Component (markedTriple A B C).fam (markedOne D).fam (0 : Fin 3)))
          (Category.id_comp g))).symm
  · change Fam.compComponent ((f.1.1 (1 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g⟩
    · exact (Fam.compComponent_inr_of_eq_inl _ hc).symm
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine (comp_member_self (Y := markedPair D C) (j := (0 : Fin 2)) g).trans ?_
      exact ((Fam.compComponent_inr_of_eq_inr (X := (markedTriple A B C).fam)
        (Y := (markedPair A B).fam) (Z := (markedOne D).fam) (i := (1 : Fin 3))
        (j := (1 : Fin 2)) (𝟙 B) hc).trans (congrArg (fun k => (Sum.inr ⟨(0 : Fin 1), k⟩ :
          Fam.Component (markedTriple A B C).fam (markedOne D).fam (1 : Fin 3)))
          (Category.id_comp g))).symm
  · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem joinBefore_inertTo_one (C : MarkedPointSurface.{w + 1})
    (f : markedPair A B ⟶ markedOne D) :
    joinBefore C f ≫ inertTo (markedPair D C) (1 : Fin 2) =
      inertTo (markedTriple A B C) (2 : Fin 3) := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  rw [inertTo_val]
  fin_cases i
  · change Fam.compComponent ((f.1.1 (0 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g⟩
    · rfl
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
  · change Fam.compComponent ((f.1.1 (1 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g⟩
    · rfl
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
  · exact comp_member_self _

/-- The morphism beside the third member depends continuously on the morphism. -/
theorem continuous_joinBefore (C : MarkedPointSurface.{w + 1}) :
    Continuous fun f : markedPair A B ⟶ markedOne D => joinBefore C f := by
  refine continuous_induced_rng.2 (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  have h : ∀ i₀ : Fin 2, Continuous fun f : markedPair A B ⟶ markedOne D => f.1.1 i₀ :=
    fun i₀ =>
    (continuous_apply i₀).comp (continuous_subtype_val.comp continuous_induced_dom)
  fin_cases i
  exacts [(continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk (i := (0 : Fin 2))
      (σ := fun j => A ⟶ (markedPair D C).fam.2 j))).comp (h 0),
    (continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk (i := (0 : Fin 2))
      (σ := fun j => B ⟶ (markedPair D C).fam.2 j))).comp (h 1),
    continuous_const]

/-! ### After a member -/

/-- The components of a morphism out of the last two of three members, beside the first. -/
def joinAfterComponent (A : MarkedPointSurface.{w + 1}) (f : markedPair B C ⟶ markedOne D) :
    ∀ i : Fin 3, Fam.Component (markedTriple A B C).fam (markedPair A D).fam i
  | 0 => Sum.inr ⟨(0 : Fin 2), 𝟙 A⟩
  | 1 => (f.1.1 (0 : Fin 2)).map id fun p => ⟨(1 : Fin 2), p.2⟩
  | 2 => (f.1.1 (1 : Fin 2)).map id fun p => ⟨(1 : Fin 2), p.2⟩

theorem joinAfterComponent_eq {f : markedPair B C ⟶ markedOne D} {i : Fin 3} {j : Fin 2}
    {g : (markedTriple A B C).fam.2 i ⟶ (markedPair A D).fam.2 j}
    (h : joinAfterComponent A f i = Sum.inr ⟨j, g⟩) :
    (i = 0 ∧ j = 0) ∨ ∃ (i₀ : Fin 2) (g₀ : (markedPair B C).fam.2 i₀ ⟶ D),
      j = 1 ∧ i.val = i₀.val + 1 ∧ f.1.1 i₀ = Sum.inr ⟨(0 : Fin 1), g₀⟩ ∧
        HEq (range (MarkedPointSurface.forget.map g))
          (range (MarkedPointSurface.forget.map g₀)) := by
  revert g
  fin_cases i <;> intro g h
  · exact Or.inl ⟨rfl, (Sigma.mk.inj (Sum.inr.inj h)).1.symm⟩
  · rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g₀⟩ <;>
      simp only [joinAfterComponent, hc] at h
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq e
      exact Or.inr ⟨0, g₀, rfl, rfl, hc, HEq.rfl⟩
  · rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g₀⟩ <;>
      simp only [joinAfterComponent, hc] at h
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq e
      exact Or.inr ⟨1, g₀, rfl, rfl, hc, HEq.rfl⟩

/-- A morphism out of the last two of three members, beside the first. -/
def joinAfter (A : MarkedPointSurface.{w + 1}) (f : markedPair B C ⟶ markedOne D) :
    markedTriple A B C ⟶ markedPair A D :=
  ⟨⟨joinAfterComponent A f, fun _ _ g _ => injective_markedForget_map g,
      fun i i' j g g' hne h h' => by
        rcases joinAfterComponent_eq h with ⟨rfl, rfl⟩ | ⟨i₀, g₀, rfl, hi, he, hg⟩ <;>
          rcases joinAfterComponent_eq h' with ⟨rfl, hj⟩ | ⟨i₁, g₁, hj, hi', he', hg'⟩
        · exact absurd rfl hne
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · have hij : i₀ ≠ i₁ := fun e => hne (Fin.ext
            (hi.trans ((congrArg (fun k : Fin 2 => k.val + 1) e).trans hi'.symm)))
          rw [eq_of_heq hg, eq_of_heq hg']
          exact f.1.2.2 i₀ i₁ _ g₀ g₁ hij he he'⟩,
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 3), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩
      · obtain ⟨i, g, hi, hr⟩ := f.2 (0 : Fin 1) q hq
        fin_cases i
        · exact ⟨(1 : Fin 3), g, (congrArg (Sum.map id _) hi).trans rfl, hr⟩
        · exact ⟨(2 : Fin 3), g, (congrArg (Sum.map id _) hi).trans rfl, hr⟩⟩

theorem joinAfter_inertTo_zero (A : MarkedPointSurface.{w + 1})
    (f : markedPair B C ⟶ markedOne D) :
    joinAfter A f ≫ inertTo (markedPair A D) (0 : Fin 2) =
      inertTo (markedTriple A B C) (0 : Fin 3) := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  rw [inertTo_val]
  fin_cases i
  · exact comp_member_self _
  · change Fam.compComponent ((f.1.1 (0 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g⟩
    · rfl
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
  · change Fam.compComponent ((f.1.1 (1 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g⟩
    · rfl
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem joinAfter_inertTo_one (A : MarkedPointSurface.{w + 1})
    (f : markedPair B C ⟶ markedOne D) :
    joinAfter A f ≫ inertTo (markedPair A D) (1 : Fin 2) = keepLastTwo A B C ≫ f := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  change _ = Fam.compComponent ((keepLastTwo A B C).1.1 i) f.1.1
  fin_cases i
  · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
  · change Fam.compComponent ((f.1.1 (0 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (0 : Fin 2) with c | ⟨l, g⟩
    · exact (Fam.compComponent_inr_of_eq_inl _ hc).symm
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine (comp_member_self (Y := markedPair A D) (j := (1 : Fin 2)) g).trans ?_
      exact ((Fam.compComponent_inr_of_eq_inr (X := (markedTriple A B C).fam)
        (Y := (markedPair B C).fam) (Z := (markedOne D).fam) (i := (1 : Fin 3))
        (j := (0 : Fin 2)) (𝟙 B) hc).trans (congrArg (fun k => (Sum.inr ⟨(0 : Fin 1), k⟩ :
          Fam.Component (markedTriple A B C).fam (markedOne D).fam (1 : Fin 3)))
          (Category.id_comp g))).symm
  · change Fam.compComponent ((f.1.1 (1 : Fin 2)).map id _) _ = _
    rcases hc : f.1.1 (1 : Fin 2) with c | ⟨l, g⟩
    · exact (Fam.compComponent_inr_of_eq_inl _ hc).symm
    · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine (comp_member_self (Y := markedPair A D) (j := (1 : Fin 2)) g).trans ?_
      exact ((Fam.compComponent_inr_of_eq_inr (X := (markedTriple A B C).fam)
        (Y := (markedPair B C).fam) (Z := (markedOne D).fam) (i := (2 : Fin 3))
        (j := (1 : Fin 2)) (𝟙 C) hc).trans (congrArg (fun k => (Sum.inr ⟨(0 : Fin 1), k⟩ :
          Fam.Component (markedTriple A B C).fam (markedOne D).fam (2 : Fin 3)))
          (Category.id_comp g))).symm

/-- The morphism beside the first member depends continuously on the morphism. -/
theorem continuous_joinAfter (A : MarkedPointSurface.{w + 1}) :
    Continuous fun f : markedPair B C ⟶ markedOne D => joinAfter A f := by
  refine continuous_induced_rng.2 (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  have h : ∀ i₀ : Fin 2, Continuous fun f : markedPair B C ⟶ markedOne D => f.1.1 i₀ :=
    fun i₀ =>
    (continuous_apply i₀).comp (continuous_subtype_val.comp continuous_induced_dom)
  fin_cases i
  exacts [continuous_const,
    (continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk (i := (1 : Fin 2))
      (σ := fun j => B ⟶ (markedPair A D).fam.2 j))).comp (h 0),
    (continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk (i := (1 : Fin 2))
      (σ := fun j => C ⟶ (markedPair A D).fam.2 j))).comp (h 1)]

end FactorizationHomology.Bridge

end
