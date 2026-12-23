import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.TopCell

/-!
# Induction over the cells of a semifree module on finitely many generators

A semifree module with a cell on top is isomorphic to the cone of the map that attaches the cell.
So a property that holds for the modules without generators and for those on one generator and
passes to cones and to retracts holds for every semifree module on finitely many generators.

## Main results

* `DerivedGeometry.SemifreeModule.TopCell.exists_retract_cone`: the cone of the attaching map.
* `DerivedGeometry.SemifreeModule.exists_topCell`: a cell on top exists.
* `DerivedGeometry.SemifreeModule.finiteCells_induction`: the induction.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

namespace TopCell

variable {M' M : SemifreeModule A.obj} (T : TopCell M' M)

/-- **A module with a cell on top is the cone of the attaching map.** -/
theorem exists_retract_cone :
    ∃ (f : (free A.obj fun _ : PUnit.{u + 1} => M.degree T.cell - 1).toDGModule ⟶ M'.toDGModule)
      (s : M.toDGModule ⟶ (cone f).toDGModule) (r : (cone f).toDGModule ⟶ M.toDGModule),
      s ≫ r = 𝟙 _ := by
  classical
  let P := free A.obj fun _ : PUnit.{u + 1} => M.degree T.cell - 1
  let f : P.toDGModule ⟶ M'.toDGModule := P.lift (fun _ => T.boundary) (fun _ => T.cellCycle.2.1)
    (fun _ => (T.cellCycle.2.2 :).trans (map_zero _).symm)
  have hf : ∀ i, genValue f i = T.boundary := fun i => P.lift_gen _ _ _ i
  let g : M'.basis ⊕ P.basis → M.basis := Sum.elim T.incl fun _ => T.cell
  have hinr : ∀ i, coneDifferential f (Sum.inr i) = Finsupp.mapDomain Sum.inl T.boundary :=
    fun i => by
      rw [coneDifferential, Sum.elim_inr, hf, show P.differential i = 0 from rfl, map_zero,
        sub_zero]
  have hcomp : ∀ y : M'.basis →₀ A.obj.carrier,
      Finsupp.mapDomain g (Finsupp.mapDomain (Sum.inl (β := P.basis)) y) =
        Finsupp.mapDomain T.incl y := fun y =>
    (Finsupp.mapDomain_comp (v := y)).symm
  have hg : ∀ p, M.differential (g p) = Finsupp.mapDomain g ((cone f).differential p) := by
    rintro (l | i)
    · refine (T.differential_incl l).trans ((hcomp _).symm.trans ?_)
      rfl
    · refine T.mapDomain_boundary.symm.trans ((hcomp _).symm.trans ?_)
      exact congrArg (Finsupp.mapDomain g) (hinr i).symm
  let h : M.basis → M'.basis ⊕ P.basis := fun b =>
    if e : b = T.cell then Sum.inr PUnit.unit else Sum.inl ((T.range_incl b).2 e).choose
  have hh : ∀ b, g (h b) = b := fun b => by
    by_cases e : b = T.cell
    · simp only [h, dif_pos e]
      exact e.symm
    · simp only [h, dif_neg e]
      exact ((T.range_incl b).2 e).choose_spec
  have hginj : Function.Injective g := by
    rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (T.incl_injective e)
    · exact absurd ⟨a, e⟩ T.cell_notMem_range
    · exact absurd ⟨b, e.symm⟩ T.cell_notMem_range
    · rfl
  have hgdeg : ∀ p, M.degree (g p) = (cone f).degree p := by
    rintro (l | i)
    · exact T.degree_incl l
    · exact (sub_add_cancel (M.degree T.cell) 1).symm
  have hhd : ∀ b, (cone f).differential (h b) = Finsupp.mapDomain h (M.differential b) := fun b => by
    refine Finsupp.mapDomain_injective hginj ((hg (h b)).symm.trans ?_)
    rw [hh, ← Finsupp.mapDomain_comp, show g ∘ h = id from funext hh, Finsupp.mapDomain_id]
  let s := mapBasis (M := M) (M' := cone f) h
    (fun b => (hgdeg (h b)).symm.trans (congrArg M.degree (hh b))) hhd
  let r := mapBasis (M := cone f) (M' := M) g hgdeg hg
  refine ⟨f, s, r, M.hom_ext fun b => ?_⟩
  exact ((congrArg r.toLinearMap (mapBasis_gen (M := M) (M' := cone f) h _ hhd b)).trans
    (mapBasis_gen (M := cone f) (M' := M) g hgdeg hg (h b))).trans
      (congrArg (fun c => (M.gen c).val) (hh b))

end TopCell

/-- A semifree module on finitely many generators, at least one, has a cell on top. -/
theorem exists_topCell (F : SemifreeModule A.obj) [Finite F.basis] [Nonempty F.basis] :
    ∃ (M' : SemifreeModule A.obj) (_ : TopCell M' F),
      Finite M'.basis ∧ Nat.card M'.basis < Nat.card F.basis := by
  obtain ⟨c, hc⟩ := Finite.exists_max F.rank
  have hno : ∀ i, F.differential i c = 0 := fun i => by
    by_contra h
    exact absurd (F.rank_lt i c h) (not_lt.2 (hc i))
  have hS : F.IsCellClosed {i | i ≠ c} := fun i j _ hd hj => hd (hj ▸ hno i)
  refine ⟨F.cellSub _ hS,
    { incl := cellVal hS
      incl_injective := Subtype.val_injective
      cell := c
      range_incl := fun l => ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨l, h⟩, rfl⟩⟩
      degree_incl := fun _ => rfl
      differential_incl := differential_cellVal hS
      boundary := (F.differential c).subtypeDomain (· ∈ {i | i ≠ c})
      mapDomain_boundary := ?_ },
    Subtype.finite, Finite.card_subtype_lt (x := c) fun h => h rfl⟩
  refine Finsupp.ext fun j => ?_
  by_cases hj : j = c
  · subst hj
    rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => i.2 hi, hno]
  · exact Finsupp.mapDomain_apply Subtype.val_injective
      ((F.differential c).subtypeDomain (· ∈ {i | i ≠ c})) ⟨j, hj⟩

/-- **Induction over the cells.** -/
theorem finiteCells_induction {motive : SemifreeModule A.obj → Prop}
    (empty : ∀ F : SemifreeModule A.obj, IsEmpty F.basis → motive F)
    (free : ∀ n : ℤ, motive (SemifreeModule.free A.obj fun _ : PUnit.{u + 1} => n))
    (cone : ∀ (M N : SemifreeModule A.obj) (f : M.toDGModule ⟶ N.toDGModule),
      motive M → motive N → motive (SemifreeModule.cone f))
    (retract : ∀ (M N : SemifreeModule A.obj) (s : M.toDGModule ⟶ N.toDGModule)
      (r : N.toDGModule ⟶ M.toDGModule), s ≫ r = 𝟙 _ → motive N → motive M)
    (F : SemifreeModule A.obj) [Finite F.basis] : motive F := by
  suffices ∀ (n : ℕ) (F : SemifreeModule A.obj), Finite F.basis → Nat.card F.basis = n → motive F
    from this _ F inferInstance rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ hn
    cases isEmpty_or_nonempty F.basis with
    | inl h => exact empty F h
    | inr h =>
      obtain ⟨M', T, hfin, hlt⟩ := exists_topCell F
      obtain ⟨f, s, r, hsr⟩ := T.exists_retract_cone
      exact retract _ _ s r hsr (cone _ _ f (free _) (ih _ (hn ▸ hlt) M' hfin rfl))

end DerivedGeometry.SemifreeModule
