import Canon.Lemmas.CellRounds.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of cell complexes

A coproduct of relative cell complexes with countably many rounds of cells is one: its `n`-th round
attaches the cells of the `n`-th rounds.

* `CellRounds.coproduct`: coproducts of complexes are complexes.
-/

universe w v u t

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace CellRounds

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}

/-- A complex for an isomorphic map. -/
def ofArrowIso {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (c : RelativeCellComplex.{w} (fun _ : ℕ => g) f) (e : Arrow.mk f ≅ Arrow.mk f') :
    RelativeCellComplex.{w} (fun _ : ℕ => g) f' where
  toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape.ofArrowIso e
  attachCells := c.attachCells

variable {ι : Type w} [HasCoproductsOfShape ι C]

/-- Coproducts of pushout squares are pushout squares. -/
theorem isPushout_sigmaMap {P Q R S : ι → C} {p : ∀ i, P i ⟶ Q i} {q : ∀ i, P i ⟶ R i}
    {r : ∀ i, Q i ⟶ S i} {s : ∀ i, R i ⟶ S i} (h : ∀ i, IsPushout (p i) (q i) (r i) (s i)) :
    IsPushout (Limits.Sigma.map p) (Limits.Sigma.map q) (Limits.Sigma.map r)
      (Limits.Sigma.map s) := by
  refine ⟨⟨Limits.Sigma.hom_ext _ _ fun i => by simp [(h i).w_assoc]⟩,
    ⟨PushoutCocone.IsColimit.mk _
      (fun c => Limits.Sigma.desc fun i => (h i).desc (Limits.Sigma.ι _ i ≫ c.inl)
        (Limits.Sigma.ι _ i ≫ c.inr) ?_) (fun c => ?_) (fun c => ?_) fun c m hl hr => ?_⟩⟩
  · have := congrArg (Limits.Sigma.ι _ i ≫ ·) c.condition
    simpa using this
  · exact Limits.Sigma.hom_ext _ _ fun i => by simp
  · exact Limits.Sigma.hom_ext _ _ fun i => by simp
  · refine Limits.Sigma.hom_ext _ _ fun i => (h i).hom_ext ?_ ?_
    · have := congrArg (Limits.Sigma.ι _ i ≫ ·) hl
      simpa using this
    · have := congrArg (Limits.Sigma.ι _ i ≫ ·) hr
      simpa using this

/-- A coproduct of maps that attach cells attaches all the cells. -/
def coproductAttach {X Y : ι → C} {f : ∀ i, X i ⟶ Y i} (c : ∀ i, AttachCells.{w} g (f i)) :
    AttachCells.{w} g (Limits.Sigma.map f) where
  ι := Σ i, (c i).ι
  π k := (c k.1).π k.2
  cofan₁ := Cofan.mk (∐ fun i => (c i).cofan₁.pt) fun k => (c k.1).cofan₁.inj k.2 ≫
    Limits.Sigma.ι (fun i => (c i).cofan₁.pt) k.1
  cofan₂ := Cofan.mk (∐ fun i => (c i).cofan₂.pt) fun k => (c k.1).cofan₂.inj k.2 ≫
    Limits.Sigma.ι (fun i => (c i).cofan₂.pt) k.1
  isColimit₁ := Cofan.IsColimit.mk _
    (fun s => Limits.Sigma.desc fun i =>
      Cofan.IsColimit.desc (c i).isColimit₁ fun k => s.inj ⟨i, k⟩)
    (fun s k => by simp) fun s m hm => Limits.Sigma.hom_ext _ _ fun i =>
      Cofan.IsColimit.hom_ext (c i).isColimit₁ _ _ fun k => by
        have := hm ⟨i, k⟩
        simpa using this
  isColimit₂ := Cofan.IsColimit.mk _
    (fun s => Limits.Sigma.desc fun i =>
      Cofan.IsColimit.desc (c i).isColimit₂ fun k => s.inj ⟨i, k⟩)
    (fun s k => by simp) fun s m hm => Limits.Sigma.hom_ext _ _ fun i =>
      Cofan.IsColimit.hom_ext (c i).isColimit₂ _ _ fun k => by
        have := hm ⟨i, k⟩
        simpa using this
  m := Limits.Sigma.map fun i => (c i).m
  hm k := by simp
  g₁ := Limits.Sigma.map fun i => (c i).g₁
  g₂ := Limits.Sigma.map fun i => (c i).g₂
  isPushout := isPushout_sigmaMap fun i => (c i).isPushout

section Coproduct

variable {X Y : ι → C} {f : ∀ i, X i ⟶ Y i}
  (c : ∀ i, RelativeCellComplex.{w} (fun _ : ℕ => g) (f i)) (b : Cofan Y)

/-- The steps of a coproduct of complexes. -/
def sigmaStep (n : ℕ) : (∐ fun i => (c i).F.obj n) ⟶ ∐ fun i => (c i).F.obj (n + 1) :=
  Limits.Sigma.map fun i => (c i).F.map (homOfLE (Nat.le_succ n))

/-- The cocone of a coproduct of complexes. -/
def sigmaCocone : Functor.ofSequence (sigmaStep c) ⟶ (Functor.const ℕ).obj b.pt :=
  NatTrans.ofSequence (fun n => Limits.Sigma.desc fun i => (c i).incl.app n ≫ b.inj i) fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    have h := (c i).incl.naturality (homOfLE (Nat.le_succ n))
    refine (Limits.Sigma.ι_map_assoc (fun i => (c i).F.map (homOfLE (Nat.le_succ n))) i _).trans ?_
    refine (congrArg ((c i).F.map (homOfLE (Nat.le_succ n)) ≫ ·)
      (Limits.Sigma.ι_desc (fun i => (c i).incl.app (n + 1) ≫ b.inj i) i)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.inj i)
      (h.trans (Category.comp_id _)))).trans ?_
    refine (Limits.Sigma.ι_desc (fun i => (c i).incl.app n ≫ b.inj i) i).symm.trans ?_
    exact congrArg (Limits.Sigma.ι (fun i => (c i).F.obj n) i ≫ ·) (Category.comp_id _).symm

/-- The restriction to a summand of a cocone under the stages of a coproduct of complexes. -/
def sigmaSummand (s : Cocone (Functor.ofSequence (sigmaStep c))) (i : ι) : Cocone (c i).F :=
  Cocone.mk s.pt (NatTrans.ofSequence
    (fun n => Limits.Sigma.ι (fun i => (c i).F.obj n) i ≫ s.ι.app n) fun n => by
      have h := s.w (homOfLE (Nat.le_add_right n 1))
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      refine Eq.trans ?_ (Category.comp_id _).symm
      rw [← h]
      exact (Limits.Sigma.ι_map_assoc (fun i => (c i).F.map (homOfLE (Nat.le_succ n))) i
        (s.ι.app (n + 1))).symm)

variable {b} in
/-- A coproduct of complexes is the colimit of its stages. -/
def isColimitSigmaCocone (hb : IsColimit b) : IsColimit (Cocone.mk b.pt (sigmaCocone c b)) where
  desc s := Cofan.IsColimit.desc hb fun i => (c i).isColimit.desc (sigmaSummand c s i)
  fac s n := Limits.Sigma.hom_ext _ _ fun i => by
    refine (Limits.Sigma.ι_desc_assoc _ i _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((c i).incl.app n ≫ ·) (Cofan.IsColimit.fac hb _ i)).trans ?_
    exact (c i).isColimit.fac (sigmaSummand c s i) n
  uniq s m hm := Cofan.IsColimit.hom_ext hb _ _ fun i => by
    refine Eq.trans ?_ (Cofan.IsColimit.fac hb _ i).symm
    refine (c i).isColimit.hom_ext fun n => ?_
    refine Eq.trans ?_ ((c i).isColimit.fac (sigmaSummand c s i) n).symm
    refine Eq.trans ?_ (congrArg (Limits.Sigma.ι (fun i => (c i).F.obj n) i ≫ ·) (hm n))
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (Limits.Sigma.ι_desc_assoc (fun i => (c i).incl.app n ≫ b.inj i) i m).symm

variable {b} in
/-- **Coproducts of complexes are complexes.** -/
def coproduct (hb : IsColimit b) : RelativeCellComplex.{w} (fun _ : ℕ => g)
    (Limits.Sigma.desc fun i => f i ≫ b.inj i) :=
  ofArrowIso (ofSequence (sigmaStep c)
    (fun n => coproductAttach fun i => (c i).attachCells n (not_isMax n)) (sigmaCocone c b)
      (isColimitSigmaCocone c hb))
    (Arrow.isoMk (Limits.Sigma.mapIso fun i => (c i).isoBot) (Iso.refl _) <|
      Limits.Sigma.hom_ext _ _ fun i => by
        have h := (c i).fac
        rw [Iso.inv_comp_eq] at h
        refine (Limits.Sigma.ι_map_assoc (fun i => (c i).isoBot.hom) i _).trans ?_
        refine (congrArg (_ ≫ ·) (Limits.Sigma.ι_desc _ i)).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.inj i) h.symm)).trans ?_
        refine (Limits.Sigma.ι_desc (fun i => (c i).incl.app 0 ≫ b.inj i) i).symm.trans ?_
        exact congrArg (_ ≫ ·) (Category.comp_id _).symm)

end Coproduct

end CellRounds
