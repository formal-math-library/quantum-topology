import Canon.InfinityCat.Dualisable
import Canon.Lemmas.Checks.HeckeAction.ActingPoints
import Canon.Lemmas.InfinityCat.ModuleUnit.FreeLinearFunctor

/-!
# Base colours acting on a module with one label

Base colours with one label each, beside the module with one label, have exactly the operations of
finite sets with a marked point: a colour goes to a colour, acts or is forgotten.

## Main definitions

* `LanglandsStatement.ConstantAction.baseActions`: these tuples, one for every finite set.
* `LanglandsStatement.ConstantAction.baseColours`: their colours without the module.
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- Base colours with one label, beside the module with one label. -/
abbrev baseTuple (n : MarkedFin.{w} Unit) : HeckeActionOperad.{w} :=
  ⟨⟨FinPtd.of n.card, fun _ => FactorisationColour.whole 0 false⟩, MarkedFin.of 0, 1⟩

/-- The operation in which the colours sent to the marked point act. -/
def baseOperation {m n : MarkedFin.{w} Unit} (f : m ⟶ n) : baseTuple m ⟶ baseTuple n where
  points :=
    { index := fun a : Fin m.card => (f a).elem?
      label := fun _ _ _ i => i
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ _ => rfl
      exists_eq_label := fun _ h => nomatch h
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
        hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ _ _ h => nomatch h.1 }
  scalars := 𝟙 _
  act := fun a : Fin m.card => (Option.bind (f a) Sum.getLeft?).map fun _ i => i
  index_of_act := fun (a : Fin m.card) ha => by
    change MarkedPos.elem? (f a) = none
    rcases hf : f a with _ | _ | b
    · rfl
    · rfl
    · rw [hf] at ha
      exact nomatch ha
  cluster_of_act := fun _ _ _ _ => trivial
  label := fun i => i
  before := fun _ _ => False
  acting_of_before := fun _ _ h => h.elim
  before_irrefl := fun _ h => h
  before_trans := fun _ _ _ h => h.elim
  before_total := fun _ _ h => nomatch h.2

/-- Maps between base colours with one label are maps of positions. -/
theorem base_hom_ext {m n : MarkedFin.{w} Unit} {f g : (baseTuple m).points ⟶ (baseTuple n).points}
    (h : f.index = g.index) : f = g :=
  FactorisationOperad.Hom.ext_of h (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun b j a a' => ⟨fun h => (nomatch (f.meets_of_before b j a a' h).1.1),
      fun h => (nomatch (g.meets_of_before b j a a' h).1.1)⟩

/-- Base colours with one label, beside the module with one label: the colours sent to the marked
point act. -/
def baseActions : MarkedFin.{w} Unit ⥤ HeckeActionOperad.{w} where
  obj := baseTuple
  map := baseOperation
  map_id n := Hom.ext_of (base_hom_ext rfl) rfl (fun _ => rfl) rfl fun _ _ => Iff.rfl
  map_comp {m n k} f g := by
    refine Hom.ext_of (base_hom_ext ?_) (Category.comp_id _).symm (fun (a : Fin m.card) => ?_) rfl
      fun a a' => ⟨fun h => h.elim, fun h => nomatch h.1.2⟩
    · funext (a : Fin m.card)
      change MarkedPos.elem? (MarkedPos.bind (f a) g) =
        (MarkedPos.elem? (f a)).bind fun b => MarkedPos.elem? (g b)
      rcases f a with _ | _ | b <;> rfl
    · change (Option.bind (MarkedPos.bind (f a) g) Sum.getLeft?).map (fun _ i => i) =
        compAct (baseOperation f) (baseOperation g) a
      rcases hf : f a with _ | _ | b
      · rw [compAct_of_none _ _ (show (f a).elem? = none by rw [hf]; rfl)]
        change _ = ((Option.bind (f a) Sum.getLeft?).map fun _ i => i).map _
        rw [hf]
        rfl
      · rw [compAct_of_none _ _ (show (f a).elem? = none by rw [hf]; rfl)]
        change _ = ((Option.bind (f a) Sum.getLeft?).map fun _ i => i).map _
        rw [hf]
        rfl
      · rw [compAct_of_index _ _ (show (f a).elem? = some b by rw [hf]; rfl)]
        change _ = ((Option.bind (g b) Sum.getLeft?).map fun _ i => i).map _
        change (Option.bind (g b) Sum.getLeft?).map _ = _
        rcases g b with _ | _ | c <;> rfl

/-- All colours that act are sent to the marked point. -/
theorem baseActions_actingPoints : baseActions.{w} ⋙ actingPoints = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m n f => heq_of_eq ?_
  funext (a : Fin m.card)
  change (if ((Option.bind (f a) Sum.getLeft?).map fun _ (i : Fin 1) => i).isSome then
    MarkedPos.marked () else (MarkedPos.elem? (f a)).map Sum.inr) = f a
  rcases hf : f a with _ | _ | b <;> simp [MarkedPos.elem?]

/-- Tuples of base colours with one label. -/
def baseColours : FinPtd.{w} ⥤ FactorisationOperad.{w} :=
  MarkedFin.unmarked ⋙ baseActions ⋙ algebraPart

/-- There is one for each pointed set. -/
theorem baseColours_comp : baseColours.{w} ⋙ FactorisationOperad.toFinPtd = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m n f => heq_of_eq ?_
  funext (a : Fin m.card)
  change MarkedPos.elem? ((f a).map Sum.inr : MarkedPos Unit n.card) = f a
  rcases f a with _ | b <;> rfl

/-- Forgetting the module leaves the base colours. -/
theorem baseActions_algebraPart : baseActions.{w} ⋙ algebraPart =
    MarkedFin.collapse ⋙ baseColours := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun m n f => heq_of_eq (base_hom_ext ?_)
  funext (a : Fin m.card)
  change (f a).elem? = MarkedPos.elem? (((f a).elem?).map Sum.inr : MarkedPos Unit n.card)
  rcases f a with _ | _ | b <;> rfl

theorem baseColours_index {m n : FinPtd.{w}} (f : m ⟶ n) :
    FactorisationOperad.Hom.index (baseColours.map f) = f :=
  funext fun (a : Fin m.card) => by
    change MarkedPos.elem? ((f a).map Sum.inr : MarkedPos Unit n.card) = f a
    rcases f a with _ | b <;> rfl

/-- Base colours are not ordered. -/
theorem not_before_baseColours {m : FinPtd.{w}} {X : FactorisationOperad.{w}}
    (f : baseColours.obj m ⟶ X) {b : Fin X.index.card} {j : (X.colour b).Label}
    {a a' : Fin m.card} : ¬ f.before b j a a' :=
  fun h => nomatch (f.meets_of_before b j a a' h).1.1

/-- A member of a tuple of base colours is found by a universal operation. -/
theorem isOperatorTuple_baseColours (n : ℕ) : IsOperatorTuple FactorisationOperad.toFinPtd.{w}
    fun i : Fin n => baseColours.map (FinPtd.rho.{w} n i) := by
  intro i
  have hi : (baseColours.map (FinPtd.rho.{w} n i)).index i = some (0 : Fin 1) :=
    (congrFun (baseColours_index _) i).trans (if_pos rfl)
  refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · have := IsHomLift.map FactorisationOperad.toFinPtd (baseColours.map (FinPtd.rho.{w} n i))
    exact (baseColours_index (FinPtd.rho.{w} n i)) ▸ this
  · intro Z g ψ hψ
    have hg : FinPtd.rho n i ≫ g = ψ.index := @IsHomLift.eq_of_isHomLift _ _ _ _
      FactorisationOperad.toFinPtd _ _ _ ψ hψ
    have hbase : ∀ b, (Z.colour b).isHecke = true → False := fun b hb => by
      obtain ⟨a, -, -, ha, -⟩ := ψ.exists_eq_label b hb ⟨0, Nat.succ_pos _⟩
      exact nomatch ha
    have hψi : ∀ {b}, g (0 : Fin 1) = some b → ψ.index i = some b := fun {b} hb => by
      rw [← hg]
      change Option.bind (FinPtd.rho n i i) g = some b
      rw [show FinPtd.rho n i i = some (0 : Fin 1) from if_pos rfl]
      exact hb
    let χ : baseColours.obj (FinPtd.of.{w} 1) ⟶ Z :=
      { index := g
        label := fun (a : Fin 1) b h l => ψ.label i b (hψi (Subsingleton.elim a 0 ▸ h)) l
        reflects := fun _ _ _ _ _ _ => trivial
        isHecke_eq_false := fun _ _ _ _ => rfl
        exists_eq_label := fun b hb => (hbase b hb).elim
        before := fun _ _ _ _ => False
        before_congr := fun _ _ _ _ => rfl
        meets_of_before := fun _ _ _ _ h => h.elim
        acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
          hs.1.elim fun _ ⟨_, h⟩ => h
        before_trans := fun _ _ _ _ _ h => h.elim
        before_total := fun _ _ _ _ h => nomatch h.1 }
    let φ := baseColours.map (FinPtd.rho.{w} n i)
    have key : ∀ (χ' : baseColours.obj (FinPtd.of.{w} 1) ⟶ Z) {b : Fin Z.index.card}
        (h : (φ ≫ χ').index i = some b) (h' : χ'.index (0 : Fin 1) = some b) (l : Fin 1),
        (φ ≫ χ').label i b h l = χ'.label (0 : Fin 1) b h' l := fun χ' b h h' l =>
      (FactorisationOperad.compLabel_eq φ χ' hi h' l).trans
        (congrArg (χ'.label (0 : Fin 1) b h') (Subsingleton.elim (α := Fin 1) _ _))
    have only : ∀ (χ' : baseColours.obj (FinPtd.of.{w} 1) ⟶ Z) {a : Fin n} {b : Fin Z.index.card},
        (φ ≫ χ').index a = some b → a = i ∧ χ'.index (0 : Fin 1) = some b := fun χ' {a b} h => by
      obtain ⟨c, hc, hc'⟩ := FactorisationOperad.exists_of_comp_eq_some h
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine ⟨by_contra fun hne => ?_, hc'⟩
      exact nomatch ((congrFun (baseColours_index (FinPtd.rho.{w} n i)) a).trans
        (if_neg hne)).symm.trans hc
    refine ⟨χ, ⟨IsHomLift.map FactorisationOperad.toFinPtd χ, ?_⟩, ?_⟩
    · refine FactorisationOperad.Hom.ext_of
        ((congrArg (· ≫ g) (baseColours_index (FinPtd.rho.{w} n i))).trans hg)
        (fun a b h h' l => ?_) fun b j a a' =>
          ⟨fun h => (not_before_baseColours _ h).elim, fun h => (not_before_baseColours _ h).elim⟩
      obtain ⟨rfl, hb⟩ := only χ h
      exact key χ h hb l
    · rintro χ' ⟨h₁, rfl⟩
      have hχ : g = χ'.index := @IsHomLift.eq_of_isHomLift _ _ _ _
        FactorisationOperad.toFinPtd _ _ _ χ' h₁
      refine FactorisationOperad.Hom.ext_of hχ.symm (fun (a : Fin 1) b h h' l => ?_)
        fun b j a a' =>
          ⟨fun h => (not_before_baseColours _ h).elim, fun h => (not_before_baseColours _ h).elim⟩
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact (key χ' (hψi h') h l).symm

end LanglandsStatement.ConstantAction

end
