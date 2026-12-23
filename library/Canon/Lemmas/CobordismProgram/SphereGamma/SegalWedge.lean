import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeSqueeze
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoPullbackPi
import Mathlib.Topology.Order

/-!
# Wedges of copies and the Segal condition

`E ∧ ⟨m + 1⟩` is the wedge of `E ∧ ⟨1⟩` and `E ∧ ⟨m⟩`, by the morphisms of Segal's category that
split off the first element. A Γ-space with Kan levels that is a point at `⟨0⟩` and takes each of
these splittings to a product has Segal maps that are weak homotopy equivalences.

## Main results

* `CobordismProgram.SphereGamma.isWedge_smash`: the wedge.
* `CobordismProgram.SphereGamma.isWeakEquivalence_pi_lift_segalMorphism`: the induction.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open scoped Topology

noncomputable section

namespace CobordismProgram.SphereGamma

/-- The morphism that includes `⟨1⟩` as the first new element of `⟨m + 1⟩`. -/
def headIncl (m : ℕ) : @Quiver.Hom SegalGamma _ (1 : ℕ) (m + 1 : ℕ) :=
  SegalGamma.ofFun fun _ => 1

/-- The morphism that includes `⟨m⟩` as the elements after the first of `⟨m + 1⟩`. -/
def tailIncl (m : ℕ) : @Quiver.Hom SegalGamma _ (m : ℕ) (m + 1 : ℕ) :=
  SegalGamma.ofFun fun l => l.succ.succ

/-- The morphism that forgets the first element of `⟨m + 1⟩`. -/
def tailProj (m : ℕ) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) (m : ℕ) :=
  SegalGamma.ofFun (Fin.cases 0 Fin.succ)

/-- The first projection after the first inclusion is the identity. -/
theorem headIncl_segalMorphism (m : ℕ) :
    headIncl m ≫ SegalGamma.segalMorphism (m + 1) 0 = 𝟙 (show SegalGamma from (1 : ℕ)) := by
  refine SegalGamma.hom_ext fun l : Fin 2 => ?_
  fin_cases l <;> rfl

/-- The second projection after the second inclusion is the identity. -/
theorem tailIncl_tailProj (m : ℕ) : tailIncl m ≫ tailProj m = 𝟙 (show SegalGamma from m) := by
  refine SegalGamma.hom_ext fun l : Fin (m + 1) => ?_
  induction l using Fin.cases <;> rfl

/-- `E ∧ ⟨m + 1⟩` is the wedge of `E ∧ ⟨1⟩` and `E ∧ ⟨m⟩`, for maps that act on the labels as
the inclusions and the projections. -/
theorem isWedge_smash (E : SequentialSpectrum.{0}) (m : ℕ)
    (i : E.smash (Fin 2) 0 ⟶ E.smash (Fin (m + 2)) 0)
    (j : E.smash (Fin (m + 1)) 0 ⟶ E.smash (Fin (m + 2)) 0)
    (p : E.smash (Fin (m + 2)) 0 ⟶ E.smash (Fin 2) 0)
    (q : E.smash (Fin (m + 2)) 0 ⟶ E.smash (Fin (m + 1)) 0)
    (hi : ∀ n x l, SequentialSpectrum.Hom.app i n (E.smashMk (Fin 2) 0 n (x, l)) =
      E.smashMk _ 0 n (x, (headIncl m).hom.toFun l))
    (hj : ∀ n x l, SequentialSpectrum.Hom.app j n (E.smashMk (Fin (m + 1)) 0 n (x, l)) =
      E.smashMk _ 0 n (x, (tailIncl m).hom.toFun l))
    (hp : ∀ n x l, SequentialSpectrum.Hom.app p n (E.smashMk (Fin (m + 2)) 0 n (x, l)) =
      E.smashMk _ 0 n (x, (SegalGamma.segalMorphism (m + 1) 0).hom.toFun l))
    (hq : ∀ n x l, SequentialSpectrum.Hom.app q n (E.smashMk (Fin (m + 2)) 0 n (x, l)) =
      E.smashMk _ 0 n (x, (tailProj m).hom.toFun l)) :
    IsWedge (E.smash (Fin 2) 0) (E.smash (Fin (m + 1)) 0) (E.smash (Fin (m + 2)) 0) i j p q where
  fst_inl n := Quot.ind fun ⟨x, l⟩ => by
    refine (congrArg _ (hi n x l)).trans ((hp n x _).trans ?_)
    exact congrArg (fun k => E.smashMk (Fin 2) 0 n (x, k))
      (congrArg (fun f => f.hom.toFun l) (headIncl_segalMorphism m))
  snd_inr n := Quot.ind fun ⟨x, l⟩ => by
    refine (congrArg _ (hj n x l)).trans ((hq n x _).trans ?_)
    exact congrArg (fun k => E.smashMk (Fin (m + 1)) 0 n (x, k))
      (congrArg (fun f => f.hom.toFun l) (tailIncl_tailProj m))
  fst_inr n := Quot.ind fun ⟨x, l⟩ => by
    refine (congrArg _ (hj n x l)).trans ((hp n x _).trans
      (E.smashSpace_eq_base 0 (Or.inr ?_)))
    induction (l : Fin (m + 1)) using Fin.cases with
    | zero => rfl
    | succ l =>
      change (if ((l.succ.succ : Fin (m + 2))).val = (Fin.succ (0 : Fin (m + 1))).val
        then (1 : Fin 2) else 0) = 0
      exact if_neg (by simp)
  snd_inl n := Quot.ind fun ⟨x, l⟩ => by
    refine (congrArg _ (hi n x l)).trans ((hq n x _).trans
      (E.smashSpace_eq_base 0 (Or.inr ?_)))
    induction (l : Fin 2) using Fin.cases <;> rfl
  isQuotientMap n := by
    refine ⟨⟨?_⟩, Quot.ind fun ⟨x, l⟩ => ?_⟩
    · refine le_antisymm (fun A hA => ?_) (Continuous.coinduced_le ?_)
      · obtain ⟨hA₁, hA₂⟩ := isOpen_sum_iff.1 hA
        change IsOpen (Quot.mk _ ⁻¹' A)
        refine isOpen_prod_iff.2 fun x l hx => ?_
        let Q : Set (E.space n × Fin (m + 2)) := Quot.mk _ ⁻¹' A
        have hslice : IsOpen {y | (y, l) ∈ Q} := by
          induction (l : Fin (m + 2)) using Fin.cases with
          | zero =>
            have e : ∀ y, ((y, (0 : Fin (m + 2))) ∈ Q) = ((x, (0 : Fin (m + 2))) ∈ Q) := fun y =>
              congrArg (· ∈ A) (Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩)
            simp only [e]
            exact isOpen_const
          | succ l =>
            induction l using Fin.cases with
            | zero =>
              refine cast (congrArg IsOpen (Set.ext fun y => iff_of_eq (congrArg (· ∈ A) ?_)))
                (hA₁.preimage (continuous_quot_mk.comp (continuous_id.prodMk
                  (continuous_const (y := (1 : Fin 2))))))
              exact hi n y 1
            | succ l =>
              refine cast (congrArg IsOpen (Set.ext fun y => iff_of_eq (congrArg (· ∈ A) ?_)))
                (hA₂.preimage (continuous_quot_mk.comp (continuous_id.prodMk
                  (continuous_const (y := (l.succ : Fin (m + 1)))))))
              exact hj n y l.succ
        exact ⟨{y | (y, l) ∈ Q}, {l}, hslice, isOpen_discrete _, hx, rfl,
          fun ⟨y, l'⟩ ⟨hy, (hl : l' = l)⟩ => by subst hl; exact hy⟩
      · exact continuous_sum_dom.2 ⟨map_continuous _, map_continuous _⟩
    · induction (l : Fin (m + 2)) using Fin.cases with
      | zero =>
        exact ⟨Sum.inl ((E.smash (Fin 2) 0).base n),
          (SequentialSpectrum.Hom.app_base _ n).trans
            (Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)⟩
      | succ l =>
        induction l using Fin.cases with
        | zero => exact ⟨Sum.inl (Quot.mk _ (x, (1 : Fin 2))), hi n x 1⟩
        | succ l => exact ⟨Sum.inr (Quot.mk _ (x, (l.succ : Fin (m + 1)))), hj n x l.succ⟩

/-- The second projection followed by a Segal morphism is the next Segal morphism. -/
theorem tailProj_segalMorphism (m : ℕ) (β : Fin m) :
    tailProj m ≫ SegalGamma.segalMorphism m β = SegalGamma.segalMorphism (m + 1) β.succ := by
  refine SegalGamma.hom_ext fun l : Fin (m + 2) => ?_
  induction l using Fin.cases with
  | zero =>
    change (if (0 : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) =
      if (0 : Fin (m + 2)).val = β.succ.succ.val then 1 else 0
    simp
  | succ l =>
    induction l using Fin.cases with
    | zero =>
      change (if (0 : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) =
        if ((0 : Fin (m + 1)).succ : Fin (m + 2)).val = β.succ.succ.val then 1 else 0
      simp
    | succ l =>
      change (if (l.succ : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) =
        if (l.succ.succ : Fin (m + 2)).val = β.succ.succ.val then 1 else 0
      simp

/-- **The Segal condition from wedges.** A functor on Segal's category with Kan levels, a point at
`⟨0⟩`, that takes every splitting off of the first element to a product has Segal maps that are
weak homotopy equivalences. -/
theorem isWeakEquivalence_pi_lift_segalMorphism (G : SegalGamma ⥤ SSet.{0})
    [∀ m, SSet.KanComplex (G.obj m)] (b : (G.obj (0 : ℕ)) _⦋0⦌)
    (h₀ : ∀ k, Subsingleton ((G.obj (0 : ℕ)).obj k))
    (h : ∀ m : ℕ, IsWeakEquivalence
      (lift (G.map (SegalGamma.segalMorphism (m + 1) 0)) (G.map (tailProj m)))) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => G.map (SegalGamma.segalMorphism m β)) := by
  induction m with
  | zero =>
    have : IsIso (Pi.lift fun β : Fin 0 => G.map (SegalGamma.segalMorphism 0 β)) :=
      ⟨SSet.const b, SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        (h₀ k).elim _ _, Pi.hom_ext _ _ fun i => i.elim0⟩
    exact isWeakEquivalence_of_isIso _
  | succ m ih =>
    let L : Fin (m + 1) → SSet.{0} := fun _ => G.obj (1 : ℕ)
    let L' : Fin m → SSet.{0} := fun _ => G.obj (1 : ℕ)
    have := HigherCat.kanComplex_pi L'
    have : IsIso (lift (Pi.π L 0) (Pi.lift fun i : Fin m => Pi.π L i.succ)) :=
      ⟨Pi.lift fun i => Fin.cases (fst _ _) (fun i => snd _ _ ≫ Pi.π L' i) i,
        Pi.hom_ext _ _ fun i => by induction i using Fin.cases <;> simp [L, L'],
        CartesianMonoidalCategory.hom_ext _ _ (by simp [L])
          (Pi.hom_ext _ _ fun i => by simp [L, L'])⟩
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (lift (Pi.π L 0) (Pi.lift fun i : Fin m => Pi.π L i.succ))) ?_
    have e : Pi.lift (fun β : Fin (m + 1) => G.map (SegalGamma.segalMorphism (m + 1) β)) ≫
        lift (Pi.π L 0) (Pi.lift fun i : Fin m => Pi.π L i.succ) =
        lift (G.map (SegalGamma.segalMorphism (m + 1) 0)) (G.map (tailProj m)) ≫
        (𝟙 _ ⊗ₘ Pi.lift fun β : Fin m => G.map (SegalGamma.segalMorphism m β)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [L]) (Pi.hom_ext _ _ fun i => ?_)
      simp [L, ← Functor.map_comp, tailProj_segalMorphism]
    rw [e]
    exact (h m).comp (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_of_isIso _) ih)

end CobordismProgram.SphereGamma
