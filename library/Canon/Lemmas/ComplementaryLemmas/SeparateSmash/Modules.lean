import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Structure
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule

/-!
# Algebras and modules in the model of separate continuity

Coequalizers of based spaces are quotients. A discrete monoid with zero is an S-algebra, and the
based spaces on which it acts from the left or from the right are its left and right modules.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

/-- The relation that a coequalizer kills. -/
def coeqRel {X Y : Space} (f g : X ⟶ Y) (y y' : car Y) : Prop := ∃ x, fn f x = y ∧ fn g x = y'

/-- The coequalizer of two maps of based spaces, with the quotient topology. -/
abbrev coeqObj {X Y : Space} (f g : X ⟶ Y) : Space := spc (Quot (coeqRel f g)) (Quot.mk _ (pt Y))

/-- The quotient map onto the coequalizer. -/
def coeqCofork {X Y : Space} (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (homMk (N := coeqObj f g) (Quot.mk (coeqRel f g)) continuous_quot_mk rfl)
    (hom_ext fun x => Quot.sound ⟨x, rfl, rfl⟩)

/-- The quotient is a coequalizer. -/
def coeqIsColimit {X Y : Space} (f g : X ⟶ Y) : IsColimit (coeqCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s => homMk (M := coeqObj f g) (Quot.lift (fn s.π) (by
        rintro _ _ ⟨x, rfl, rfl⟩
        exact congrArg (fun k => fn k x) s.condition))
      (continuous_quot_lift _ (continuous_fn s.π)) (fn_base s.π))
    (fun _ => hom_ext fun _ => rfl)
    (fun s m hm => hom_ext fun q => by
      induction q using Quot.ind with
      | mk y => exact congrArg (fun k => fn k y) hm)

/-- Two maps of based spaces have a coequalizer. -/
instance hasColimit_parallelPair {X Y : Space} (f g : X ⟶ Y) : HasColimit (parallelPair f g) :=
  HasColimit.mk ⟨_, coeqIsColimit f g⟩

/-- Based spaces have coequalizers. -/
instance hasCoequalizers : HasCoequalizers Space :=
  hasCoequalizers_of_hasColimit_parallelPair Space

section Monoid

variable (A : Type) [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- A discrete monoid with zero, based at the zero. -/
abbrev monObj : Space := spc A 0

/-- A discrete monoid with zero as an S-algebra. -/
def alg : separateSmash.SAlgebra where
  carrier := ⟨monObj A, isSModule _⟩
  unit := homMk (M := sphere) (N := monObj A) (fun b : Bool => cond b 1 0)
    continuous_of_discreteTopology rfl
  mul := smDescHom (M := monObj A) (N := monObj A) (P := monObj A) (fun a b : A => a * b)
    (fun b => zero_mul b) (fun a => mul_zero a) (fun _ => continuous_of_discreteTopology)
    fun _ => continuous_of_discreteTopology
  mul_assoc := hom_ext_sm (SmPt.ind fun a b c => mul_assoc (G := A) a b c)
  unit_mul := hom_ext_sm (M := sphere) (N := monObj A) fun s a => by
    cases s
    · exact zero_mul (M₀ := A) a
    · exact one_mul (M := A) a
  mul_unit := hom_ext_sm (M := monObj A) (N := sphere) fun a s => by
    cases s
    · exact mul_zero (M₀ := A) a
    · exact mul_one (M := A) a

variable {A} {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A based space on which the monoid acts, as a left module. -/
def lmod (act : A → X → X) (hc : ∀ a, Continuous (act a)) (h₀ : ∀ x, act 0 x = x₀)
    (h₁ : ∀ x, act 1 x = x) (hb : ∀ a, act a x₀ = x₀)
    (hm : ∀ a b x, act (a * b) x = act a (act b x)) : (alg A).Mod where
  obj :=
    { carrier := spc X x₀
      act := smDescHom (M := monObj A) (N := spc X x₀) (P := spc X x₀) act h₀ hb
        (fun _ => continuous_of_discreteTopology) hc
      act_assoc := hom_ext_sm (SmPt.ind fun a b x => hm a b x)
      act_unit := hom_ext_sm (M := sphere) (N := spc X x₀) fun s x => by
        cases s
        · exact h₀ x
        · exact h₁ x }
  property := isSModule _

/-- A based space on which the monoid acts from the right, as a right module. -/
def rmod (act : X → A → X) (hc : ∀ a, Continuous fun x => act x a) (h₀ : ∀ x, act x 0 = x₀)
    (h₁ : ∀ x, act x 1 = x) (hb : ∀ a, act x₀ a = x₀)
    (hm : ∀ x a b, act (act x a) b = act x (a * b)) : (alg A).RightMod where
  carrier := spc X x₀
  ract := smDescHom (M := spc X x₀) (N := monObj A) (P := spc X x₀) act hb h₀ hc
    fun _ => continuous_of_discreteTopology
  ract_assoc := hom_ext_sm (SmPt.ind fun x a b => hm x a b)
  ract_unit := hom_ext_sm (M := spc X x₀) (N := sphere) fun x s => by
    cases s
    · exact h₀ x
    · exact h₁ x
  isSModule := isSModule _

end Monoid

end ComplementaryLemmas.SeparateSmash
