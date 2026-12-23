import Canon.AlgebraicTopology.Quasicategory.Algebra.Associahedron


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SemiSimplexCategory

abbrev PosTruncated (n : ℕ) : Type :=
  ObjectProperty.FullSubcategory fun a : SemiSimplexCategory => 1 ≤ a.len ∧ a.len ≤ n

end SemiSimplexCategory

namespace SSet

open SemiSimplexCategory

variable {O C : SSet.{u}}

abbrev truncOpNerve (n : ℕ) : SSet.{u} := uliftFunctor.obj (nerve (PosTruncated n)ᵒᵖ)

def truncOpInclusion (n : ℕ) : truncOpNerve.{u} n ⟶ semiDeltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (ObjectProperty.ι _).op)

def IsNonunitalAnAlgebra (q : O ⟶ deltaOpNerve.{u}) (n : ℕ) (A : truncOpNerve.{u} n ⟶ O) : Prop :=
  A ≫ q = truncOpInclusion n ≫ semiDeltaOpInclusion ∧
    ∀ e, IsInertDeltaOpEdge ((truncOpInclusion n ≫ semiDeltaOpInclusion).app _ e) →
      IsPlanarInertEdge q (A.app _ e)

def nonunitalAnAlgebras (q : O ⟶ deltaOpNerve.{u}) (n : ℕ) :
    (relativeFunctorSpace (truncOpInclusion n ≫ semiDeltaOpInclusion.{u}) q).Subcomplex :=
  fullSubcomplex _ fun v => IsNonunitalAnAlgebra q n (relativeFunctorSpace.toHom v)

abbrev fibrationNonunitalAnAlgebras (q : C ⟶ assNerve.{u}) (n : ℕ) :=
  nonunitalAnAlgebras (planarOperadOfFibration q) n

abbrev truncOpOne (n : ℕ) : truncOpNerve.{u} (n + 1) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (op ⟨⦋1⦌ₛ, by simp⟩))

def nonunitalAnForget (q : O ⟶ deltaOpNerve.{u}) (n : ℕ) :
    (nonunitalAnAlgebras q (n + 1) : SSet.{u}) ⟶
      fiber q ((truncOpInclusion (n + 1) ≫ semiDeltaOpInclusion).app _ (truncOpOne n)) :=
  (nonunitalAnAlgebras q (n + 1)).ι ≫ relativeFunctorSpace.eval _ q (truncOpOne n)

def IsNonunitalAnMonoid {n : ℕ} (M : nerve (AsSmall.{u} (PosTruncated n)ᵒᵖ) ⟶ C) : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ n), IsProductCone ((AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙
    (hoFunctor.map M).toFunctor).mapCone
      (Fan.mk (op (⟨⦋m⦌ₛ, by simp [hm.1, hm.2]⟩ : PosTruncated n)) fun k : Fin m =>
        (ObjectProperty.homMk (semiSimplexSegalInclusion m k) :
          (⟨⦋1⦌ₛ, by simp [hm.1.trans hm.2]⟩ : PosTruncated n) ⟶ ⟨⦋m⦌ₛ, by simp [hm.1, hm.2]⟩).op))

variable (C) in
def nonunitalAnMonoids (n : ℕ) :
    ((ihom (nerve (AsSmall.{u} (PosTruncated n)ᵒᵖ))).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsNonunitalAnMonoid (homOfVertex F)

abbrev stasheffAssociahedronSuspension (n : ℕ) : SSet.{0} :=
  pushout (stasheffAssociahedronBoundary n).ι (stasheffAssociahedronBoundary n).ι

end SSet
