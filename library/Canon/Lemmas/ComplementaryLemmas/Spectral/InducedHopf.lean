import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.ComplementaryLemmas.Spectral.CogroupHopf
import Canon.Lemmas.ComplementaryLemmas.Spectral.PullbackMaps
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Twofold and threefold products

See more: Lurie, *Elliptic cohomology I*, Construction 4.7.1.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial SSet MonObj
open AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral.CogroupHopf
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.Spectral.InducedHopf

section Powers

variable {D : Type*} [Category* D] {F : FinBasedSet.Skel ⥤ D}

/-- The value of a functor at the pointed set with `n` elements. -/
abbrev valueAt (F : FinBasedSet.Skel ⥤ D) (n : ℕ) : D := F.obj (show FinBasedSet.Skel from n)

variable (h : ∀ (n : ℕ) (z : D), Function.Bijective fun (f : z ⟶ valueAt F n) (i : Fin n) =>
  f ≫ F.map (FinBasedSet.rho n i))

include h

/-- The square is a product of two factors. -/
theorem bijective_two (z : D) : Function.Bijective fun f : z ⟶ valueAt F 2 =>
    (f ≫ F.map (FinBasedSet.rho 2 0), f ≫ F.map (FinBasedSet.rho 2 1)) :=
  (piFinTwoEquiv fun _ => z ⟶ valueAt F 1).bijective.comp (h 2 z)

/-- The cube is the product of the first factor and the square of the others. -/
theorem bijective_three (z : D) : Function.Bijective fun f : z ⟶ valueAt F 3 =>
    (f ≫ F.map (FinBasedSet.rho 3 0),
      f ≫ F.map (pointedMap ![none, some (0 : Fin 2), some 1])) := by
  have e : Function.Bijective fun (x : (z ⟶ valueAt F 1) × (z ⟶ valueAt F 2)) =>
      (Fin.cons x.1 fun i => x.2 ≫ F.map (FinBasedSet.rho 2 i) : Fin 3 → (z ⟶ valueAt F 1)) :=
    (Fin.consEquiv fun _ : Fin 3 => z ⟶ valueAt F 1).bijective.comp
      (Function.bijective_id.prodMap (h 2 z))
  refine (Function.Bijective.of_comp_iff' e _).1 ((congrArg Function.Bijective ?_).mp (h 3 z))
  funext f i
  refine Fin.cases rfl (fun i => ?_) i
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [← F.map_comp]
  refine congrArg (f ≫ F.map ·) (pointedMap_comp (f := ![none, some 0, some 1]) (g := proj i)
    (h := proj i.succ) ?_).symm
  revert i
  decide

end Powers

section Product

variable {A : SSet.{w}}

/-- The constant diagrams of shape `K`, in homotopy categories. -/
abbrev constants (K A : SSet.{w}) := (hoFunctor.map (InfinityCat.constFunctor K A)).toFunctor

/-- Two edges form a product as soon as maps to their source are pairs of maps. -/
theorem isProduct_of_bijective {P X Y : A _⦋0⦌} (p : Edge P X) (q : Edge P Y)
    (h : ∀ (K : SSet.{w}) z, Function.Bijective fun f : z ⟶ (constants K A).obj (hoObj P) =>
      (f ≫ (constants K A).map (HomotopyCategory.homMk p.toTruncated),
        f ≫ (constants K A).map (HomotopyCategory.homMk q.toTruncated))) : IsProduct p q := by
  refine (isProductCone_iff_bijective _).2 fun K z => ⟨fun f g e => (h K z).1 (Prod.ext
    (congrFun e .left) (congrFun e .right)), fun m => ?_⟩
  obtain ⟨f, hf⟩ := (h K z).2 (m .left, m .right)
  refine ⟨f, funext fun i => ?_⟩
  cases i
  exacts [congrArg Prod.fst hf, congrArg Prod.snd hf]

variable {M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ A} (hM : IsSegalCommMonoid M)

include hM

/-- The square of a commutative monoid object is a product. -/
theorem isProduct_two : IsProduct ((nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho 2 0))).map M)
    ((nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho 2 1))).map M) :=
  isProduct_of_bijective _ _ fun K z => bijective_two (F := segalDiagram M ⋙ constants K A)
    (fun n => (isProductCone_iff_bijective _).1 (hM n) K) z

/-- The cube of a commutative monoid object is the product with the square. -/
theorem isProduct_three : IsProduct ((nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho 3 0))).map M)
    ((nerve.edgeMk (AsSmall.up.map (pointedMap ![none, some (0 : Fin 2), some 1]))).map M) :=
  isProduct_of_bijective _ _ fun K z => bijective_three (F := segalDiagram M ⋙ constants K A)
    (fun n => (isProductCone_iff_bijective _).1 (hM n) K) z

end Product

/-- The finite pointed sets, in the universe of the stacks. -/
abbrev up : FinBasedSet.Skel ⥤ AsSmall.{u} FinBasedSet.Skel := AsSmall.up

end ComplementaryLemmas.Spectral.InducedHopf
