import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.Hom
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace ZMod

/-- The projective system `n ↦ ℤ/ℓⁿ` of abelian groups with the reduction maps
`ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`, lifted to universe `u`; its limit is `ℤ_ℓ` when `ℓ` is prime.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def powSystem (ℓ : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ZMod (ℓ ^ n)))
      (fun n => AddCommGrpCat.ofHom
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_add_right n 1)) (ZMod (ℓ ^ n))).toAddMonoidHom) ⋙
    (AddCommGrpCat.uliftFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{u})

/-- The action of `ℤ_p` on the projective system `n ↦ ℤ/pⁿ`, for `p` prime: `a ∈ ℤ_p` acts on
`ℤ/pⁿ` by multiplication by its reduction `a mod pⁿ` (`PadicInt.toZModPow n a`), compatibly with
the reduction maps.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def powSystemEnd (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* End (powSystem.{u} p) where
  toFun a := Functor.whiskerRight (NatTrans.ofOpSequence
      (F := Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ZMod (p ^ n)))
        (fun n => AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n 1)) (ZMod (p ^ n))).toAddMonoidHom))
      (G := Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ZMod (p ^ n)))
        (fun n => AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n 1)) (ZMod (p ^ n))).toAddMonoidHom))
      (fun n => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (PadicInt.toZModPow n a)))
      (fun n => by
        simp only [Functor.ofOpSequence_map_homOfLE_succ]
        refine AddCommGrpCat.ext fun (z : ZMod (p ^ (n + 1))) => ?_
        have h := pow_dvd_pow p (Nat.le_add_right n 1)
        change PadicInt.toZModPow n a * ZMod.castHom h (ZMod (p ^ n)) z =
          ZMod.castHom h _ (PadicInt.toZModPow (n + 1) a * z)
        rw [map_mul]
        exact congrArg (· * _) (PadicInt.cast_toZModPow n (n + 1) (Nat.le_add_right n 1) a).symm))
    AddCommGrpCat.uliftFunctor
  map_one' := by
    refine NatTrans.ext (funext fun n => AddCommGrpCat.ext fun z => ULift.ext _ _ ?_)
    change PadicInt.toZModPow n.unop 1 * (show ZMod (p ^ n.unop) from z.down) =
      (show ZMod (p ^ n.unop) from z.down)
    rw [map_one, one_mul]
  map_mul' a b := by
    refine NatTrans.ext (funext fun n => AddCommGrpCat.ext fun z => ULift.ext _ _ ?_)
    change PadicInt.toZModPow n.unop (a * b) * (show ZMod (p ^ n.unop) from z.down) =
      PadicInt.toZModPow n.unop a *
        (PadicInt.toZModPow n.unop b * (show ZMod (p ^ n.unop) from z.down))
    rw [map_mul, mul_assoc]
  map_zero' := by
    refine NatTrans.ext (funext fun n => AddCommGrpCat.ext fun z => ULift.ext _ _ ?_)
    change PadicInt.toZModPow n.unop 0 * (show ZMod (p ^ n.unop) from z.down) = 0
    rw [map_zero, zero_mul]
  map_add' a b := by
    refine NatTrans.ext (funext fun n => AddCommGrpCat.ext fun z => ULift.ext _ _ ?_)
    change PadicInt.toZModPow n.unop (a + b) * (show ZMod (p ^ n.unop) from z.down) =
      PadicInt.toZModPow n.unop a * (show ZMod (p ^ n.unop) from z.down) +
        PadicInt.toZModPow n.unop b * (show ZMod (p ^ n.unop) from z.down)
    rw [map_add, add_mul]

end ZMod

namespace SSet

/-- The simplicial cochain complex `Cⁿ(X; M) = Hom(ℤ[X_n], M)`, with coboundary
`δ = Σᵢ (-1)ⁱ dᵢ^*`, contravariant in the simplicial set `X` and covariant in the coefficient
group `M`.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def cochainComplexFunctor :
    AddCommGrpCat.{u} ⥤ SSet.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ where
  obj M := (((SimplicialObject.whiskering _ _).obj AddCommGrpCat.free ⋙
      AlgebraicTopology.alternatingFaceMapComplex _).op ⋙ HomologicalComplex.opFunctor _ _) ⋙
    (preadditiveYoneda.obj M).mapHomologicalComplex _
  map f := Functor.whiskerLeft _ (NatTrans.mapHomologicalComplex (preadditiveYoneda.map f) _)
  map_id M := by rw [preadditiveYoneda.map_id, NatTrans.mapHomologicalComplex_id]; rfl
  map_comp f g := by rw [preadditiveYoneda.map_comp, NatTrans.mapHomologicalComplex_comp]; rfl

/-- Simplicial cochains are additive in the coefficient group: `Hom(ℤ[X_n], f + g)` is
`Hom(ℤ[X_n], f) + Hom(ℤ[X_n], g)`.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
instance cochainComplexFunctor_additive : cochainComplexFunctor.{u}.Additive where
  map_add {M N f g} := by
    refine NatTrans.ext (funext fun X => HomologicalComplex.hom_ext _ _ fun n => ?_)
    refine AddCommGrpCat.ext fun x => ?_
    change x ≫ (f + g) = x ≫ f + x ≫ g
    exact Preadditive.comp_add _ _ _ _ _ _

/-- Simplicial cohomology `H^q(X; M)` of a simplicial set `X` with coefficients in an abelian
group `M`, as a functor of `M` and (contravariantly) of `X`.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def cohomologyFunctor (q : ℕ) : AddCommGrpCat.{u} ⥤ SSet.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  cochainComplexFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ q)

/-- The cohomology `H^q(X; M) = colim_a H^q(Xᵃ; M)` of a filtering projective system
`X : Jᵒᵖ ⥤ SSet` (`J` filtered), as a functor of the coefficient group `M`.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def proCohomologyFunctor {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (q : ℕ) : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  cohomologyFunctor q ⋙ (Functor.whiskeringLeft _ _ _).obj X.rightOp ⋙ colim

/-- The cohomology `H^q(X; M)` of a filtering projective system is additive in `M`.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
instance proCohomologyFunctor_additive {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (q : ℕ) : (proCohomologyFunctor X q).Additive := by
  unfold proCohomologyFunctor cohomologyFunctor
  infer_instance

/-- The `ℓ`-adic cohomology `H^q(X, ℤ_ℓ) = lim_n H^q(X, ℤ/ℓⁿ)` of a filtering projective
system of simplicial sets.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def adicCohomology {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (ℓ q : ℕ) : AddCommGrpCat.{u} :=
  limit (ZMod.powSystem.{u} ℓ ⋙ proCohomologyFunctor X q)

/-- The action of `ℤ_p` on `H^q(X, ℤ_p) = lim_n H^q(X, ℤ/pⁿ)`, for `p` prime, induced through the
coefficients: `a ∈ ℤ_p` acts on `H^q(X, ℤ/pⁿ)` by the map induced by multiplication by
`a mod pⁿ` on `ℤ/pⁿ` (`ZMod.powSystemEnd`).
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def adicCohomologyEnd {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (p q : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* AddMonoid.End (adicCohomology X p q) where
  toFun a := (lim.map (Functor.whiskerRight (ZMod.powSystemEnd.{u} p a)
    (proCohomologyFunctor X q))).hom
  map_one' := by
    rw [map_one, End.one_def, Functor.whiskerRight_id', lim.map_id]
    rfl
  map_mul' a b := by
    rw [map_mul, End.mul_def, Functor.whiskerRight_comp, lim.map_comp]
    rfl
  map_zero' := by
    rw [map_zero]
    have h : lim.map (Functor.whiskerRight (0 : End (ZMod.powSystem.{u} p))
        (proCohomologyFunctor X q)) = 0 :=
      limit.hom_ext fun j => by
        simp only [lim_obj, Functor.comp_obj, Functor.whiskerRight_zero, lim_map, limMap_π,
          zero_app, comp_zero, zero_comp]
    rw [h]
    rfl
  map_add' a b := by
    rw [map_add]
    have h : lim.map (Functor.whiskerRight (ZMod.powSystemEnd.{u} p a + ZMod.powSystemEnd p b)
        (proCohomologyFunctor X q)) =
        lim.map (Functor.whiskerRight (ZMod.powSystemEnd.{u} p a) (proCohomologyFunctor X q)) +
          lim.map (Functor.whiskerRight (ZMod.powSystemEnd.{u} p b) (proCohomologyFunctor X q)) :=
      limit.hom_ext fun j => by
        simp only [lim_obj, Functor.comp_obj, lim_map, limMap_π, Functor.whiskerRight_app,
          Preadditive.add_comp]
        rw [← Preadditive.comp_add, ← Functor.map_add]
        rfl
    rw [h]
    rfl

/-- The `ℤ_p`-module structure on the `p`-adic cohomology `H^q(X, ℤ_p)` of a filtering
projective system of simplicial sets, for `p` prime (`adicCohomologyEnd`).
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
instance instModuleAdicCohomology {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (p q : ℕ) [Fact p.Prime] : Module ℤ_[p] (adicCohomology X p q) :=
  Module.compHom _ (adicCohomologyEnd X p q)

/-- Condition (F) on a filtering projective system of simplicial sets: every
`H^q(X, ℤ/ℓⁿ)` is a finite group.
See more: Deligne, La conjecture de Weil II (1980), (5.2.1), (5.2.1.1)–(5.2.1.3).
Catalogue: rt-def-cohomology-condition-filtering-projective-system-simplicial-. -/
def SatisfiesConditionF {J : Type u} [SmallCategory J] [IsFiltered J]
    (X : Jᵒᵖ ⥤ SSet.{u}) (ℓ : ℕ) : Prop :=
  ∀ n q : ℕ, Finite ((proCohomologyFunctor X q).obj ((ZMod.powSystem.{u} ℓ).obj (op n)))

end SSet

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- The functor (354) `L ↦ L ⊗_A M` from `A`-modules to abelian groups.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.12.5, (354).
Catalogue: rt-def-two-classes-functors-tensoring-colimits-hom-out-projective-s. -/
def tensorFunctor (M : ModuleCat.{u} A) : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} :=
  MonoidalCategory.tensorRight M ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}

/-- The functor (355) `L ↦ colim_i Hom_A(N_i, L)` from `A`-modules to abelian groups, for a
projective system `(N_i)` of `A`-modules indexed by the directed preorder `I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.12.5, (355).
Catalogue: rt-def-two-classes-functors-tensoring-colimits-hom-out-projective-s. -/
def colimHomFunctor {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (N : Iᵒᵖ ⥤ ModuleCat.{u} A) : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} :=
  (N.rightOp ⋙ preadditiveCoyoneda).flip ⋙ colim

/-- The class (354): functors isomorphic to `L ↦ L ⊗_A M` for some `A`-module `M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.12.5, (354).
Catalogue: rt-def-two-classes-functors-tensoring-colimits-hom-out-projective-s. -/
def IsTensorFunctor (F : ModuleCat.{u} A ⥤ AddCommGrpCat.{u}) : Prop :=
  ∃ M : ModuleCat.{u} A, Nonempty (F ≅ tensorFunctor M)

/-- The class (355): functors isomorphic to `L ↦ colim_i Hom_A(N_i, L)` for some projective
system `(N_i)` of `A`-modules, indexed by a directed preorder.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.12.5, (355).
Catalogue: rt-def-two-classes-functors-tensoring-colimits-hom-out-projective-s. -/
def IsColimHomFunctor (F : ModuleCat.{u} A ⥤ AddCommGrpCat.{u}) : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (N : Iᵒᵖ ⥤ ModuleCat.{u} A),
    Nonempty (F ≅ colimHomFunctor N)

end ModuleCat
