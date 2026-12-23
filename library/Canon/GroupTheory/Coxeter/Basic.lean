import Mathlib.Data.ENat.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.RepresentationTheory.Basic

open Function

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

def entryENat (i i' : B) : ℕ∞ := if M i i' = 0 then ⊤ else (M i i' : ℕ∞)

def restrict (I : Set B) : CoxeterMatrix I where
  M := Matrix.of fun i i' ↦ M i i'
  isSymm := Matrix.IsSymm.ext fun i i' ↦ M.symmetric i' i
  diagonal i := M.diagonal i
  off_diagonal i i' h := M.off_diagonal i i' (Subtype.coe_injective.ne h)

/-- Every braid relation of the Coxeter matrix holds for the family `f`, the relations for
infinite entries being empty. -/
def BraidRelationsHold {G : Type*} [Monoid G] (f : B → G) : Prop :=
  ∀ i i', ((CoxeterSystem.braidWord M i i').map f).prod =
    ((CoxeterSystem.braidWord M i' i).map f).prod

def braidRelation (i i' : B) : FreeGroup B :=
  ((CoxeterSystem.braidWord M i i').map FreeGroup.of).prod *
    ((CoxeterSystem.braidWord M i' i).map FreeGroup.of).prod⁻¹

def braidRelationsSet : Set (FreeGroup B) := Set.range <| uncurry M.braidRelation

def BraidGroup : Type _ := PresentedGroup M.braidRelationsSet
deriving Group

def braidGenerator (i : B) : M.BraidGroup := PresentedGroup.of i

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def restrictHom (I : Set B) : (M.restrict I).Group →* W :=
  (M.restrict I).toCoxeterSystem.lift
    ⟨fun i ↦ cs.simple i, fun i i' ↦ cs.simple_mul_simple_pow i i'⟩

def reflections : Set W := {t | cs.IsReflection t}

def sign : W →* ℤˣ :=
  cs.lift ⟨fun _ ↦ -1, fun i i' ↦ by simp only [mul_neg, mul_one, neg_neg, one_pow]⟩

def signCocycle (k : Type*) [CommRing k] (g : W) (_t : {t : W // cs.IsReflection t}) : kˣ :=
  Units.map (Int.castRingHom k : ℤ →* k) (cs.sign g)

noncomputable def signYetterDrinfeld (k : Type*) [CommRing k] :
    Representation k W ({t : W // cs.IsReflection t} →₀ k) where
  toFun g := Finsupp.lsum k fun t ↦ (cs.signCocycle k g t : k) •
    Finsupp.lsingle ⟨g * t * g⁻¹, t.2.conj g⟩
  map_one' := Finsupp.lhom_ext fun t a ↦ by
    simp only [signCocycle, map_one, Units.val_one, one_mul, inv_one, mul_one, Subtype.coe_eta,
      one_smul, Finsupp.coe_lsum, Finsupp.lsingle_apply, Finsupp.single_zero,
      Finsupp.sum_single_index, Module.End.one_apply]
  map_mul' g h := Finsupp.lhom_ext fun t a ↦ by
    simp only [signCocycle, map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, eq_intCast,
      mul_assoc, mul_inv_rev, Finsupp.coe_lsum, LinearMap.coe_smul, Pi.smul_apply,
      Finsupp.lsingle_apply, Finsupp.single_zero, smul_zero, Finsupp.sum_single_index,
      Finsupp.smul_single, smul_eq_mul, Module.End.mul_apply]

def signYetterDrinfeldGrading (k : Type*) [CommRing k] (g : W) :
    Submodule k ({t : W // cs.IsReflection t} →₀ k) :=
  Finsupp.supported k k {t | (t : W) = g}

end CoxeterSystem
