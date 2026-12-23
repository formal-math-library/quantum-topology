import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.Algebra.Group.TypeTags.Basic

noncomputable section

namespace ProEtaleWidening.TorsorTopTopology

open CategoryTheory Opposite

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The constant presheaf of groups `ℤ/2` on the one-object category. -/
abbrev z2Presheaf : (Discrete PUnit.{1})ᵒᵖ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of Z2)

/-- The point presheaf on the one-object category. -/
abbrev ptPresheaf : (Discrete PUnit.{1})ᵒᵖ ⥤ Type :=
  (Functor.const _).obj PUnit

/-- The presheaf `pt × ℤ/2`. -/
def prodPresheaf : (Discrete PUnit.{1})ᵒᵖ ⥤ Type where
  obj U := ptPresheaf.obj U × z2Presheaf.obj U
  map φ := TypeCat.ofHom fun x => (ptPresheaf.map φ x.1, z2Presheaf.map φ x.2)

/-- The projection `pt × ℤ/2 → pt`. -/
def prodFst : prodPresheaf ⟶ ptPresheaf where
  app _ := TypeCat.ofHom fun x => x.1

/-- The trivial `ℤ/2`-torsor `pt × ℤ/2 → pt` for the top topology on the one-object category;
`ℤ/2` translates the second factor. -/
def z2TorsorTop : PresheafOfGroups.Torsor (⊤ : GrothendieckTopology (Discrete PUnit.{1}))
    z2Presheaf prodFst where
  smul _ g x := (x.1, g * x.2)
  one_smul _ _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ _ := Prod.ext rfl (mul_assoc _ _ _)
  map_smul φ g x := Prod.ext rfl (map_mul (z2Presheaf.map φ).hom g x.2)
  π_smul _ _ _ := rfl
  existsUnique_smul _ x y hxy := ⟨y.2 * x.2⁻¹, Prod.ext hxy (inv_mul_cancel_right _ _),
    fun _ hg' => eq_mul_inv_of_mul_eq (congrArg _root_.Prod.snd hg')⟩
  isLocallySurjective := ⟨fun {U} s => GrothendieckTopology.superset_covering _
    (fun _ i _ => ⟨(ptPresheaf.map i.op s, 1), rfl⟩) (GrothendieckTopology.top_mem _ U)⟩

/-- The declaration holds of the instance, and it is not trivial: the generator of `ℤ/2`
moves the section `(pt, 1)` of `pt × ℤ/2` under the torsor's action. -/
theorem z2TorsorTop_moves :
    z2TorsorTop.smul (op ⟨PUnit.unit⟩) (Multiplicative.ofAdd (1 : ZMod 2) : Z2)
      ((PUnit.unit, 1) : PUnit × Z2) ≠ ((PUnit.unit, 1) : PUnit × Z2) := fun h => by
  have h2 := congrArg _root_.Prod.snd h
  revert h2
  show Multiplicative.ofAdd (1 : ZMod 2) * 1 ≠ 1
  decide

/-- The hypothesis the source places on `G` fails at this instance: the constant presheaf `ℤ/2`
(as a presheaf of sets) is not a sheaf for the top topology. The empty sieve covers the object,
every element is an amalgamation of the empty family, and `ℤ/2` has two elements. -/
theorem not_isSheaf_z2Presheaf_top :
    ¬ Presieve.IsSheaf (⊤ : GrothendieckTopology (Discrete PUnit.{1}))
      (z2Presheaf ⋙ forget GrpCat) := fun h => by
  have hs := h (⊥ : Sieve (⟨PUnit.unit⟩ : Discrete PUnit.{1})) GrothendieckTopology.top_covering
  have e := hs.isSeparatedFor (fun _ _ hf => (hf : False).elim)
    (show Z2 from 1) (show Z2 from Multiplicative.ofAdd 1)
    (fun _ _ hf => (hf : False).elim) (fun _ _ hf => (hf : False).elim)
  revert e
  show (1 : Z2) ≠ Multiplicative.ofAdd 1
  decide

end ProEtaleWidening.TorsorTopTopology
