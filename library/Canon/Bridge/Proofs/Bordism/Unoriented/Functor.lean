/-
The unoriented bordism categories of the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Cylinder
import Canon.Bridge.Proofs.Bordism.Unoriented.Gluing
import Canon.Bridge.Proofs.Bordism.Unoriented.Sum
import Canon.Bordism.Unoriented.Monoidal
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory
import Mathlib.CategoryTheory.EssentialImage

/-!
# The unoriented bordism categories of the two parts of the library

Reading a closed manifold and a bordism in the other part of the library is an equivalence of symmetric
monoidal categories between the unoriented bordism category of this library and the category
`nCob` of the other part of the library, `n = m + 1`.

## Main definitions

* `Unoriented.BordismB.toUnorientedBord m`: the functor, braided monoidal.

## Main results

* `Unoriented.BordismB.toUnorientedBord_map_mk`: it sends the class of a bordism to the class of
  the same bordism.
* `Unoriented.BordismB.isEquivalence_toUnorientedBord`: it is an equivalence.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory
open Canon (UnorientedBord)

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedManifold m}

/-- The class of a bordism, read in the other part of the library. -/
def Hom.toOther (f : Hom M N) :
    ({ manifold := M.toOther } : UnorientedBord m) ⟶ { manifold := N.toOther } :=
  Quotient.lift (fun W : BordismB M N => UnorientedBord.homMk W.toOther)
    (fun W W' (h : W.Equiv W') => UnorientedBord.homMk_sound h.isEquivalent_toOther) f

/-- The class of a bordism is sent to the class of the same bordism. -/
theorem Hom.toOther_mk (W : BordismB M N) :
    (Hom.mk W).toOther = UnorientedBord.homMk W.toOther :=
  rfl

/-- The identity is sent to the identity. -/
theorem Hom.toOther_id (M : ClosedManifold m) : (Hom.id M).toOther = 𝟙 _ :=
  UnorientedBord.homMk_sound (isEquivalent_toOther_ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞))

/-- A composite is sent to the composite. -/
theorem Hom.toOther_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).toOther = f.toOther ≫ g.toOther := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, h⟩ := Hom.isComp_comp f g
  rw [← hX]
  exact (UnorientedBord.homMk_sound h.isEquivalent_comp_toOther).symm

/-- A disjoint union is sent to the disjoint union. -/
theorem Hom.toOther_tensor (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).toOther = UnorientedBord.sumHom f.toOther g.toOther := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact UnorientedBord.homMk_sound (isEquivalent_sum_toOther W W')

/-- The class attached to a diffeomorphism is sent to the one attached to it there. -/
theorem Hom.toOther_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (Hom.ofDiffeo f).toOther =
      UnorientedBord.ofDiffeomorph (X := { manifold := M.toOther })
        (Y := { manifold := N.toOther }) f :=
  UnorientedBord.homMk_sound (isEquivalent_toOther_ofDiffeo f)

/-- The unoriented bordism category of this library into that of the other part of the library. -/
def toUnorientedBord (m : ℕ) : ClosedManifold m ⥤ UnorientedBord m where
  obj M := { manifold := M.toOther }
  map f := Hom.toOther f
  map_id := Hom.toOther_id
  map_comp := Hom.toOther_comp

/-- An object is sent to the same manifold. -/
theorem toUnorientedBord_obj (M : ClosedManifold m) :
    ((toUnorientedBord m).obj M).manifold = M.toOther :=
  rfl

/-- The class of a bordism is sent to the class of the same bordism. -/
theorem toUnorientedBord_map_mk (W : BordismB M N) :
    (toUnorientedBord m).map (Hom.mk W) = UnorientedBord.homMk W.toOther :=
  rfl

instance faithful_toUnorientedBord : (toUnorientedBord m).Faithful where
  map_injective {M N f g} h := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    obtain ⟨W', rfl⟩ := Hom.exists_rep g
    exact Quotient.sound (equiv_of_isEquivalent_toOther (UnorientedBord.homMk_eq_iff.1 h))

instance full_toUnorientedBord : (toUnorientedBord m).Full where
  map_surjective {M N} f := by
    obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective f
    exact ⟨Hom.mk (ofOther W),
      (UnorientedBord.homMk_sound (isEquivalent_toOther_ofOther W)).symm⟩

instance essSurj_toUnorientedBord : (toUnorientedBord m).EssSurj where
  mem_essImage X := ⟨ClosedManifold.ofOther X.manifold, ⟨Iso.refl X⟩⟩

/-- **The bordism categories of the two parts of the library are equivalent.** -/
instance isEquivalence_toUnorientedBord : (toUnorientedBord m).IsEquivalence where

/-- The data of the monoidal structure: the points are the same on both sides. -/
def toUnorientedBordCoreMonoidal (m : ℕ) : (toUnorientedBord m).CoreMonoidal where
  εIso := Iso.refl _
  μIso M N := Iso.refl _
  μIso_hom_natural_left {M N} f P :=
    (Category.comp_id _).trans <| Eq.trans
      (congrArg (UnorientedBord.sumHom _) (Hom.toOther_id P).symm)
      ((Hom.toOther_tensor f (Hom.id P)).symm.trans (Category.id_comp _).symm)
  μIso_hom_natural_right {M N} P f :=
    (Category.comp_id _).trans <| Eq.trans
      (congrArg (fun x => UnorientedBord.sumHom x _) (Hom.toOther_id P).symm)
      ((Hom.toOther_tensor (Hom.id P) f).symm.trans (Category.id_comp _).symm)
  associativity M N P := by
    have h : (toUnorientedBord m).map (α_ M N P).hom =
        (α_ ((toUnorientedBord m).obj M) ((toUnorientedBord m).obj N)
          ((toUnorientedBord m).obj P)).hom :=
      Hom.toOther_ofDiffeo _
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    exact h
  left_unitality M := by
    have h : (toUnorientedBord m).map (λ_ M).hom = (λ_ ((toUnorientedBord m).obj M)).hom :=
      (Hom.toOther_ofDiffeo _).trans (UnorientedBord.ofDiffeomorph_congr fun x => by
        rcases x with x | x
        · exact isEmptyElim (α := (ClosedManifold.empty m).carrier) x
        · rfl)
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    exact h.symm
  right_unitality M := by
    have h : (toUnorientedBord m).map (ρ_ M).hom = (ρ_ ((toUnorientedBord m).obj M)).hom :=
      (Hom.toOther_ofDiffeo _).trans (UnorientedBord.ofDiffeomorph_congr fun x => by
        rcases x with x | x
        · rfl
        · exact isEmptyElim (α := (ClosedManifold.empty m).carrier) x)
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact h.symm

/-- Disjoint unions go to disjoint unions. -/
instance monoidal_toUnorientedBord : (toUnorientedBord m).Monoidal :=
  (toUnorientedBordCoreMonoidal m).toMonoidal

/-- The exchange of the summands goes to the exchange of the summands. -/
instance braided_toUnorientedBord : (toUnorientedBord m).Braided where
  braided M N := by
    have h : (toUnorientedBord m).map (β_ M N).hom =
        (β_ ((toUnorientedBord m).obj M) ((toUnorientedBord m).obj N)).hom :=
      (Hom.toOther_ofDiffeo _).trans (UnorientedBord.ofDiffeomorph_congr fun x => by
        rcases x with x | x <;> rfl)
    change CategoryStruct.comp (𝟙 _) ((toUnorientedBord m).map (β_ M N).hom) =
      CategoryStruct.comp _ (𝟙 _)
    erw [Category.id_comp, Category.comp_id]
    exact h

end BordismB

end

end Unoriented
