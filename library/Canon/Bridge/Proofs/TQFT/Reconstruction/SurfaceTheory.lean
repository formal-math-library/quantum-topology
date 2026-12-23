/-
A theory on extended surfaces from a positive value of closed classes.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger
import Canon.Bridge.Proofs.TQFT.Reconstruction.ModelExists
import Canon.Bridge.Proofs.TQFT.Reconstruction.ModelFunctor
import Canon.Bridge.Proofs.TQFT.Reconstruction.PositivityClosure
import Canon.Bridge.Proofs.TQFT.Reconstruction.TheoryTransport

/-!
# A theory on extended surfaces from a positive value of closed classes

A reflection positive, multiplicative value of the closed classes of weighted bordisms, together
with self-dual surfaces whose products exhaust all extended surfaces and whose circle bundles have
natural numbers as values, gives a theory on extended surfaces with these closed values.

## Main definitions

* `Canon.ExtendedSurface.reversal`: the dagger as a reversal of morphisms.

## Main results

* `Canon.ExtendedSurface.exists_extendedTQFT`: the theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorReconstruction
open scoped ComplexConjugate

namespace Canon

namespace MonoidalElbows

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {G : Type}

/-- A nested product is the product of the family of the places of its list. -/
theorem nonempty_iso_prodObj_nest (X : G → C) (L : List G) :
    Nonempty (nest X L ≅ prodObj X L.get) := by
  have h : ((Finset.univ : Finset (Fin L.length)).toList.map L.get).Perm L := by
    refine (List.Perm.map L.get (List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
      (List.nodup_finRange L.length) (by ext; simp))).trans ?_
    rw [List.map_get_finRange]
  obtain ⟨p, hp⟩ := exists_isExchange X h
  obtain ⟨q, -, hpq, hqp⟩ := IsExchange.exists_inverse hp
  exact ⟨(⟨q, p, hqp, hpq⟩ : nest X L ≅ _) ≪≫ (mapNest L.get (fun _ => rfl) _).symm⟩

end MonoidalElbows

namespace ExtendedSurface

/-- The dagger is a reversal of morphisms. -/
def reversal : Reversal ExtendedSurface where
  dag := dag
  dag_dag := dag_dag
  dag_comp := dag_comp
  dag_tensor := dag_tensorHom
  dag_associator := dag_associator
  dag_leftUnitor := dag_leftUnitor
  dag_rightUnitor := dag_rightUnitor
  dag_braiding := dag_braiding

open BordismB in
/-- **A theory from a positive value.**  A multiplicative value `τ` of the closed classes which
the dagger conjugates and which is positive at every extended surface, with self-dual surfaces
`X g` whose products exhaust all extended surfaces and whose loops have natural numbers as values,
gives a theory on extended surfaces with spaces of finite dimension and the closed values `τ`. -/
theorem exists_extendedTQFT (X : ℕ → ExtendedSurface) (cup : ∀ g, 𝟙_ ExtendedSurface ⟶ X g ⊗ X g)
    (hcup : ∀ g, reversal.IsCup (cup g))
    (hobj : ∀ A, ∃ L : List ℕ, Nonempty (A ≅ MonoidalElbows.nest X L))
    (τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ) (hid : τ (𝟙 _) = 1)
    (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g) (hdag : ∀ f, τ (dag f) = conj (τ f))
    (n : ℕ → ℕ) (hloop : ∀ g, τ (cup g ≫ dag (cup g)) = n g)
    (hpos : ∀ A, reversal.IsPositive τ A) :
    ∃ (V : BordismB.ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
      (∀ S, Module.Finite ℂ (V S)) ∧
      ∀ W : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
        Z.unit (Z.map W (Z.unit.symm 1)) = τ W.closedClass := by
  let S : Seed X :=
    { toReversal := reversal, cup := cup, isCup_cup := hcup, value := τ, value_id := hid
      value_comp := hcomp, value_dag := hdag, dim := n, value_loop := hloop
      re_nonneg := hpos }
  obtain ⟨T⟩ := S.exists_stateModel
  have hprod : ∀ A : ExtendedSurface, ∃ (N : ℕ) (c : Fin N → ℕ),
      Nonempty (A ≅ prodObj X c) := fun A => by
    obtain ⟨L, ⟨e⟩⟩ := hobj A
    obtain ⟨e'⟩ := MonoidalElbows.nonempty_iso_prodObj_nest X L
    exact ⟨L.length, L.get, ⟨e ≪≫ e'⟩⟩
  obtain ⟨F, hF, hfin, hval⟩ := T.exists_braidedFunctor hprod
  have : ∀ P, Module.Finite ℂ (F.obj P) := hfin
  exact exists_extendedTQFT_of_braidedFunctor F τ hval

end ExtendedSurface

end Canon

end
