import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Stable.ExtensionTransfer

/-!
# The zero section is final over the algebras

The map from a pair to the pair of its algebra with the zero module is a homotopy over the algebras
from the identity to the zero section, constant on the zero section, so a zero module is final
over the projection to algebras.  The projection is therefore a left adjoint of the zero section
and takes initial extensions to initial extensions (Lurie, *Higher topos theory*,
Proposition 5.2.3.5).

## Main results

* `DerivedGeometry.Cotangent.isFinalOver_zeroSection`.
* `DerivedGeometry.Cotangent.isInitialExtension_toAlgebra`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat InfinityCat.HomInitial

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- The zero section is final over the projection to algebras. -/
theorem isFinalOver_zeroSection (B : (animatedAlgebras k) _⦋0⦌) :
    IsFinalOver (animatedModules.toAlgebra k) ((zeroSection k).app _ B) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  let h := unitHomotopy k
  obtain ⟨H, hH, hHa⟩ := exists_pairs_homotopy h homotopies_zeroModule.1
    (fun i => by fin_cases i <;> [exact Or.inl (unitHomotopy_zero k);
      exact Or.inr (unitHomotopy_one k)])
  have hend : ∀ i, endMap i _ ≫ Δ[1] ◁ animatedModules.ι k ≫ restrictHomotopy h =
      animatedModules.ι k ≫ endMap i _ ≫ restrictHomotopy h := fun _ => rfl
  have : Mono (animatedModules.ι k) := inferInstanceAs (Mono (fullSubcomplex _ _).ι)
  have e₀ : endMap 0 _ ≫ H = 𝟙 _ := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, hend, endMap_restrictHomotopy,
      unitHomotopy_zero, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have e₁ : endMap 1 _ ≫ H = animatedModules.toAlgebra k ≫ zeroSection k := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, hend, endMap_restrictHomotopy,
      unitHomotopy_one, pre_map, NatTrans.comp_app, ← reassoc_of% toAlgebra_ι,
      ← zeroSection_ι, Category.assoc]
  have ez : lift (𝟙 Δ[1]) (SSet.const ((zeroSection k).app _ B)) ≫ H =
      SSet.const ((zeroSection k).app _ B) := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, lift_whiskerLeft_assoc,
      SSet.const_comp, show (animatedModules.ι k).app _ ((zeroSection k).app _ B) = _ from
        modulesOverInclusion_zeroObject B]
    exact (restrictHomotopy_const_algebraPart h homotopies_algebraPart.1 _).trans
      ((congrArg SSet.const (modulesOverInclusion_zeroObject B).symm).trans
        (SSet.const_comp _ _).symm)
  intro n σ τ hστ hσ
  have hA : ∀ b : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : SSet.Subcomplex _).obj (op ⦋0⦌) :=
    fun b => by simp [SSet.boundary_obj_eq_univ]
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_one (p := animatedModules.toAlgebra k)
    ∂Δ[n + 1] hA (Δ[1] ◁ σ ≫ H) (τ ≫ zeroSection k) (snd _ _ ≫ τ)
    (by
      change σ ≫ endMap 1 (animatedModules k) ≫ H = _
      rw [e₁, reassoc_of% hστ])
    (by rw [Category.assoc, hHa, whiskerLeft_snd_assoc, hστ, whiskerLeft_snd_assoc])
    (by rw [Category.assoc, zeroSection_toAlgebra, Category.comp_id, lift_snd_assoc,
      Category.id_comp])
    fun m b _ hb => by
      have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      refine ⟨(SSet.Edge.InvStruct.invStructId ((zeroSection k).app _ B)).ofEq
        (((SSet.Edge.id_edge _).trans (SSet.yonedaEquiv_const_one _).symm).trans
          (congrArg SSet.yonedaEquiv ?_))⟩
      rw [show (⟨(Δ[n + 1] : SSet.{u + 1}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, hA _⟩ :
          (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) from
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last i))))]
      rw [lift_whiskerLeft_assoc, SSet.const_comp, hσ, ez]
  refine ⟨endMap 0 _ ≫ l, ?_, ?_⟩
  · rw [show ∂Δ[n + 1].ι ≫ endMap 0 _ ≫ l =
      endMap 0 (∂Δ[n + 1] : SSet.{u + 1}) ≫ Δ[1] ◁ ∂Δ[n + 1].ι ≫ l from rfl, hl,
      show endMap 0 (∂Δ[n + 1] : SSet.{u + 1}) ≫ Δ[1] ◁ σ ≫ H =
        σ ≫ endMap 0 (animatedModules k) ≫ H from rfl, e₀, Category.comp_id]
  · rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp]

/-- **The projection to algebras takes initial extensions to initial extensions.** -/
theorem isInitialExtension_toAlgebra {B : SSet.{u + 1}} {A : B.Subcomplex}
    {z : B ⟶ animatedModules k} (hz : IsInitialExtension A.ι z) :
    IsInitialExtension A.ι (z ≫ animatedModules.toAlgebra k) :=
  IsInitialExtension.map_of_initial_vertices (π := 𝟙 (animatedModules k)) (𝟙 _)
    (fun g _ => ⟨g, Category.comp_id g⟩) (w' := z) rfl
    (fun _ _ _ τ hστ _ => ⟨τ, hστ.symm.trans (Category.comp_id _), Category.comp_id τ⟩) hz
    fun y => ⟨(zeroSection k).app _ y,
      congrArg (fun φ : animatedAlgebras k ⟶ animatedAlgebras k => φ.app _ y)
        (zeroSection_toAlgebra k),
      isFinalOver_zeroSection y, _, rfl⟩

end DerivedGeometry.Cotangent
