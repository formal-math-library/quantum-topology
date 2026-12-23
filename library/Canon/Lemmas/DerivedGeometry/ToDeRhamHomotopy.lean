import Canon.Lemmas.DerivedGeometry.ToDeRhamUnique
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FibrewiseOver
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.TriangleLift
import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique

/-!
# The natural map to the de Rham prestack is unique up to homotopy

The natural maps `A → (π₀ A)_red` of animated algebras are the transposes of their effect on `π₀`
under the adjunction of `π₀` and the inclusion of ordinary algebras, so any two are homotopic as
natural transformations.  A homotopy of such transformations lifts to the points of a prestack, so
any two natural maps from a prestack to its de Rham prestack are equivalent over animated algebras.

## Main results

* `DerivedGeometry.animatedAlgebras.IsReductionTransformation.cls_eq`
* `DerivedGeometry.Prestack.IsToDeRham.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

/-- A family of arrows into images of the right adjoint is determined, up to homotopy, by its image
under the left adjoint. -/
theorem cls_eq_of_comp_eq {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {T : SSet.{u}}
    (adj : InfinityCat.Adjunction F G) {g : T ⟶ C.obj} {f : T ⟶ D.obj} {b b' : T ⊗ Δ[1] ⟶ C.obj}
    (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f ≫ G.hom) (b₀' : ι₀ ≫ b' = g)
    (b₁' : ι₁ ≫ b' = f ≫ G.hom) (h : b ≫ F.hom = b' ≫ F.hom) :
    MapEdge.cls b b₀ b₁ = MapEdge.cls b' b₀' b₁' := by
  obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (b ≫ F.hom) (by rw [← Category.assoc, b₀] : _ = g ≫ F.hom)
        (by rw [← Category.assoc, b₁] : _ = (f ≫ G.hom) ≫ F.hom) ≫
      MapEdge.cls ((f ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _) (adj.ι₁_whisker_counit _))
  exact (adj.cls_transpose a₀ a₁ b₀ b₁ ha.symm).symm.trans (adj.cls_transpose a₀ a₁ b₀' b₁'
    ((congrArg (· ≫ _) (MapEdge.cls_congr h.symm)).trans ha.symm))

end InfinityCat.Adjunction

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

variable {θ θ' : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}

/-- Two natural maps to the reduced components are equal on `π₀`. -/
theorem IsReductionTransformation.comp_piZero_eq (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') : θ ≫ piZero k = θ' ≫ piZero k := by
  refine cylinder_hom_ext (by rw [← Category.assoc, ← Category.assoc, hθ.1, hθ'.1])
    (by rw [← Category.assoc, ← Category.assoc, hθ.2.1, hθ'.2.1]) fun A => ?_
  have h := congrArg Edge.edge (nerve.homEquiv.injective (reductionClass_unique hθ hθ' A))
  have e : (animatedAlgebras k).σ 0 A = (SSet.const A : Δ[1] ⟶ animatedAlgebras k).app _
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) := (SSet.yonedaEquiv_const_one _).symm
  rw [e]
  exact h

/-- **Two natural maps `A → (π₀ A)_red` are homotopic**: they are the same arrow of the homotopy
category of endofunctors of animated algebras. -/
theorem IsReductionTransformation.cls_eq (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') :
    MapEdge.cls θ hθ.1 hθ.2.1 = MapEdge.cls θ' hθ'.1 hθ'.2.1 := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  exact adj.cls_eq_of_comp_eq (f := reducedPiZero k) hθ.1 hθ.2.1 hθ'.1 hθ'.2.1
    (hθ.comp_piZero_eq hθ')

end animatedAlgebras

namespace Prestack

/-- **Two natural maps to the de Rham prestack are naturally equivalent** over animated
algebras. -/
theorem IsToDeRham.areNaturallyEquivalentOver {Y : Prestack k} {η η' : Y ⟶ deRham Y}
    (hη : IsToDeRham η) (hη' : IsToDeRham η') :
    AreNaturallyEquivalentOver (deRham Y).proj (Hom.points η) (Hom.points η') := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨θ, hθ, H, hH, h₀, h₁⟩ := hη
  obtain ⟨θ', hθ', H', hH', h₀', h₁'⟩ := hη'
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff θ (fst _ _ ≫ animatedAlgebras.reducedPoints k)
    θ' hθ.1 hθ.2.1 (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) hθ'.1 hθ'.2.1).1 (by
      rw [MapEdge.cls_fst]
      exact (Category.comp_id _).trans (hθ.cls_eq hθ'))
  have face : ∀ (i : Fin 3) (t : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k),
      (animatedAlgebras k ◁ stdSimplex.δ i) ≫ σ = t →
        (Y.points ◁ stdSimplex.δ i) ≫ (Y.proj ▷ Δ[2]) ≫ σ = Y.proj ▷ Δ[1] ≫ t := fun i t ht => by
    rw [whisker_exchange_assoc, ht]
  have hend : (ι₁ ≫ H) ≫ Y.proj = Y.proj ≫ animatedAlgebras.reducedPoints k := by
    rw [Category.assoc, hH, ι₁_comp_assoc, hθ.2.1]
  obtain ⟨L, hL, L₂, L₀⟩ := Y.property.exists_triangle_lift_one ((Y.proj ▷ Δ[2]) ≫ σ) H
    (fst _ _ ≫ ι₁ ≫ H) (hH.trans (face 2 _ s₂).symm) (by
      rw [face 0 _ s₀, whiskerRight_fst_assoc, ← hend]
      simp only [Category.assoc]) (ι₀_fst_assoc _ _).symm
  have key := LanglandsSpectral.areNaturallyEquivalentOver_ι₁_comp Y.property
    (H := (Y.points ◁ stdSimplex.δ 1) ≫ L) (M := H') (g := Y.proj ▷ Δ[1] ≫ θ') (by
      rw [Category.assoc, hL, face 1 _ s₁]) hH' (by
      rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, L₂, h₀, h₀']
      exact Y.property.areNaturallyEquivalentOver (fst _ _) (ι₀_fst _) (ι₁_fst _) rfl)
  rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, L₀, ι₁_fst_assoc] at key
  obtain ⟨-, h, e₀, e₁, hq, -⟩ := key
  have sq := isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)
  have hη : ∀ {ζ : Y ⟶ deRham Y}, Hom.points ζ ≫ (fibreProduct Y.proj
      (animatedAlgebras.reducedPoints k)).ι ≫ snd _ _ = Y.proj := fun {ζ} => Hom.points_proj ζ
  have w : h ≫ Y.proj = (fst _ _ ≫ Y.proj) ≫ animatedAlgebras.reducedPoints k := by
    rw [Category.assoc, ← hend]
    exact hq
  refine (deRham Y).property.areNaturallyEquivalentOver (sq.lift h (fst _ _ ≫ Y.proj) w)
    (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg _ (sq.lift_fst _ _ w)).trans (e₀.trans h₁))
  · exact (Category.assoc _ _ _).trans ((congrArg _ (sq.lift_snd _ _ w)).trans
      ((ι₀_fst_assoc _ _).trans hη.symm))
  · exact (Category.assoc _ _ _).trans ((congrArg _ (sq.lift_fst _ _ w)).trans (e₁.trans h₁'))
  · exact (Category.assoc _ _ _).trans ((congrArg _ (sq.lift_snd _ _ w)).trans
      ((ι₁_fst_assoc _ _).trans hη.symm))
  · exact (sq.lift_snd _ _ w).trans (congrArg (fst _ _ ≫ ·) (Hom.points_proj η).symm)

end Prestack

end DerivedGeometry
