import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexDescent
import Canon.Lemmas.InfinityCat.AbelianCones.AugmentedTotalization

/-!
# Augmented diagrams of modules along a faithfully flat map

Let a coherent diagram of modules on the simplices with an initial object adjoined have pushouts
of homology rings of degree zero along the first vertex and the first coface, a faithfully flat
map from the initial object to `⦋0⦌`, and base change on homology along the first cofaces and
along that map.  Then the cones of the elements at the initial object are a quasi-isomorphism on
vertices.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.augmentationSystem`: the descent system over the initial ring;
* `DerivedGeometry.ModuleDiagram.isQuasiIsoAtVertices_apexConeMap`.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (D : ModuleDiagram k (WithInitial SmallSimplex.{u}))

/-- The arrow from the initial object to a simplex. -/
abbrev augmentationArrow (Δ : SimplexCategory) :
    (WithInitial.star : WithInitial SmallSimplex.{u}) ⟶ WithInitial.of (AsSmall.up.obj Δ) :=
  WithInitial.starInitial.to _

/-- The first coboundary vanishes on the image of the augmentation. -/
theorem homologyCoboundary_homologyMap_augmentationArrow (e : ℤ)
    (a : D.homologyGroup WithInitial.star e) :
    D.homologyCoboundary WithInitial.incl e 0 (D.homologyMap (augmentationArrow ⦋0⦌) e a) = 0 := by
  have hi : ∀ i : Fin 2, D.homologyMap (simplexArrow WithInitial.incl (SimplexCategory.δ i)) e
      (D.homologyMap (augmentationArrow ⦋0⦌) e a) =
        D.homologyMap (augmentationArrow ⦋1⦌) e a := fun i =>
    (D.homologyMap_comp _ _ e a).symm.trans
      (congrArg (fun g => D.homologyMap g e a) (WithInitial.starInitial.hom_ext _ _))
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ((Fin.sum_univ_two _).trans ?_)
  show (-1 : ℤ) ^ 0 • D.homologyMap
      (simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin 2))) e _ +
    (-1 : ℤ) ^ 1 • D.homologyMap
      (simplexArrow WithInitial.incl (SimplexCategory.δ (1 : Fin 2))) e _ = 0
  rw [hi, hi]
  exact (congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)).trans (add_neg_cancel _)

variable
  (hpush : ∀ n : ℕ, IsPushout (CommRingCat.ofHom (D.zeroMap (augmentationArrow ⦋0⦌)))
    (CommRingCat.ofHom (D.zeroMap (augmentationArrow ⦋n⦌)))
    (CommRingCat.ofHom (D.zeroMap (simplexArrow WithInitial.incl (firstVertex (n + 1)))))
    (CommRingCat.ofHom
      (D.zeroMap (simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin (n + 2)))))))
  (hδ : ∀ (n : ℕ) (e : ℤ), (D.homologyMap
    (simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin (n + 2)))) e).IsSemilinearBaseChange)

/-- The descent system over the homology ring at the initial object. -/
noncomputable def augmentationSystem :
    D.DescentSystem WithInitial.incl (D.zeroRing WithInitial.star) where
  scalars Δ := D.zeroMap (augmentationArrow Δ)
  zeroMap_scalars _ r := (D.zeroMap_comp _ _ r).symm.trans
    (congrArg (fun g => D.zeroMap g r) (WithInitial.starInitial.hom_ext _ _))
  isPushout := hpush
  isSemilinearBaseChange_δ_zero := hδ

include hpush hδ

/-- The cones of the elements at the initial object are a quasi-isomorphism on vertices. -/
theorem isQuasiIsoAtVertices_apexConeMap
    (hff : (D.zeroMap (augmentationArrow ⦋0⦌)).FaithfullyFlat)
    (hstar : ∀ e : ℤ, (D.homologyMap (augmentationArrow ⦋0⦌) e).IsSemilinearBaseChange) :
    IsQuasiIsoAtVertices D.complex.apexConeMap := by
  let F : SmallSimplex.{u} ⥤ WithInitial SmallSimplex.{u} := WithInitial.incl
  let h := D.augmentationSystem hpush hδ
  have hexact := fun e => h.exact_of_isSemilinearBaseChange
    (D.homologyMap (augmentationArrow ⦋0⦌) e) hff (hstar e) (D.homologyCoboundary_homologyMap_augmentationArrow e)
  refine AbComplex.isQuasiIsoAtVertices_apexConeMap D.complex D.isFillable_valueComplex
    (h.hasExactVertexHomology hff) (fun e z hz hy => ?_) fun e z hz hy => ?_
  · obtain ⟨c, rfl⟩ := D.exists_vertexCycle_eq _ e z hz
    obtain ⟨y, hy⟩ := hy
    refine (D.exists_d_eq_vertexCycle_iff _ e c).2 ((hexact e).1 ?_)
    exact ((D.exists_d_eq_vertexCycle_iff _ e _).1
      ⟨y, hy.trans (D.edgeAct_vertexCycle (augmentationArrow ⦋0⦌) e c)⟩).trans
        (map_zero _).symm
  · obtain ⟨c, rfl⟩ := D.exists_vertexCycle_eq _ e z hz
    obtain ⟨y, hy⟩ := hy
    have h0 : D.homologyCoboundary F e 0 (QuotientAddGroup.mk c) = 0 :=
      (D.mk_cycleCoboundary F e 0 c).symm.trans ((D.exists_d_eq_vertexCycle_iff _ e _).1
        ⟨y, hy.trans (D.comap_vertexCoboundary_vertexCycle F e 0 c)⟩)
    obtain ⟨a, ha⟩ := (hexact e).2 _ h0
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨D.vertexCycle _ e b, D.differential_vertexCycle _ e b, ?_⟩
    obtain ⟨w, hw⟩ := (D.exists_d_eq_vertexCycle_iff _ e (c - DGModule.cyclesMapAlong
      (SemifreePair.algMap (D.arrow (augmentationArrow ⦋0⦌)))
      (DGModuleOver.Hom.map (D.arrow (augmentationArrow ⦋0⦌))) e b)).2
        ((QuotientAddGroup.mk_sub _ _ _).trans (sub_eq_zero.2 ha.symm))
    exact ⟨w, hw.trans ((map_sub (D.vertexCycle _ e) _ _).trans
      (congrArg (_ - ·) (D.edgeAct_vertexCycle (augmentationArrow ⦋0⦌) e b).symm))⟩

end DerivedGeometry.ModuleDiagram
