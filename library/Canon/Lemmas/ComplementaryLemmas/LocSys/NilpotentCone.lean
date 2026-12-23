import Canon.Lemmas.LanglandsTheory.LocalSystem.ConeTrivialGroup
import Canon.RepresentationTheory.GeometricLanglands.SpectralCategory

/-!
# The nilpotent cone of local systems on spaces and schemes

For a smooth group in characteristic zero the zero section of the singularities of the stack of local
systems is nilpotent.  For the trivial group the stack is the point, on any space and on any scheme.

## Main results

* `GeometricLanglands.LocSysSingularSupport.zeroSection_subset_nilp`: the zero section is nilpotent.
* `ComplementaryLemmas.LocSys.exists_trivialGroup`: the trivial group, with a smooth point at which the cone
  is everything and not empty.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (K : SSet.{u + 1})

/-- The map of mapping stacks of an identity is the identity. -/
theorem mappingStack.map_id (X : Prestack k) : mappingStack.map K (𝟙 X) = 𝟙 (mappingStack K X) := by
  refine ObjectProperty.hom_ext _ (InfinityCat.fibrewisePower.hom_ext ?_)
  refine (InfinityCat.fibrewisePower.lift_ev (K := K) (X := X.obj)
    (T := InfinityCat.fibrewisePower K X.obj) (InfinityCat.fibrewisePower.ev K X.obj ≫ 𝟙 _)
    (by rw [Category.comp_id, InfinityCat.fibrewisePower.ev_hom])).trans ?_
  exact (Category.comp_id _).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (whiskerLeft_id _ _).symm))

/-- Maps to the point form the point. -/
theorem isIso_mappingStack_point_proj : IsIso (mappingStack K (point k)).proj :=
  MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
    (InfinityCat.fibrewisePower.isPullback K (Over.mk (𝟙 (animatedAlgebras k))))
    (inferInstanceAs (IsIso ((ihom K).map (𝟙 (animatedAlgebras k)))))

end DerivedGeometry.Prestack

namespace GeometricLanglands

variable {k : Type u} [Field k] (T : LocSysDomain k)

/-- Composition with the identity changes no local system. -/
theorem LocSysDomain.localSystemsMap_id (Z : Prestack k) :
    T.localSystemsMap (𝟙 Z) = 𝟙 (T.localSystems Z) :=
  match T with
  | .betti _ => mappingStack.map_id _ Z
  | .deRham X => LanglandsStatement.localSystemsMap_id X

/-- Local systems with values in the point form the point. -/
theorem LocSysDomain.isIso_localSystems_point_proj : IsIso (T.localSystems (Prestack.point k)).proj :=
  match T with
  | .betti _ => isIso_mappingStack_point_proj _
  | .deRham X => LanglandsTheory.isIso_localSystems_point_proj X

variable {T} [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

omit [IsAlgClosed k] [CharZero k] in
/-- Over the identity of the group each smooth point of the stack of local systems maps to itself, by
the identity of its algebra. -/
theorem LocSysSingularSupport.exists_edge_id (D : LocSysSingularSupport T H)
    (y : (smoothPoints D.loc : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : SSet.Edge y.1 ((dgPointsMap (T.localSystemsMap (𝟙 D.BG))).app _ y.1),
      (algebraEdge (𝟙 (algebraOf ((smoothPoints.algebra D.loc).app _ y)).1)).edge =
        (dgPoints.algebra D.loc).app _ e.edge := by
  have hid : (dgPointsMap (T.localSystemsMap (𝟙 D.BG))).app _ y.1 = y.1 := by
    rw [T.localSystemsMap_id]
    exact Subtype.ext rfl
  refine ⟨(SSet.Edge.id y.1).ofEq rfl hid.symm, ?_⟩
  let R := algebraOf ((smoothPoints.algebra D.loc).app _ y)
  have hv : algebraVertex R = (dgPoints.algebra D.loc).app _ y.1 :=
    (CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra D.loc).app _ y.1)).symm
  rw [algebraEdge_id_edge, SSet.Edge.id_edge, hv]
  refine (SSet.σ_naturality_apply (dgPoints.algebra D.loc) (n := 0) 0 y.1).trans ?_
  exact congrArg ((dgPoints.algebra D.loc).app _) (SSet.Edge.id_edge _).symm

/-- For a smooth group the zero section of the singularities is nilpotent. -/
theorem LocSysSingularSupport.zeroSection_subset_nilp [Algebra.Smooth k H]
    (D : LocSysSingularSupport T H) (y : (smoothPoints D.loc : SSet.{u + 1}) _⦋0⦌) :
    DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra D.loc).app _ y)).1 ⊆ D.nilp y := by
  refine fun p hp => SupportCondition.subset_ofCharts _ ?_
  obtain ⟨J, hJ⟩ := HopfAlgebra.exists_minimal_isSmoothConnected_isSolvable k H
  let R := algebraOf ((smoothPoints.algebra D.loc).app _ y)
  obtain ⟨x, hx⟩ := DG.exists_annihilatesImage_of_mem_zeroSectionLocus (𝟙 R.1) hp
    (q := PrimeSpectrum.comap (algebraMap _ _) p) (by rw [CommDGAlgCat.zeroHomologyMap_id]; rfl)
  obtain ⟨e, he⟩ := D.exists_edge_id y
  refine ⟨H, inferInstance, inferInstance, BialgHom.id k H, D, 𝟙 D.BG,
    ⟨fun a => ⟨a, rfl⟩, J, hJ, fun a ha => ?_⟩, isInducedClassifyingMap_id D.η, y, e, 𝟙 R.1, x, he, hx⟩
  obtain rfl : a = 0 := ha
  exact zero_mem J

variable (T) in
/-- **The trivial group.**  At some smooth point of its local systems there are singular codirections,
and all of them are nilpotent and in the zero section. -/
theorem LocSysSingularSupport.exists_trivialGroup :
    ∃ (D : LocSysSingularSupport T k) (y : (smoothPoints D.loc : SSet.{u + 1}) _⦋0⦌),
      D.nilp y = Set.univ ∧
        DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra D.loc).app _ y)).1 = Set.univ ∧
          (D.nilp y).Nonempty := by
  obtain ⟨η, hη⟩ := LanglandsTheory.exists_isClassifyingStack_trivial (k := k)
  let D : LocSysSingularSupport T k := ⟨Prestack.point k, η, hη⟩
  obtain ⟨y, hy⟩ := LanglandsTheory.exists_smoothPoint_ground k D.loc T.isIso_localSystems_point_proj
  have hR : algebraOf ((smoothPoints.algebra D.loc).app _ y) = groundSemifree k :=
    (congrArg algebraOf hy).trans rfl
  have key : ∀ S, S = groundSemifree k → DG.zeroSectionLocus S.1 = Set.univ ∧
      (DG.zeroSectionLocus S.1).Nonempty := by
    rintro _ rfl
    exact ⟨LanglandsTheory.zeroSectionLocus_ground_eq_univ k,
      LanglandsTheory.exists_mem_zeroSectionLocus_ground k⟩
  obtain ⟨hz, hne⟩ := key _ hR
  have hsub := D.zeroSection_subset_nilp y
  exact ⟨D, y, Set.eq_univ_of_univ_subset (hz ▸ hsub), hz, hne.mono hsub⟩

end GeometricLanglands

end
