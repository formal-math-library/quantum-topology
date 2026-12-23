import Canon.DerivedGeometry.DG.CoherentModules
import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.DerivedGeometry.DGModule.CoherentVertices
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.CompactTriangulated

/-!
# Maps between the images of coherent modules

Let `j` be a fully faithful map of the coherent modules over `R` to a quasicategory `C` with
additive homotopy category and `Ψ` a map back to all modules which extends the inclusion.  Then
the maps in the homotopy category of `C` between the images of two coherent semifree modules are
the homotopy classes of chain maps of degree zero, composed as chain maps, and `Ψ` carries the
image of a module to the module.

## Main results

* `DerivedGeometry.valueClass`, with `valueClass_comp`, `valueClass_id`.
* `DerivedGeometry.exists_valueClass_eq`, `DerivedGeometry.valueClass_eq_zero_iff`.
* `DerivedGeometry.exists_valueIso`: the images under `Ψ`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homCycles homComp homId)

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {C : SSet.{u + 1}} (j : coherentModules R ⟶ C) {P Q S : SemifreeModule R.1.obj}
  (hP : P.toDGModule.IsCoherent) (hQ : Q.toDGModule.IsCoherent) (hS : S.toDGModule.IsCoherent)

/-- The class of a chain map, among coherent modules. -/
abbrev coherentClass (c : homCycles P.toDGModule Q.toDGModule 0) :
    HomotopyCategory.mk (V := (truncation 2).obj (coherentModules R : SSet.{u + 1}))
      (coherentVertex P hP) ⟶ HomotopyCategory.mk (coherentVertex Q hQ) :=
  HomotopyCategory.homMk (coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ)
    (chainMapEdge (R := R) c)).toTruncated

/-- The image of the class of a chain map. -/
abbrev valueClass (c : homCycles P.toDGModule Q.toDGModule 0) :
    hoObj (j.app _ (coherentVertex P hP)) ⟶ hoObj (j.app _ (coherentVertex Q hQ)) :=
  (mapHomotopyCategory ((truncation 2).map j)).map (coherentClass hP hQ c)

/-- The class of a composite. -/
theorem coherentClass_comp (c : homCycles P.toDGModule Q.toDGModule 0)
    (d : homCycles Q.toDGModule S.toDGModule 0) :
    coherentClass hP hQ c ≫ coherentClass hQ hS d =
      coherentClass hP hS ⟨d.1.comp c.1, DGModule.comp_mem_homCycles (add_zero 0) d.2 c.2⟩ := by
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  exact (mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))).map_injective
    (((mapHomotopyCategory _).map_comp _ _).trans (homMk_chainMapEdge_comp c d))

/-- The image of a composite. -/
theorem valueClass_comp (c : homCycles P.toDGModule Q.toDGModule 0)
    (d : homCycles Q.toDGModule S.toDGModule 0) :
    valueClass j hP hQ c ≫ valueClass j hQ hS d =
      valueClass j hP hS ⟨d.1.comp c.1, DGModule.comp_mem_homCycles (add_zero 0) d.2 c.2⟩ :=
  ((mapHomotopyCategory _).map_comp _ _).symm.trans
    (congrArg _ (coherentClass_comp hP hQ hS c d))

/-- The image of the identity. -/
theorem valueClass_id :
    valueClass j hP hP (homCycleOfHom (𝟙 P.toDGModule)) =
      𝟙 (hoObj (j.app _ (coherentVertex P hP))) := by
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  refine (congrArg (mapHomotopyCategory ((truncation 2).map j)).map ?_).trans
    ((mapHomotopyCategory _).map_id _)
  exact (mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))).map_injective
    (homMk_chainMapEdge_id.trans ((mapHomotopyCategory
      ((truncation 2).map (coherentModulesIncl R))).map_id
        (HomotopyCategory.mk (coherentVertex P hP))).symm)

/-- Every map between images of coherent modules is the image of a chain map. -/
theorem exists_valueClass_eq [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})]
    (hff : SSet.Quasicategory.IsFullyFaithful j)
    (a : hoObj (j.app _ (coherentVertex P hP)) ⟶ hoObj (j.app _ (coherentVertex Q hQ))) :
    ∃ c, valueClass j hP hQ c = a := by
  have := quasicategory_moduleCategory R
  obtain ⟨E, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨e, he⟩ := exists_homMk_map_eq_of_isFullyFaithful hff
    (x := coherentVertex P hP) (y := coherentVertex Q hQ) E
  obtain ⟨c, hc⟩ := exists_chainMapEdge_eq (e.map (coherentModulesIncl R))
  refine ⟨c, Eq.trans ?_ he⟩
  have : coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ)
      (chainMapEdge (R := R) c) = e :=
    SSet.Edge.ext (Subtype.ext (congrArg SSet.Edge.edge hc.symm :))
  rw [valueClass, coherentClass, this]
  rfl

variable {j}

/-- An extension of the inclusion carries images to modules, naturally. -/
theorem exists_valueIso {Ψ : C ⟶ moduleCategory R}
    (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R)) :
    ∃ γ : ∀ x : (coherentModules R : SSet.{u + 1}) _⦋0⦌,
        (mapHomotopyCategory ((truncation 2).map Ψ)).obj (hoObj (j.app _ x)) ≅ hoObj x.1,
      ∀ (x y : (coherentModules R : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x y),
        (mapHomotopyCategory ((truncation 2).map Ψ)).map
            ((mapHomotopyCategory ((truncation 2).map j)).map
              (HomotopyCategory.homMk e.toTruncated)) ≫ (γ y).hom =
          (γ x).hom ≫ HomotopyCategory.homMk (e.map (coherentModulesIncl R)).toTruncated := by
  have := quasicategory_moduleCategory R
  obtain ⟨h, h₀, h₁, hh⟩ := hψ
  have hinv := (MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 hh
  exact ⟨fun x => @asIso _ _ _ _ _ (hinv x), fun x y e => (homMk_component_square h h₀ h₁ e).symm⟩

variable [Algebra ℚ k] [Preadditive (hoFunctor.obj C)] {Ψ : C ⟶ moduleCategory R}
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))

include hψ

omit [Preadditive (hoFunctor.obj C)] in
/-- Homotopic chain maps have equal images, and conversely. -/
theorem valueClass_eq_iff {c c' : homCycles P.toDGModule Q.toDGModule 0} :
    valueClass j hP hQ c = valueClass j hP hQ c' ↔ homClass c = homClass c' := by
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  refine ⟨fun h => ?_, fun h => congrArg (mapHomotopyCategory ((truncation 2).map j)).map ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_valueIso hψ
    refine homMk_chainMapEdge_eq_iff.1 ((cancel_epi (γ (coherentVertex P hP)).hom).1 ?_)
    exact (hγ _ _ _).symm.trans
      ((congrArg (fun t => (mapHomotopyCategory ((truncation 2).map Ψ)).map t ≫ _) h).trans
        (hγ _ _ _))
  · exact (mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))).map_injective
      (homMk_chainMapEdge_eq_iff.2 h)

/-- The image of a chain map is zero exactly when it is null homotopic. -/
theorem valueClass_eq_zero_iff [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})]
    (hff : SSet.Quasicategory.IsFullyFaithful j)
    {c : homCycles P.toDGModule Q.toDGModule 0} :
    valueClass j hP hQ c = 0 ↔ homClass c = 0 := by
  suffices h0 : valueClass j hP hQ 0 = 0 from
    ⟨fun h => ((valueClass_eq_iff hP hQ hψ).1 (h.trans h0.symm)).trans
      (QuotientAddGroup.mk_zero _),
    fun h => ((valueClass_eq_iff hP hQ hψ).2 (h.trans (QuotientAddGroup.mk_zero _).symm)).trans h0⟩
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun i : PEmpty.{u + 1} => (i.elim : SemifreeModule R.1.obj)
  have hZ : ∀ x : Z.toDGModule.carrier, x = 0 := fun x =>
    Finsupp.ext fun b => ((b : Σ _ : PEmpty.{u + 1}, _).1).elim
  have hZc : Z.toDGModule.IsCoherent :=
    ⟨⟨0, 0, fun n _ x _ => by rw [hZ x]; exact zero_mem _⟩,
      fun n => ⟨∅, by simp, fun x _ => by rw [hZ x]; exact zero_mem _⟩⟩
  have hz : IsZero (hoObj (j.app _ (coherentVertex Z hZc)) : hoFunctor.obj C) := by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨d, hd⟩ := exists_valueClass_eq (j := j) hZc hZc hff
      (0 : (hoObj (j.app _ (coherentVertex Z hZc)) : hoFunctor.obj C) ⟶ _)
    refine ((valueClass_id j hZc).symm.trans ?_).trans hd
    exact (valueClass_eq_iff hZc hZc hψ).2 (congrArg homClass
      (Subtype.ext (AddMonoidHom.ext fun x => (hZ _).trans (hZ _).symm)))
  rw [show (0 : homCycles P.toDGModule Q.toDGModule 0) =
      ⟨(0 : homCycles Z.toDGModule Q.toDGModule 0).1.comp
        (0 : homCycles P.toDGModule Z.toDGModule 0).1, DGModule.comp_mem_homCycles (add_zero 0)
          (0 : homCycles Z.toDGModule Q.toDGModule 0).2 (0 : homCycles P.toDGModule Z.toDGModule 0).2⟩
    from Subtype.ext (AddMonoidHom.ext fun _ => rfl), ← valueClass_comp j hP hZc hQ]
  exact (congrArg (· ≫ valueClass j hZc hQ 0) (hz.eq_of_tgt _ 0)).trans zero_comp

end DerivedGeometry

end
