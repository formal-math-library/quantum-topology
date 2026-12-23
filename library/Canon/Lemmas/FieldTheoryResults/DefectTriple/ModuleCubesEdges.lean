/-
Products of families of intervals with families of cubes keep coCartesian edges.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CubeRenaming
import Canon.Lemmas.FieldTheoryResults.DefectTriple.IntervalCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian

/-!
# CoCartesian pairs go to coCartesian edges

Left modules times cubes are unions of cubes.  A coCartesian morphism of families of module
colours multiplies nothing and a coCartesian morphism of families of unions of cubes is bijective
on cubes, so their product is bijective on cubes and hence coCartesian.

## Main results

* `FieldTheoryResults.DefectTriple.PairingData.nerveProd_app_edge`
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_moduleCubes`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.OperadicNerve ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace PairingData

universe u

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {D : Type (u + 1)} [Category.{u} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {E : Type (u + 1)} [Category.{u} E] [∀ X Y : E, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {U' : D ⥤ Type u} {W : E ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hE : ∀ X Y Z : E, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The product of two edges is the edge of the product. -/
theorem nerveProd_app_edge (P : PairingData U U' W) {X X' : Fam U hC} {Y Y' : Fam U' hD}
    (F : X ⟶ X') (G : Y ⟶ Y') :
    (P.nerveProd (hE := hE)).app (op ⦋1⦌) ((edge F, edge G) :
        (OperadicNerve U hC ⊗ OperadicNerve U' hD) _⦋1⦌) = edge (P.famHom F G) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  have h : (CoherentNerve.underlying (P.prodSimplex (hE := hE) (edge F) (edge G))).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      P.famHom F G := by
    rw [CoherentNerve.underlying_map, Fam.homEquiv'_symm_eq]
    change P.famHom _ _ = _
    refine congrArg₂ P.famHom ?_ ?_
    · refine Eq.trans ?_ (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ F) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
      change _ = (CoherentNerve.underlying (edge F)).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
      refine Eq.trans ?_ ((CoherentNerve.underlying_map (edge F) _).trans
        (Fam.homEquiv'_symm_eq _)).symm
      rfl
    · refine Eq.trans ?_ (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ G) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
      change _ = (CoherentNerve.underlying (edge G)).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
      refine Eq.trans ?_ ((CoherentNerve.underlying_map (edge G) _).trans
        (Fam.homEquiv'_symm_eq _)).symm
      rfl
  exact congrArg (fun k => edge k) h

end PairingData

variable {d : ℕ} {X X' : HalfIntervals.Families} {Y Y' : CubeObj.Families d}

/-- Forgetting the half open cubes, on families. -/
abbrev forgetFamilies (d : ℕ) : OperadicNerve.Fam (HalfCubes.points d)
    (HalfCubes.continuous_comp (d := d)) ⥤ CubeObj.Families (d + 1) :=
  familyFunctor HalfCubes.keepsDisjoint_forget

/-- The interval and the cube of a cube of a product. -/
def splitCube (X : HalfIntervals.Families) (Y : CubeObj.Families d)
    (p : Cubes ((forgetFamilies d).obj ((intervalCubes d).famObj X Y))) :
    HalfIntervals.Pts X × Cubes Y :=
  (⟨(finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1⟩,
    ⟨(finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2⟩)

/-- Cubes of a product are pairs of an interval and a cube. -/
theorem bijective_splitCube (X : HalfIntervals.Families) (Y : CubeObj.Families d) :
    Function.Bijective (splitCube X Y) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl : z = z' := finProdFinEquiv.symm.injective
      (Prod.ext (congrArg Sigma.fst h₁) (congrArg Sigma.fst h₂))
    exact congrArg (Sigma.mk z) (finProdFinEquiv.symm.injective
      (Prod.ext (eq_of_heq (Sigma.mk.inj h₁).2) (eq_of_heq (Sigma.mk.inj h₂).2)))
  · rintro ⟨⟨i, c⟩, ⟨a, e⟩⟩
    obtain ⟨z, hz⟩ := finProdFinEquiv.symm.surjective (i, a)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz.symm
    obtain ⟨w, hw⟩ := finProdFinEquiv.symm.surjective (c, e)
    refine ⟨⟨z, w⟩, Prod.ext ?_ ?_⟩
    · exact congrArg (Sigma.mk _) (congrArg Prod.fst hw)
    · exact congrArg (Sigma.mk _) (congrArg Prod.snd hw)

/-- The target of a cube of a product is the pair of the targets. -/
theorem splitCube_cubeTarget (F : X ⟶ X') (G : Y ⟶ Y')
    (p : Cubes ((forgetFamilies d).obj ((intervalCubes d).famObj X Y))) :
    (cubeTarget ((forgetFamilies d).map ((intervalCubes d).famHom F G)) p).map (splitCube X' Y') =
      (HalfIntervals.pointTarget F (splitCube X Y p).1).bind fun t =>
        (cubeTarget G (splitCube X Y p).2).map (Prod.mk t) := by
  obtain ⟨z, w⟩ := p
  change Option.map _ (Sum.elim _ _ (componentMap (U' := CubeObj.points (d + 1))
    (hC' := CubeObj.continuous_comp (n := d + 1))
    (X := (intervalCubes d).famObj (hE := HalfCubes.continuous_comp (d := d)) X Y)
    (Y := (intervalCubes d).famObj X' Y') (i := z) (HalfCubes.forget d)
    ((intervalCubes d).slot F G (finProdFinEquiv.symm z)))) = _
  rcases hF : F.1 (finProdFinEquiv.symm z).1 with u | ⟨j, f⟩
  · simp [PairingData.slot, hF, componentMap, splitCube, HalfIntervals.pointTarget]
    rfl
  · rcases hG : G.1 (finProdFinEquiv.symm z).2 with u | ⟨b, g⟩
    · simp [PairingData.slot, hF, hG, componentMap, splitCube, cubeTarget]
      rfl
    · rw [(intervalCubes d).slot_of_eq hF hG]
      simp only [componentMap, splitCube, Option.map_some,
        (HalfIntervals.pointTarget_of_eq hF _).1, cubeTarget_of_eq hG, Option.bind_some, id_eq]
      refine congrArg some ?_
      obtain ⟨z', hz'⟩ := finProdFinEquiv.symm.surjective (j, b)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz'.symm
      have key : ∀ (q : Fin (X'.1 * Y'.1))
          (hq : (intervalCubes d).member X' Y' (finProdFinEquiv.symm z') =
            (intervalCubes d).member X' Y' (finProdFinEquiv.symm q)), q = z' →
          splitCube X' Y' ⟨q, rectTarget (((HalfCubes.forget d).map
              ((intervalCubes d).map f g ≫ eqToHom hq)).1) w⟩ =
            (⟨(finProdFinEquiv.symm z').1, HalfCubes.target f (finProdFinEquiv.symm w).1⟩,
              ⟨(finProdFinEquiv.symm z').2, rectTarget g.1 (finProdFinEquiv.symm w).2⟩) := by
        rintro q hq rfl
        have ht : rectTarget ((HalfCubes.forget d).map
            ((intervalCubes d).map f g ≫ eqToHom hq)).1 w = pairTarget f g w :=
          (congrArg (fun φ => rectTarget ((HalfCubes.forget d).map φ).1 w)
            (Category.comp_id ((intervalCubes d).map f g))).trans (target_pairMap f g w)
        refine (congrArg (fun t => splitCube X' Y' ⟨q, t⟩) ht).trans ?_
        exact Prod.ext
          (congrArg (Sigma.mk _) (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)))
          (congrArg (Sigma.mk _) (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)))
      exact key _ _ (finProdFinEquiv.apply_symm_apply z')

/-- The product of a morphism bijective on intervals with one bijective on cubes is bijective on
cubes. -/
theorem existsUnique_cubeTarget_famHom (F : X ⟶ X') (G : Y ⟶ Y')
    (hF : ∀ t, ∃! p, HalfIntervals.pointTarget F p = some t)
    (hG : ∀ q, ∃! p, cubeTarget G p = some q)
    (q : Cubes ((forgetFamilies d).obj ((intervalCubes d).famObj X' Y'))) :
    ∃! p, cubeTarget ((forgetFamilies d).map ((intervalCubes d).famHom F G)) p = some q := by
  obtain ⟨s, hs, hsu⟩ := hF (splitCube X' Y' q).1
  obtain ⟨r, hr, hru⟩ := hG (splitCube X' Y' q).2
  obtain ⟨p, hp⟩ := (bijective_splitCube X Y).2 (s, r)
  refine ⟨p, Option.map_injective (bijective_splitCube X' Y').1 ?_, fun p' hp' =>
    (bijective_splitCube X Y).1 (Eq.trans ?_ hp.symm)⟩
  · rw [splitCube_cubeTarget, hp]
    simp [hs, hr]
  · have h := (splitCube_cubeTarget F G p').symm.trans (congrArg (Option.map _) hp')
    obtain ⟨t, ht, htc⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, hcq⟩ := Option.map_eq_some_iff.1 htc
    exact Prod.ext (hsu _ (ht.trans (congrArg some (congrArg Prod.fst hcq))))
      (hru _ (hc.trans (congrArg some (congrArg Prod.snd hcq))))

/-- A lift of a coCartesian morphism of module colours to a morphism of families of intervals is
bijective on intervals. -/
theorem existsUnique_pointTarget {A B : ModuleFamily.{1}} (f : A ⟶ B)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f))
    {F : HalfIntervals.intervals A ⟶ HalfIntervals.intervals B}
    (hF : HalfIntervals.pointTarget F = HalfIntervals.pointTarget (HalfIntervals.slots f))
    (t : HalfIntervals.Pts (HalfIntervals.intervals B)) :
    ∃! p, HalfIntervals.pointTarget F p = some t := by
  have hS := (HalfIntervals.represents_slots f).2.1
  obtain ⟨ι, hι⟩ := exists_fibre_singleton f hf
  obtain ⟨a, ha⟩ : ∃ a, f.1.1.fibre (HalfIntervals.ptsEquiv B t) = [a] := ⟨_, hι _⟩
  rw [hF]
  refine ⟨(HalfIntervals.ptsEquiv A).symm a, ?_, fun p hp => ?_⟩
  · exact (HalfIntervals.pointTarget_eq_of_mem (HalfIntervals.represents_slots f)
      (ha ▸ List.mem_singleton_self a)).trans
        (congrArg some ((HalfIntervals.ptsEquiv B).symm_apply_apply t))
  · have h := hS p
    rw [hp, Option.map_some] at h
    have hm := (f.1.1.mem_fibre _ _).2 h.symm
    rw [ha, List.mem_singleton] at hm
    rw [← hm, Equiv.symm_apply_apply]

variable {Λ : nerve ModuleFamily.{1} ⟶
  OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}

/-- A lift of the classes of operations sends a morphism to a morphism between the intervals
with the targets of its slots. -/
theorem exists_edge_of_lift (hΛ : Λ ≫ HalfIntervals.toClasses =
      nerveMap HalfIntervals.intervalClasses) {A B : ModuleFamily.{1}} (f : A ⟶ B) :
    ∃ F : HalfIntervals.intervals A ⟶ HalfIntervals.intervals B,
      Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = edge F ∧
        HalfIntervals.SameOrder F (HalfIntervals.slots f) := by
  obtain ⟨S, T, F, hF⟩ := exists_edge_eq (Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  have h : (HalfIntervals.toClasses).app (op ⦋1⦌) (edge F) =
      (nerveMap HalfIntervals.intervalClasses).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    rw [← hF]
    exact congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hΛ
  rw [HalfIntervals.toClasses, toNerve_app_edge, nerveMap_app_mk₁] at h
  obtain ⟨hS, hT, hFf⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  obtain rfl : S = HalfIntervals.intervals A := congrArg CategoryTheory.Quotient.as hS
  obtain rfl : T = HalfIntervals.intervals B := congrArg CategoryTheory.Quotient.as hT
  refine ⟨F, hF, (HalfIntervals.classOf_map_eq_iff _ _).1 ?_⟩
  exact hFf.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- **A coCartesian pair of a morphism of families of module colours and an edge of families of
unions of cubes goes to a coCartesian edge of cubes.** -/
theorem isCoCartesianEdge_moduleCubes
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (e : (nerve ModuleFamily.{1}) _⦋1⦌) (e' : (cubeFamilies.{1} d : SSet.{1}) _⦋1⦌)
    (he : IsCoCartesianEdge moduleEnvelope e)
    (he' : IsCoCartesianEdge (cubeFamilies.proj.{1} d) e') :
    IsCoCartesianEdge (proj (CubeObj.points (d + 1)) (CubeObj.continuous_comp (n := d + 1)))
      (((Λ ⊗ₘ (cubesAsNerve d).hom) ≫ (intervalCubes d).nerveProd
          (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map).app
          (op ⦋1⦌) (e, e')) := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨F, hF, hFf⟩ := exists_edge_of_lift hΛ f
  obtain ⟨Y, Y', G, hG⟩ := exists_edge_eq ((cubesAsNerve d).hom.app (op ⦋1⦌) e')
  have hG' : IsCoCartesianEdge (proj (CubeObj.points d) (CubeObj.continuous_comp (n := d)))
      (edge G) := by
    rw [← hG]
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso (fst := (cubesAsNerve d).inv)
      (g := 𝟙 _) (snd := proj (CubeObj.points d) (CubeObj.continuous_comp (n := d)))
      (f := cubeFamilies.proj.{1} d) ⟨?_⟩) ?_
    swap
    · rwa [← CategoryTheory.comp_apply, ← NatTrans.comp_app, (cubesAsNerve d).hom_inv_id]
    rw [Category.comp_id, cubesAsNerve, Iso.trans_inv, Iso.symm_inv,
      Iso.symm_inv, Category.assoc, RectFam.nerveIso_hom_comp_proj,
      CubeObj.nerveIso_hom_comp_proj]
  refine (congrArg (IsCoCartesianEdge (proj (CubeObj.points (d + 1))
    (CubeObj.continuous_comp (n := d + 1)))) ?_).mpr (isCoCartesianEdge_edge_of_existsUnique
      ((forgetFamilies d).map ((intervalCubes d).famHom F G))
      (existsUnique_cubeTarget_famHom F G (existsUnique_pointTarget f he hFf.2.1)
        ((isCoCartesianEdge_edge_iff_existsUnique G).1 hG')))
  change (operadicNerveMap _ _).app _ ((intervalCubes d).nerveProd.app (op ⦋1⦌)
    (Λ.app _ (ComposableArrows.mk₁ f), (cubesAsNerve d).hom.app _ e')) = _
  rw [hF, hG, PairingData.nerveProd_app_edge]
  exact operadicNerveMap_app_edge _ _ _

end FieldTheoryResults.DefectTriple

end
