import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalValue
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.CrystalTransformation
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModel
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylGenerator
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# The unit over the points under the tautological point, and its map to the free crystal

The points of finite type under the tautological point have the base changes of the free module of
rank one over the polynomials, a coCartesian section.  The first generator of the free connection,
transported from the tautological point, maps it to the restriction of the crystal of the free
connection.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.restrictUnder k`: restriction of sections to these points;
* `DerivedGeometry.DeRhamLine.rankOneSection k`: the section of the free module of rank one;
* `DerivedGeometry.DeRhamLine.pushLin_pushLin`: transports along composable maps compose;
* `DerivedGeometry.DeRhamLine.exists_rankOneToCrystal`: the map to the free crystal.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The points of finite type under the tautological point. -/
abbrev UnderTaut : Type (u + 1) := Under (finiteTaut k)

/-- The points of finite type under the tautological point, in the index of strict models. -/
abbrev underPoints : AsSmall.{u + 1} (UnderTaut k) ⥤ LinePoint k :=
  AsSmall.down ⋙ Under.forget (finiteTaut k) ⋙ (finitePoints k).ι

/-- The algebras of these points receive that of the tautological point. -/
def underStructureMap :
    (Functor.const (AsSmall.{u + 1} (UnderTaut k))).obj ((pointsModel k).obj (LinePoint.taut k)).1 ⟶
      (underPoints k ⋙ pointsModel k) ⋙ inducedFunctor _ where
  app w := ((pointsModel k).map (AsSmall.down.obj w).hom.hom).hom
  naturality v w g := by
    refine (Category.id_comp _).trans ?_
    change _ = ((pointsModel k).map (AsSmall.down.obj v).hom.hom ≫
      (pointsModel k).map ((underPoints k).map g)).hom
    refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom ((pointsModel k).map_comp _ _))
    exact congrArg (fun p => ((pointsModel k).map p).hom)
      (congrArg (fun p => p.hom) (Under.w (AsSmall.down.map g))).symm

/-- The free module of rank one over the resolution of the polynomials. -/
abbrev rankOneModule : SemifreeModule ((pointsModel k).obj (LinePoint.taut k)).1.obj :=
  freeModule ((pointsModel k).obj (LinePoint.taut k)).1 PUnit.{u + 1}

/-- The algebras of the points of finite type under the tautological point. -/
abbrev underMap : nerve (UnderTaut k) ⟶ DGAlgebra k :=
  nerveMap (Under.forget (finiteTaut k)) ≫ finitePointsMap k

/-- The coCartesian sections over these points in one position. -/
abbrev underSections : SSet.{u + 1} :=
  (sectionsAt (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1})

/-- The base over which these sections lie is restricted. -/
theorem base_underMap :
    sectionsAt.base (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      nerveMap (Under.forget (finiteTaut k)) ≫
        sectionsAt.base (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
  rw [sectionsAt.base, sectionsAt.base, lift_whiskerRight, lift_whiskerRight, comp_lift,
    Category.id_comp, Category.id_comp, SSet.comp_const]

/-- There is a restriction of sections to these points. -/
theorem exists_restrictUnder :
    ∃ F : lineSections k ⟶ underSections k,
      nerve (UnderTaut k) ◁ F ≫
          sectionsAt.family (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        nerveMap (Under.forget (finiteTaut k)) ▷ _ ≫
          sectionsAt.family (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) := by
  refine sectionsAt.exists_lift _ ?_ fun b e => ?_
  · rw [Category.assoc, sectionsAt.family_comp, base_underMap, whiskerRight_fst_assoc]
  · rw [lift_whiskerRight_assoc, Category.id_comp]
    have h : lift (nerveMap (Under.forget (finiteTaut k))) (SSet.const b) ≫
          sectionsAt.family (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) =
        nerveMap (Under.forget (finiteTaut k)) ≫ sectionsAt.value (moduleFamilyProj k)
          (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) b := by
      rw [sectionsAt.value, comp_lift_assoc, Category.comp_id, SSet.comp_const]
    rw [h, NatTrans.comp_app_apply]
    exact sectionsAt.isCoCartesianEdge_value b _

/-- Restriction of sections to the points of finite type under the tautological point. -/
def restrictUnder : lineSections k ⟶ underSections k :=
  (exists_restrictUnder k).choose

/-- The family of restricted sections. -/
theorem whiskerLeft_restrictUnder :
    nerve (UnderTaut k) ◁ restrictUnder k ≫
        sectionsAt.family (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      nerveMap (Under.forget (finiteTaut k)) ▷ _ ≫
        sectionsAt.family (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) :=
  (exists_restrictUnder k).choose_spec

/-- The base changes of the unit, on the nerve of the points under the tautological point. -/
abbrev rankOneValues : nerve (UnderTaut k) ⟶ moduleFamily k :=
  nerveToAsSmall (UnderTaut k) ≫
    StrictModels.strictSection (underStructureMap k) (rankOneModule k)

/-- There is a section with these values. -/
theorem exists_rankOneSection : ∃ o : (underSections k) _⦋0⦌,
    sectionsAt.value (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) o =
      rankOneValues k := by
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := moduleFamilyProj k)
    (G := underMap k ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) (L := Δ[0])
    (fst _ _ ≫ rankOneValues k) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc,
          StrictModels.strictSection_algebra, sectionsAt.base, lift_whiskerRight, lift_fst,
          Category.id_comp]
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
      · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc,
          StrictModels.strictSection_toNFin, sectionsAt.base, lift_whiskerRight, lift_snd,
          SSet.comp_const])
    (fun s e => by
      rw [lift_fst_assoc, Category.id_comp, NatTrans.comp_app_apply]
      exact StrictModels.isCoCartesianEdge_strictSection _ _ _)
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  rw [sectionsAt.value, ← SSet.const_comp, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc,
    Category.id_comp]

/-- The section of the free module of rank one. -/
def rankOneSection : (underSections k) _⦋0⦌ :=
  (exists_rankOneSection k).choose

/-- Its values are the base changes of the unit. -/
theorem value_rankOneSection :
    sectionsAt.value (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
      (rankOneSection k) = rankOneValues k :=
  (exists_rankOneSection k).choose_spec

section

variable {k} (M : ConnectionModule (lineDerivation k))

/-- **Transports along composable maps of points compose.** -/
theorem pushLin_pushLin {z w v : LinePoint k} (f : z ⟶ w) (g : w ⟶ v)
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    pushLin M g.toAlgHom v.pt (displacement g)
        (pushLin M f.toAlgHom w.pt (displacement f) (evalLin M z.pt u)) =
      pushLin M (f ≫ g).toAlgHom v.pt (displacement (f ≫ g)) (evalLin M z.pt u) := by
  rw [pushLin_evalLin M (isNilpotent_displacement f) (apply_pt f),
    pushLin_evalLin M (isNilpotent_displacement (f ≫ g)) (apply_pt (f ≫ g)),
    pushLin_transportGen M (isNilpotent_displacement f) (isNilpotent_displacement g) (apply_pt g)]
  refine congrArg (fun e => transportGen M v.pt e u) ?_
  have h := (apply_pt (f ≫ g)).symm.trans ((LinePoint.comp_toAlgHom f g).symm ▸
    (AlgHom.comp_apply g.toAlgHom f.toAlgHom z.pt).trans
      ((congrArg g.toAlgHom (apply_pt f)).trans
        ((map_add g.toAlgHom _ _).trans (congrArg (· + _) (apply_pt g)))))
  rw [add_assoc] at h
  exact (add_left_cancel h).symm

end

/-- The first generator of the free connection, transported from the tautological point. -/
def rankOneCycle (w : AsSmall.{u + 1} (UnderTaut k)) :
    (weylGenerator k).toSemifree.basis →₀ ((underPoints k).obj w).alg :=
  pushLin (weylGenerator k) (AsSmall.down.obj w).hom.hom.toAlgHom ((underPoints k).obj w).pt
    (displacement (AsSmall.down.obj w).hom.hom)
    (evalLin (weylGenerator k) (LinePoint.taut k).pt (weylGen (MvPolynomial (Fin 1) k) 0))

/-- The transported generator has degree zero. -/
theorem rankOneCycle_mem (w : AsSmall.{u + 1} (UnderTaut k)) :
    rankOneCycle k w ∈ (fibreAt (weylGenerator k) ((underPoints k).obj w).pt).toDGModule.deg 0 := by
  exact Set.mem_of_eq_of_mem
    (pushLin_evalLin _ (isNilpotent_displacement _) (apply_pt (AsSmall.down.obj w).hom.hom) _)
    (transportGen_mem _ (isNilpotent_displacement _)
      ((weylGenerator k).toSemifree.single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl))

/-- The transported generators correspond under transport. -/
theorem pushLin_rankOneCycle {v w : AsSmall.{u + 1} (UnderTaut k)} (g : v ⟶ w) :
    pushLin (weylGenerator k) ((underPoints k).map g).toAlgHom ((underPoints k).obj w).pt
        (displacement ((underPoints k).map g)) (rankOneCycle k v) = rankOneCycle k w := by
  have h : (AsSmall.down.obj v).hom.hom ≫ (underPoints k).map g = (AsSmall.down.obj w).hom.hom :=
    congrArg (fun p => p.hom) (Under.w (AsSmall.down.map g))
  refine (pushLin_pushLin (weylGenerator k) _ _ _).trans ?_
  exact congrArg (fun p : LinePoint.taut k ⟶ (underPoints k).obj w =>
    pushLin (weylGenerator k) p.toAlgHom ((underPoints k).obj w).pt (displacement p)
      (evalLin (weylGenerator k) (LinePoint.taut k).pt (weylGen (MvPolynomial (Fin 1) k) 0))) h

/-- The differential of the base changes of the free connection vanishes. -/
theorem d_fibreAt_weylGenerator {B : Type u} [CommRing B] [Algebra k B] (b : B)
    (x : (weylGenerator k).toSemifree.basis →₀ B) :
    (fibreAt (weylGenerator k) b).toDGModule.d x = 0 := by
  suffices h : ∀ x : (fibreAt (weylGenerator k) b).basis →₀ (CommDGAlgCat.ofAlgebra k B).obj.carrier,
      SemifreeModule.extendD (CommDGAlgCat.ofAlgebra k B).obj
        (fibreAt (weylGenerator k) b).differential x = 0 from h x
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    rw [SemifreeModule.extendD_single,
      show (fibreAt (weylGenerator k) b).differential i = 0 from
        Finsupp.ext fun _ => map_zero (coordHom b).toAlgHom, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- **The first generator maps the unit to the free crystal over the points under the tautological
point.** -/
theorem exists_rankOneToCrystal :
    ∃ (ε : Edge (rankOneSection k)
        ((restrictUnder k).app _ (crystalSection (weylGenerator k))))
      (η : nerve (AsSmall.{u + 1} (UnderTaut k)) ⟶ sectionArrows (moduleFamilyProj k)
        (StrictModels.strictSection (underStructureMap k) (rankOneModule k))
        (CoherentNerve.nerveToCoherent
          ((underPoints k ⋙ crystalFunctor (weylGenerator k)) ⋙ tupleConstantForms k))),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      sectionArrows.arrow η = CoherentNerve.transformationCylinder (Functor.whiskerRight
          (crystalTransformation (weylGenerator k) (underPoints k) (underStructureMap k)
            (fun w (_ : PUnit.{u + 1}) => rankOneCycle k w) (fun w _ => rankOneCycle_mem k w)
            (fun _ _ => d_fibreAt_weylGenerator k _ _) fun g _ => pushLin_rankOneCycle k g)
          (tupleConstantForms k)) ∧
      sectionsAt.cylinder ε = (β_ _ Δ[1]).hom ≫
        (Δ[1] : SSet.{u + 1}) ◁ nerveToAsSmall (UnderTaut k) ≫ sectionArrows.arrow η := by
  obtain ⟨η, hη, hη'⟩ := exists_crystalSection (weylGenerator k) (underPoints k)
    (underStructureMap k) (fun w (_ : PUnit.{u + 1}) => rankOneCycle k w)
    (fun w _ => rankOneCycle_mem k w) (fun _ _ => d_fibreAt_weylGenerator k _ _)
    fun g _ => pushLin_rankOneCycle k g
  have hb : nerveToAsSmall (UnderTaut k) ≫ CoherentNerve.nerveToCoherent
      ((underPoints k ⋙ crystalFunctor (weylGenerator k)) ⋙ tupleConstantForms k) =
      sectionsAt.value (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
        ((restrictUnder k).app _ (crystalSection (weylGenerator k))) := by
    rw [sectionsAt.value_app (whiskerLeft_restrictUnder k), value_crystalSection]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have ho := value_rankOneSection k
  obtain ⟨m, hm, hm'⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
    (a := sectionsAt.value (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
      (rankOneSection k))
    (b := sectionsAt.value (moduleFamilyProj k) (underMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
      ((restrictUnder k).app _ (crystalSection (weylGenerator k))))
    (𝟙 _) ((Δ[1] : SSet.{u + 1}) ◁ nerveToAsSmall (UnderTaut k) ≫ sectionArrows.arrow η)
    ((endIncl_naturality_assoc 0 (nerveToAsSmall (UnderTaut k)) (sectionArrows.arrow η)).symm.trans
      ((congrArg (nerveToAsSmall (UnderTaut k) ≫ ·) ((sectionArrows.endIncl_zero_arrow η).trans
        ((reassoc_of% hη) _))).trans (ho.symm.trans (Category.id_comp _).symm)))
    ((endIncl_naturality_assoc 1 (nerveToAsSmall (UnderTaut k)) (sectionArrows.arrow η)).symm.trans
      ((congrArg (nerveToAsSmall (UnderTaut k) ≫ ·) ((sectionArrows.endIncl_one_arrow η).trans
        ((reassoc_of% hη) _))).trans (hb.trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg
      ((Δ[1] : SSet.{u + 1}) ◁ nerveToAsSmall (UnderTaut k) ≫ ·)
      ((sectionArrows.arrow_comp_proj η).trans
        (congrArg (snd _ _ ≫ ·) ((reassoc_of% hη) _)))).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        (by rw [Category.id_comp, ho, rankOneValues, Category.assoc])))))
  obtain ⟨ε, hε⟩ := sectionsAt.exists_edge m hm
  refine ⟨ε, η, hη, hη', ?_⟩
  rw [← hm', hε.2, SymmetricCategory.symmetry_assoc]

end DerivedGeometry.DeRhamLine
