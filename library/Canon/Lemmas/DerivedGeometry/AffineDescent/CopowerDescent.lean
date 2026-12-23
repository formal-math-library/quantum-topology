import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerSystem
import Canon.Lemmas.DerivedGeometry.AffineDescent.ResolvedLimitCone
import Canon.Lemmas.DerivedGeometry.AffineStack.UnitHomology
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.FlatDescent.ApexEffectivity

/-!
# Descent for a diagram of copowers of a flat extension

A coherent diagram of semifree algebras on the simplices with the classes of copowers of a
faithfully flat cell extension `E` of `R` is the base of a limit cone.  If the algebra at the apex
of such a diagram with quasi-isomorphic cones has, under `R`, the class of an extension `G`, then
a map from the cobase change of `E` along `G` to the algebra at `⦋0⦌`, compatible with the classes,
is invertible: homology descends.

## Main results

* `DerivedGeometry.unitDiagram.exists_limitCone_of_copowerStructure`;
* `DerivedGeometry.unitDiagram.isIso_of_copowerStructure`: effectivity.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder CoherentNerve
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}
  {E : CellExtension R.1}

set_option synthInstance.maxHeartbeats 100000 in
/-- A map out of the cobase change of a flat extension along `G` is bijective on homology in a
degree as soon as its restriction to `G` is a base change along the extension there. -/
theorem CellExtension.bijective_homologyModuleMap_of_isSemilinearBaseChange
    (hE : IsFlatMap E.incl) (G : CellExtension R.1) {X : CommDGAlgCat.{u} k}
    (m : (E.push G.incl).total ⟶ X) (e : ℤ)
    (g' : letI : Module R.1.homologyZero (G.total.homologyModule e) :=
        Module.compHom _ (homologyZeroMap G.incl)
      letI : Module E.total.homologyZero (X.homologyModule e) :=
        Module.compHom _ (homologyZeroMap (E.pushHom G.incl ≫ m))
      G.total.homologyModule e →ₛₗ[homologyZeroMap E.incl] X.homologyModule e)
    (hg' : ∀ x, g' x = homologyModuleMap m e (homologyModuleMap (E.push G.incl).incl e x))
    (hb : letI : Module R.1.homologyZero (G.total.homologyModule e) :=
        Module.compHom _ (homologyZeroMap G.incl)
      letI : Module E.total.homologyZero (X.homologyModule e) :=
        Module.compHom _ (homologyZeroMap (E.pushHom G.incl ≫ m))
      g'.IsSemilinearBaseChange) : Function.Bijective (homologyModuleMap m e) := by
  let : Module R.1.homologyZero (G.total.homologyModule e) :=
    Module.compHom _ (homologyZeroMap G.incl)
  let : Module E.total.homologyZero (X.homologyModule e) :=
    Module.compHom _ (homologyZeroMap (E.pushHom G.incl ≫ m))
  let : Module E.total.homologyZero ((E.push G.incl).total.homologyModule e) :=
    Module.compHom _ (homologyZeroMap (E.pushHom G.incl))
  let pm : G.total ⟶ (E.push G.incl).total := (E.push G.incl).incl
  have hsq : ∀ r, homologyZeroMap pm (homologyZeroMap G.incl r) =
      homologyZeroMap (E.pushHom G.incl) (homologyZeroMap E.incl r) := fun r =>
    (RingHom.congr_fun (homologyZeroMap_comp G.incl pm) r).symm.trans
      ((congrArg (fun t : R.1 ⟶ (E.push G.incl).total =>
        (homologyZeroMap t r : (E.push G.incl).total.homologyZero))
        (E.incl_pushHom G.incl).symm).trans
          (RingHom.congr_fun (homologyZeroMap_comp E.incl (E.pushHom G.incl)) r))
  let g : G.total.homologyModule e →ₛₗ[homologyZeroMap E.incl]
      (E.push G.incl).total.homologyModule e :=
    { toFun := homologyModuleMap pm e
      map_add' := map_add _
      map_smul' := fun r a => ((homologyModuleMap pm e).map_smulₛₗ _ a).trans
        (congrArg
          (fun t : (E.push G.incl).total.homologyZero => t • homologyModuleMap pm e a) (hsq r)) }
  have hg : g.IsSemilinearBaseChange :=
    ((CellExtension.isFlatMap_incl_push_incl (E := E) (F := G) hE).2 e).of_isPushout
      (fun _ _ => rfl) (fun _ _ => rfl)
      (CellExtension.isPushout_zeroRingMap_push (E := E) (F := G) hE) g fun _ => rfl
  let l : (E.push G.incl).total.homologyModule e →ₗ[E.total.homologyZero] X.homologyModule e :=
    { toFun := homologyModuleMap m e
      map_add' := map_add _
      map_smul' := fun s a => ((homologyModuleMap m e).map_smulₛₗ _ a).trans
        (congrArg (fun t : X.homologyZero => t • homologyModuleMap m e a)
          (RingHom.congr_fun (homologyZeroMap_comp (E.pushHom G.incl) m) s).symm) }
  exact (hg.bijective_iff l g' fun x => (hg' x).symm).1 hb

namespace unitDiagram

variable {Q : Type (u + 1)} [Category.{u + 1} Q]

/-- **The diagram of copowers of a faithfully flat extension is the base of a limit cone.** -/
theorem exists_limitCone_of_copowerStructure (c : nerve Q ⟶ DGAlgebra k)
    (e' : Q ⥤ SmallSimplex.{u}) (u' : SmallSimplex.{u} ⥤ Q) (he : e' ⋙ u' = 𝟭 Q)
    (he' : u' ⋙ e' = 𝟭 SmallSimplex.{u}) (hE : IsFaithfullyFlatMap E.incl)
    (h : CopowerStructure E (u' ⋙ diagramClasses c)) :
    ∃ c' : nerve (WithInitial Q) ⟶ DGAlgebra k, inclMap Q ≫ c' = c ∧
      IsQuasiIsoAtVertices (unitDiagram c' (WithInitial.map u')).complex.apexConeMap ∧
      IsLimitCone (SSet.stdSimplex.isTerminalObj₀.from (DGAlgebra k)) c' := by
  let h' : CopowerStructure E (𝟭 SmallSimplex.{u} ⋙ u' ⋙ diagramClasses c) := h
  have hex := (copowerSystem (c := c) (w := u') (F := 𝟭 SmallSimplex.{u})
    ⟨hE.1.flat, hE.2⟩ h').hasExactVertexHomology hE.1
  exact exists_limitCone_of_hasExactVertexHomology c e' u' he he' hex

variable {c : nerve Q ⟶ DGAlgebra k} {P : Type u} [Category.{u} P] {w : P ⥤ Q}

/-- The map of rings of a morphism of classes into the class at an object is that of any map of
algebras with its class. -/
theorem zeroClassEquiv_classRingIso {S : (semifreeAlgebras k).Obj} {p : P}
    {σ : (homologyClasses k).obj S ⟶ (diagramClasses c).obj (w.obj p)}
    {f : S.1 ⟶ (algebra c w p).1}
    (hf : (homologyClasses k).map (homOfMap (X := S) (Y := algebra c w p) f) =
      σ ≫ eqToHom (diagramClasses_obj c w p)) (r : S.1.homologyZero) :
    zeroClassEquiv (algebra c w p).1
      (((classesZeroRing k).map σ ≫ (classRingIso c w p).hom).hom r) = homologyZeroMap f r :=
  ((zeroClassEquiv (algebra c w p).1).apply_symm_apply _).trans
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (((classesZeroRing k).map_comp _ _).symm.trans
        ((congrArg (classesZeroRing k).map hf.symm).trans
          (classesZeroRing_map_homOfMap (A := S) (B := algebra c w p) f)))) r)

omit [Algebra ℚ k] in
set_option synthInstance.maxHeartbeats 100000 in
/-- Multiples in the homology of an algebra mapping to that at an object go to multiples. -/
theorem homologyModuleMap_smul_eq_homologyClass {S : CommDGAlgCat.{u} k} {p : P} {e : ℤ}
    (ρ : S ⟶ (algebra c w p).1) {t : S.homologyZero} {r : (unitDiagram c w).zeroRing p}
    (ht : zeroClassEquiv (algebra c w p).1 r = homologyZeroMap ρ t) {x : S.homologyModule e}
    {a : (unitDiagram c w).homologyGroup p e}
    (hx : homologyModuleMap ρ e x = homologyClass c w p e a) :
    homologyModuleMap ρ e (t • x) = homologyClass c w p e (r • a) :=
  ((homologyModuleMap ρ e).map_smulₛₗ t x).trans ((congrArg₂
    (fun (i : (algebra c w p).1.homologyZero) (y : (algebra c w p).1.homologyModule e) => i • y)
    ht.symm hx).trans (homologyClass_smul e r a).symm)

variable {v : WithInitial SmallSimplex.{u} ⥤ Q}

/-- The augmentation of a diagram of copowers with quasi-isomorphic cones is a base change on
homology. -/
theorem isSemilinearBaseChange_augmentation (hE : IsFaithfullyFlatMap E.incl)
    (h : CopowerStructure E (WithInitial.incl ⋙ v ⋙ diagramClasses c))
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c v).complex.apexConeMap) (e : ℤ)
    [Module R.1.homologyZero ((unitDiagram c v).homologyGroup .star e)]
    (f : letI := (copowerSystem (c := c) (w := v) (F := WithInitial.incl) ⟨hE.1.flat, hE.2⟩
        h).zeroModule e
      (unitDiagram c v).homologyGroup .star e →ₛₗ[homologyZeroMap E.incl]
        (unitDiagram c v).homologyGroup (WithInitial.incl.obj (smallSimplex.{u} 0)) e)
    (hf : ∀ x, f x = (unitDiagram c v).homologyMap (ModuleDiagram.augmentationArrow ⦋0⦌) e x) :
    letI := (copowerSystem (c := c) (w := v) (F := WithInitial.incl) ⟨hE.1.flat, hE.2⟩
      h).zeroModule e
    f.IsSemilinearBaseChange := by
  let sys := copowerSystem (c := c) (w := v) (F := WithInitial.incl) ⟨hE.1.flat, hE.2⟩ h
  have hex := sys.hasExactVertexHomology hE.1
  let := sys.zeroModule e
  refine sys.isSemilinearBaseChange f hE.1.flat
    (fun x y hxy => ModuleDiagram.injective_homologyMap_augmentationArrow hex hΦ e
      ((hf x).symm.trans (hxy.trans (hf y)))) fun x =>
    (ModuleDiagram.homologyCoboundary_eq_zero_iff_mem_range hex hΦ e x).trans ?_
  exact ⟨Exists.imp fun a => (hf a).trans, Exists.imp fun a => (hf a).symm.trans⟩

-- Every scalar action is found through two changes of rings.
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- On homology the algebra at `⦋0⦌` is a base change along `E` of an extension with the homology
of that at the apex. -/
theorem isSemilinearBaseChange_apex (hE : IsFaithfullyFlatMap E.incl)
    (h : CopowerStructure E (WithInitial.incl ⋙ v ⋙ diagramClasses c))
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c v).complex.apexConeMap) (G : CellExtension R.1)
    (ρm : (CellExtension.semifreeTotal G).1 ⟶ (algebra c v .star).1)
    (hρbij : IsHomologyBijective ρm)
    (γm : (CellExtension.semifreeTotal E).1 ⟶ (algebra c v (.of (smallSimplex 0))).1)
    (scal : R.1.homologyZero →+* (unitDiagram c v).zeroRing .star)
    (hscal : ∀ r, (unitDiagram c v).zeroMap (ModuleDiagram.augmentationArrow ⦋0⦌) (scal r) =
      copowerScalars h ⦋0⦌ r)
    (hσ : ∀ r, zeroClassEquiv (algebra c v .star).1 (scal r) =
      homologyZeroMap (G.incl ≫ ρm) r)
    (hγm : ∀ s, zeroClassEquiv (algebra c v (.of (smallSimplex 0))).1 (copowerCoeff h s) =
      homologyZeroMap γm s) (e : ℤ)
    (g' : letI : Module R.1.homologyZero (G.total.homologyModule e) :=
        Module.compHom _ (homologyZeroMap G.incl)
      letI : Module E.total.homologyZero
          ((algebra c v (.of (smallSimplex 0))).1.homologyModule e) :=
        Module.compHom _ (homologyZeroMap γm)
      G.total.homologyModule e →ₛₗ[homologyZeroMap E.incl]
        (algebra c v (.of (smallSimplex 0))).1.homologyModule e)
    (hg' : ∀ x, g' x =
      homologyModuleMap ((unitDiagram c v).algebraHom (ModuleDiagram.augmentationArrow ⦋0⦌)) e
        (homologyModuleMap ρm e x)) :
    letI : Module R.1.homologyZero (G.total.homologyModule e) :=
      Module.compHom _ (homologyZeroMap G.incl)
    letI : Module E.total.homologyZero
        ((algebra c v (.of (smallSimplex 0))).1.homologyModule e) :=
      Module.compHom _ (homologyZeroMap γm)
    g'.IsSemilinearBaseChange := by
  let D := unitDiagram c v
  let aug := ModuleDiagram.augmentationArrow.{u} ⦋0⦌
  let X₀ := algebra c v (.of (smallSimplex 0))
  let Xs := algebra c v .star
  let TG := CellExtension.semifreeTotal G
  have hflat : IsFlatMap E.incl := ⟨hE.1.flat, hE.2⟩
  let sys := copowerSystem (c := c) (w := v) (F := WithInitial.incl) hflat h
  let : Module R.1.homologyZero (D.homologyGroup .star e) := Module.compHom _ scal
  let := sys.zeroModule e
  let f : D.homologyGroup .star e →ₛₗ[homologyZeroMap E.incl]
      D.homologyGroup (WithInitial.incl.obj (smallSimplex.{u} 0)) e :=
    { toFun := D.homologyMap aug e
      map_add' := map_add _
      map_smul' := fun r a => ((D.homologyMap aug e).map_smulₛₗ _ a).trans
        (congrArg (fun t : D.zeroRing (.of (smallSimplex.{u} 0)) => t • D.homologyMap aug e a)
          ((hscal r).trans (copowerCoeff_base h r).symm)) }
  have hf : f.IsSemilinearBaseChange := isSemilinearBaseChange_augmentation hE h hΦ e f fun _ => rfl
  let : Module R.1.homologyZero (TG.1.homologyModule e) :=
    Module.compHom _ (homologyZeroMap G.incl)
  let : Module E.total.homologyZero (X₀.1.homologyModule e) :=
    Module.compHom _ (homologyZeroMap γm)
  let ψ := AddEquiv.ofBijective (homologyModuleMap ρm e).toAddMonoidHom
    (hρbij.bijective_homologyModuleMap e)
  let η : D.homologyGroup (WithInitial.incl.obj (smallSimplex.{u} 0)) e →+ X₀.1.homologyModule e :=
    homologyClass c v (.of (smallSimplex.{u} 0)) e
  refine hf.of_equiv g' (RingHom.id _) (RingHom.id _)
    (ψ.symm.toAddMonoidHom.comp (homologyClass c v .star e)) η
    Function.surjective_id (ψ.symm.surjective.comp (homologyClass_bijective e).2)
    (homologyClass_bijective e) (fun _ => rfl) (fun r a => ?_) (fun s a => ?_) fun a => ?_
  · exact (hρbij.bijective_homologyModuleMap e).1 ((ψ.apply_symm_apply _).trans
      (homologyModuleMap_smul_eq_homologyClass ρm
        ((hσ r).trans (RingHom.congr_fun (homologyZeroMap_comp G.incl ρm) r))
        (ψ.apply_symm_apply _)).symm)
  · refine (homologyClass_smul e (copowerCoeff h s) a).trans ?_
    exact congrArg (fun t : X₀.1.homologyZero => t • η a)
      (hγm s)
  · exact (homologyClass_homologyMap aug e a).trans
      ((congrArg (homologyModuleMap (D.algebraHom aug) e) (ψ.apply_symm_apply _).symm).trans
        (hg' _).symm)

set_option synthInstance.maxHeartbeats 100000 in
/-- A map from the cobase change of `E` along the extension at the apex to the algebra at `⦋0⦌`
that is compatible on homology is bijective there. -/
theorem bijective_homologyModuleMap_apex (hE : IsFaithfullyFlatMap E.incl)
    (h : CopowerStructure E (WithInitial.incl ⋙ v ⋙ diagramClasses c))
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c v).complex.apexConeMap) (G : CellExtension R.1)
    (ρm : (CellExtension.semifreeTotal G).1 ⟶ (algebra c v .star).1)
    (hρbij : IsHomologyBijective ρm)
    (jm : (CellExtension.semifreePushout G E).1 ⟶ (algebra c v (.of (smallSimplex 0))).1)
    (scal : R.1.homologyZero →+* (unitDiagram c v).zeroRing .star)
    (hscal : ∀ r, (unitDiagram c v).zeroMap (ModuleDiagram.augmentationArrow ⦋0⦌) (scal r) =
      copowerScalars h ⦋0⦌ r)
    (hσ : ∀ r, zeroClassEquiv (algebra c v .star).1 (scal r) =
      homologyZeroMap (G.incl ≫ ρm) r)
    (hγm : ∀ s, zeroClassEquiv (algebra c v (.of (smallSimplex 0))).1 (copowerCoeff h s) =
      homologyZeroMap (E.pushHom G.incl ≫ jm) s)
    (hcomm : ∀ e x, homologyModuleMap jm e (homologyModuleMap (E.push G.incl).incl e x) =
      homologyModuleMap ((unitDiagram c v).algebraHom (ModuleDiagram.augmentationArrow ⦋0⦌)) e
        (homologyModuleMap ρm e x)) (e : ℤ) :
    Function.Bijective (homologyModuleMap jm e) := by
  let X₀ := algebra c v (.of (smallSimplex 0))
  let TG := CellExtension.semifreeTotal G
  let TP := CellExtension.semifreePushout G E
  let pm : TG.1 ⟶ TP.1 := (E.push G.incl).incl
  let γm : (CellExtension.semifreeTotal E).1 ⟶ X₀.1 := E.pushHom G.incl ≫ jm
  let : Module R.1.homologyZero (TG.1.homologyModule e) :=
    Module.compHom _ (homologyZeroMap G.incl)
  let : Module E.total.homologyZero (X₀.1.homologyModule e) :=
    Module.compHom _ (homologyZeroMap γm)
  let g' : TG.1.homologyModule e →ₛₗ[homologyZeroMap E.incl] X₀.1.homologyModule e :=
    { toFun := fun x => homologyModuleMap jm e (homologyModuleMap pm e x)
      map_add' := fun x y => (congrArg _ (map_add (homologyModuleMap pm e) x y)).trans
        (map_add (homologyModuleMap jm e) _ _)
      map_smul' := fun r x => ((congrArg (homologyModuleMap jm e)
        ((homologyModuleMap pm e).map_smulₛₗ _ x)).trans
        ((homologyModuleMap jm e).map_smulₛₗ _ _)).trans (congrArg
          (fun t : X₀.1.homologyZero => t • homologyModuleMap jm e (homologyModuleMap pm e x))
          ((RingHom.congr_fun (homologyZeroMap_comp (G.incl ≫ pm) jm) r |>.trans
            (congrArg (homologyZeroMap jm) (RingHom.congr_fun
              (homologyZeroMap_comp G.incl pm) r))).symm.trans
            ((congrArg (fun t : R.1 ⟶ TP.1 => (homologyZeroMap (t ≫ jm) r : X₀.1.homologyZero))
              (E.incl_pushHom G.incl).symm).trans
              ((congrArg (fun t : R.1 ⟶ X₀.1 => (homologyZeroMap t r : X₀.1.homologyZero))
                (Category.assoc _ _ _)).trans
                (RingHom.congr_fun (homologyZeroMap_comp E.incl γm) r))))) }
  exact CellExtension.bijective_homologyModuleMap_of_isSemilinearBaseChange ⟨hE.1.flat, hE.2⟩ G jm
    e g' (fun _ => rfl)
    (isSemilinearBaseChange_apex hE h hΦ G ρm hρbij γm scal hscal hσ hγm e g' fun x => hcomm e x)

/-- **Effectivity**: a compatible map from the cobase change of `E` along an extension with the
class at the apex to the class at `⦋0⦌` is invertible. -/
theorem isIso_of_copowerStructure (hE : IsFaithfullyFlatMap E.incl)
    (h : CopowerStructure E (WithInitial.incl ⋙ v ⋙ diagramClasses c))
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c v).complex.apexConeMap) (G : CellExtension R.1)
    (ρ : (homologyClasses k).obj (CellExtension.semifreeTotal G) ≅
      (diagramClasses c).obj (v.obj .star))
    (j : (homologyClasses k).obj (CellExtension.semifreePushout G E) ⟶
      (diagramClasses c).obj (v.obj (.of (smallSimplex 0))))
    (hj₁ : (homologyClasses k).map (homOfMap (X := CellExtension.semifreeTotal G)
        (Y := CellExtension.semifreePushout G E) (E.push G.incl).incl) ≫ j =
      ρ.hom ≫ (diagramClasses c).map (v.map (ModuleDiagram.augmentationArrow ⦋0⦌)))
    (hj₂ : (homologyClasses k).map (homOfMap (X := CellExtension.semifreeTotal E)
        (Y := CellExtension.semifreePushout G E) (E.pushHom G.incl)) ≫ j = h.point) :
    IsIso j := by
  let D := unitDiagram c v
  let aug := ModuleDiagram.augmentationArrow.{u} ⦋0⦌
  let X₀ := algebra c v (.of (smallSimplex 0))
  let Xs := algebra c v .star
  let TE := CellExtension.semifreeTotal E
  let TG := CellExtension.semifreeTotal G
  let TP := CellExtension.semifreePushout G E
  have hflat : IsFlatMap E.incl := ⟨hE.1.flat, hE.2⟩
  -- maps of algebras in the classes
  obtain ⟨ρm, hρm⟩ := exists_class_eq (X := TG) (Y := Xs)
    (ρ.hom ≫ eqToHom (diagramClasses_obj c v _))
  obtain ⟨jm, hjm⟩ := exists_class_eq (X := TP) (Y := X₀)
    (j ≫ eqToHom (diagramClasses_obj c v _))
  let gm : Xs.1 ⟶ X₀.1 := D.algebraHom aug
  let pm : TG.1 ⟶ TP.1 := (E.push G.incl).incl
  let γm : TE.1 ⟶ X₀.1 := E.pushHom G.incl ≫ jm
  have hcl : ∀ {X Y Z : (semifreeAlgebras k).Obj} (a : X.1 ⟶ Y.1) (b : Y.1 ⟶ Z.1),
      (homologyClasses k).map (homOfMap (X := X) (Y := Z) (a ≫ b)) =
        (homologyClasses k).map (homOfMap (X := X) (Y := Y) a) ≫
          (homologyClasses k).map (homOfMap (X := Y) (Y := Z) b) := fun a b =>
    (congrArg (homologyClasses k).map (homOfMap_comp a b)).trans ((homologyClasses k).map_comp _ _)
  have hγm : (homologyClasses k).map (homOfMap (X := TE) (Y := X₀) γm) =
      h.point ≫ eqToHom (diagramClasses_obj c v _) :=
    (hcl (X := TE) (Y := TP) (Z := X₀) (E.pushHom G.incl) jm).trans ((congrArg (_ ≫ ·) hjm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hj₂)))
  have hσ : (homologyClasses k).map (homOfMap (X := R) (Y := Xs) (G.incl ≫ ρm)) =
      ((homologyClasses k).map (homOfMap (X := R) (Y := TG) G.incl) ≫ ρ.hom) ≫
        eqToHom (diagramClasses_obj c v _) :=
    (hcl (X := R) (Y := TG) (Z := Xs) G.incl ρm).trans
      ((congrArg (_ ≫ ·) hρm).trans (Category.assoc _ _ _).symm)
  have hbase : h.base ⦋0⦌ = ((homologyClasses k).map (homOfMap (X := R) (Y := TG) G.incl) ≫
      ρ.hom) ≫ (diagramClasses c).map (v.map aug) := by
    refine h.incl_point.symm.trans ((congrArg (_ ≫ ·) hj₂.symm).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) ?_)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj₁).trans (Category.assoc _ _ _).symm))
    exact (hcl (X := R) (Y := TE) (Z := TP) E.incl (E.pushHom G.incl)).symm.trans
      ((congrArg (fun t => (homologyClasses k).map (homOfMap (X := R) (Y := TP) t))
        (E.incl_pushHom G.incl)).trans (hcl (X := R) (Y := TG) (Z := TP) G.incl pm))
  have hρbij : IsHomologyBijective ρm := by
    have : IsIso ((homologyClasses k).map (homOfMap (X := TG) (Y := Xs) ρm)) := by
      rw [hρm]; infer_instance
    exact isHomologyBijective_of_isIso ρm
  have hcomm : ∀ e x, homologyModuleMap jm e (homologyModuleMap pm e x) =
      homologyModuleMap gm e (homologyModuleMap ρm e x) := fun e x => by
    have hc : (homologyClasses k).map (homOfMap (X := TG) (Y := X₀) (pm ≫ jm)) =
        (homologyClasses k).map (homOfMap (X := TG) (Y := X₀) (ρm ≫ gm)) := by
      obtain ⟨e₁, e₂, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 (diagramClasses_map c v aug)
      refine (hcl (X := TG) (Y := TP) (Z := X₀) pm jm).trans ((congrArg (_ ≫ ·) hjm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hj₁).trans ?_)))
      refine Eq.trans ?_ ((congrArg (· ≫ _) hρm.symm).trans
        (hcl (X := TG) (Y := Xs) (Z := X₀) ρm gm).symm)
      rw [hg]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    have hH := (homologyClasses_map_eq_iff _ _).1 hc
    have hu := fun a : TG.1 ⟶ X₀.1 => congrArg (fun t : TG.1 ⟶ X₀.1 => DGAlgCat.homologyMap t.hom)
      (underlyingAlgMap_homOfMap (X := TG) (Y := X₀) a)
    refine (homologyModuleMap_comp_apply pm jm e x).symm.trans
      (Eq.trans ?_ (homologyModuleMap_comp_apply ρm gm e x))
    exact Subtype.ext (DFunLike.congr_fun ((hu _).symm.trans (hH.trans (hu _))) x.1)
  -- the scalars at the apex
  let scal : R.1.homologyZero →+* D.zeroRing .star :=
    ((classesZeroRing k).map ((homologyClasses k).map (homOfMap (X := R) (Y := TG) G.incl) ≫ ρ.hom)
      ≫ (classRingIso c v .star).hom).hom
  have hscal : ∀ r, D.zeroMap aug (scal r) = copowerScalars h ⦋0⦌ r := by
    refine fun r => RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (?_ : ((classesZeroRing k).map ((homologyClasses k).map
          (homOfMap (X := R) (Y := TG) G.incl) ≫ ρ.hom) ≫ (classRingIso c v .star).hom) ≫
        CommRingCat.ofHom (D.zeroMap aug) =
          (classesZeroRing k).map (h.base ⦋0⦌) ≫ (classRingIso c v _).hom)) r
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (classRingIso_naturality aug).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
    exact ((classesZeroRing k).map_comp _ _).symm.trans
      (congrArg (classesZeroRing k).map hbase.symm)
  -- bijectivity in each degree
  have hbij : ∀ e, Function.Bijective (homologyModuleMap jm e) := fun e =>
    bijective_homologyModuleMap_apex hE h hΦ G ρm hρbij jm scal hscal
      (zeroClassEquiv_classRingIso hσ) (zeroClassEquiv_classRingIso hγm) hcomm e
  -- invertibility
  have : IsIso ((homologyClasses k).map (homOfMap (X := TP) (Y := X₀) jm)) :=
    isIso_homologyClasses (isHomologyBijective_of_bijective_homologyModuleMap jm hbij)
  rw [hjm] at this
  exact IsIso.of_isIso_comp_right j (eqToHom (diagramClasses_obj c v _))

end unitDiagram

end DerivedGeometry

end
