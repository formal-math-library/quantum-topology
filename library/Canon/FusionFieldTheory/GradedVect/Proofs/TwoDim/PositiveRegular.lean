/-
An oriented theory which reads the cuts of a theory of curves constant on empty curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveLift
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapExtension
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceEmpty
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# Oriented theories which read cuts

The oriented bordisms without points form, with those over one level of the last time, a part as
large as the products of curves. So over a theory of curves which is a point on the empty curves
the oriented theory of a cap can be chosen to read the cuts and to be that point on all bordisms
without points. Its pullback to framed bordisms then reads the cuts of coloured curves and is the
same point on the bordisms without points.

* `FusionFieldTheory.TwoDim.exists_positiveLift_empty`: **the theory.**
* `FusionFieldTheory.TwoDim.orientPlane_orientedSlice`: framed and oriented cuts agree.
* `FusionFieldTheory.TwoDim.precomp_planeInclusion_frameAt`,
  `FusionFieldTheory.TwoDim.precomp_emptyPlane_frameAt`: its pullback.
* `FusionFieldTheory.TwoDim.positiveVertices_eq_strictVertex`: its vertex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
  CobordismLow HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (Sub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFrameType forgetLast appendLast appendLastAdjunction
  ofRegular)
open CobordismGeneral.Values (planeFrames)
open FusionFieldTheory.RotationSphere (fieldsFibre restrictFields forgetColourTheory smoothTheory
  fibreComparison)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

open CobordismLow.Opens (deformMap)
open Extension (Signs frameAt levelInclusion orientedSlice orientedLevel orientedRegular
  orientedProduct positiveFrames regularFrame)

attribute [local instance] CobordismGeneral.Values.isIso_planeFrames

/-- The oriented bordisms without points. -/
def orientedEmpty : Sub (fieldBord (structureClassType 2 (Signs 2))) :=
  Rotation.emptyPart (structureClassType 2 (Signs 2))

/-- The oriented bordisms without points and those over one level of the last time. -/
def orientedUnion : Sub (fieldBord (structureClassType 2 (Signs 2))) :=
  Sub.union orientedEmpty (Sub.range levelInclusion)

/-- A bordism over one level is without points when its degeneracy is. -/
theorem mem_orientedEmpty_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((forgetLast ⋙ appendLast ⋙ orientedRegular.toDiagram).obj d).obj L) :
    orientedEmpty.Mem ((levelInclusion.app d).app L z) ↔
      orientedEmpty.Mem (d := appendLast.obj (forgetLast.obj d)) z.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ orientedEmpty.mem_app (appendLastAdjunction.counit.app d) h⟩
  obtain ⟨⟨ρ, hρ⟩⟩ := (Extension.isSplitMono_counit d).exists_splitMono
  have e : ((fieldBord (structureClassType 2 (Signs 2))).map ρ).app L
      (((fieldBord (structureClassType 2 (Signs 2))).map
        (appendLastAdjunction.counit.app d)).app L z.1) = z.1 := by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, hρ,
      (fieldBord (structureClassType 2 (Signs 2))).map_id]
    rfl
  exact e ▸ orientedEmpty.mem_app ρ h

/-- The cut of an oriented bordism without points has no point. -/
theorem orientedSlice_mem_emptyCurves {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((forgetLast ⋙ appendLast ⋙ orientedRegular.toDiagram).obj d).obj L)
    (h : orientedEmpty.Mem (d := appendLast.obj (forgetLast.obj d)) z.1) :
    emptyCurves.Mem (((Functor.whiskerLeft forgetLast orientedSlice).app d).app L z) := by
  let x := appendLast.obj (forgetLast.obj d)
  let w := (regularFrame.app x).app L z
  have hcut : (((ofRegular x).app L w : StructuredFamily (fieldStructure
      (colouredFrameType Directions)) _ _ L.unop)).family.total = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact h.subset (mem_iUnion.2 ⟨β, hβ⟩)
  exact (Rotation.emptyPart (colouredFrameType Directions)).mem_app
    (CobordismLow.Slices.forgetAppendIso.hom.app (forgetLast.obj d)) hcut

/-- The bordisms over one level without points form contractible spaces. -/
theorem isContractible_preimage_orientedEmpty (d : Local.Index 2) :
    Canon.IsContractibleSSet ((Sub.preimage levelInclusion orientedEmpty).toDiagram.obj d) := by
  let x := appendLast.obj (forgetLast.obj d)
  let j : orientedEmpty.toDiagram.obj x ⟶
      (Sub.preimage levelInclusion orientedEmpty).toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦ ⟨⟨z.1, fun q hq ↦ (z.2.subset hq).elim⟩,
        (mem_orientedEmpty_iff (d := d) _).2 z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : ∀ L, IsIso (j.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun a b e ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) e :),
      fun z ↦ ⟨⟨z.1.1, (mem_orientedEmpty_iff (d := d) z.1).1 z.2⟩, rfl⟩⟩
  have : IsIso j := NatIso.isIso_of_isIso_app _
  exact Canon.IsContractibleSSet.of_isWeakEquivalence j (.of_isIso j)
    (Rotation.isContractible_emptyPart _ x)

/-- The bordisms over one level among those of the union. -/
def toOrientedUnion :
    forgetLast ⋙ appendLast ⋙ orientedRegular.toDiagram ⟶ orientedUnion.toDiagram :=
  Sub.lift levelInclusion orientedUnion fun z ↦ Or.inr ⟨z, rfl⟩

/-- The products of curves in the union. -/
def unionProduct : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ orientedUnion.toDiagram :=
  Functor.whiskerLeft forgetLast orientedLevel ≫ toOrientedUnion

/-- They are the oriented products. -/
theorem unionProduct_ι : unionProduct ≫ orientedUnion.ι = orientedProduct := by
  rw [unionProduct, Category.assoc]
  exact Extension.orientedLevel_levelInclusion

/-- The products are injective. -/
theorem mono_unionProduct : Mono unionProduct := by
  have := Extension.mono_levelInclusion
  have : Mono (Functor.whiskerLeft forgetLast orientedLevel) := mono_of_mono_fac
    (show Functor.whiskerLeft forgetLast orientedLevel ≫
        Functor.whiskerLeft forgetLast orientedSlice = 𝟙 _ by
      rw [← Functor.whiskerLeft_comp, Extension.orientedLevel_orientedSlice]
      rfl)
  have : Mono (unionProduct ≫ orientedUnion.ι) :=
    inferInstanceAs (Mono (Functor.whiskerLeft forgetLast orientedLevel ≫ levelInclusion))
  exact mono_of_mono unionProduct orientedUnion.ι

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Theories see the union as the products of curves. -/
theorem isWeakEquivalence_precomp_unionProduct (hC : IsSymmetricMonoidalComplete C) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp unionProduct (Functor.uncurry.obj C)) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Extension.mono_levelInclusion
  have hloc : Local.IsLocal toOrientedUnion :=
    isLocal_lift_union levelInclusion orientedEmpty (Rotation.isContractible_emptyPart _)
      isContractible_preimage_orientedEmpty
  have hlev : HigherCat.IsWeakEquivalence
      (coherentNat.precomp toOrientedUnion (Functor.uncurry.obj C)) := by
    refine ((Bridge.isWeakEquivalence_iff _).1 ?_)
    refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
      (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom)).1 ?_
    exact (Bridge.precomp_coherentNatIso toOrientedUnion (Functor.uncurry.obj C)).symm ▸
      (Canon.IsWeakEquivalence.of_isIso _).comp
        (hloc.isWeakEquivalence (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  rw [unionProduct, coherentNat.precomp_comp]
  exact hlev.comp (Bridge.isWeakEquivalence_precomp
    (fun d ↦ Extension.isWeakEquivalence_orientedLevel_app (forgetLast.obj d)) hK)

/-- Restrictions of maps compose. -/
theorem precomp_precomp_app {X Y Z : Local.Diagram 2} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (z : (mapSpace Z (Local.model C)) _⦋0⦌) :
    (mapSpace.precomp φ (Local.model C)).app (op ⦋0⦌)
        ((mapSpace.precomp ψ (Local.model C)).app (op ⦋0⦌) z) =
      (mapSpace.precomp (φ ≫ ψ) (Local.model C)).app (op ⦋0⦌) z := by
  rw [Canon.mapSpace.precomp_comp]
  rfl

/-- Restrictions of theories are those of their maps. -/
theorem precomp_coherentNatIso_app {T T' : Local.Diagram 2} (φ : T ⟶ T')
    (Z : (coherentNat T' (Functor.uncurry.obj C)) _⦋0⦌) :
    (mapSpace.precomp φ (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso T' (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) Z) =
      (Bridge.coherentNatIso T (Functor.uncurry.obj C)).hom.app (op ⦋0⦌)
        ((coherentNat.precomp φ (Functor.uncurry.obj C)).app (op ⦋0⦌) Z) := by
  have e := congrArg (fun f ↦ f.app (op ⦋0⦌) Z)
    (Bridge.precomp_coherentNatIso φ (Functor.uncurry.obj C))
  exact e.symm

/-- Over a theory of curves which is a point on the empty curves, the union has a theory which
reads the cuts and is that point on the bordisms without points. -/
theorem exists_unionTheory
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    {p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyCurves.ι (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)).app (op ⦋0⦌) p) :
    ∃ x : (coherentNat orientedUnion.toDiagram (Functor.uncurry.obj C)) _⦋0⦌,
      (coherentNat.precomp unionProduct (Functor.uncurry.obj C)).app (op ⦋0⦌) x = u ∧
        (mapSpace.precomp toOrientedUnion (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) x) =
          (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
            (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) ∧
        (mapSpace.precomp (Sub.homOfLE (show orientedEmpty ≤ orientedUnion from
              fun _ _ _ h ↦ Or.inl h)) (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) x) =
          (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (Local.model C)).app (op ⦋0⦌) p := by
  let G := Functor.uncurry.obj C
  have := Extension.mono_levelInclusion
  let x₁ := (Bridge.coherentNatIso _ G).hom.app (op ⦋0⦌) u
  let S := (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
    (op ⦋0⦌) x₁
  let E := (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (Local.model C)).app (op ⦋0⦌) p
  let Q := Sub.preimage levelInclusion orientedEmpty
  let k : Q.toDiagram ⟶ emptyCurves.toDiagram :=
    Sub.lift (Q.ι ≫ Functor.whiskerLeft forgetLast orientedSlice) emptyCurves fun {d L} z ↦
      orientedSlice_mem_emptyCurves z.1 ((mem_orientedEmpty_iff (d := d) z.1).1 z.2)
  have hagree : (mapSpace.precomp (preimageMap levelInclusion orientedEmpty) (Local.model C)).app
      (op ⦋0⦌) E = (mapSpace.precomp Q.ι (Local.model C)).app (op ⦋0⦌) S := by
    have hk := congrArg ((mapSpace.precomp k (Local.model C)).app (op ⦋0⦌)) hp
    rw [precomp_precomp_app, precomp_precomp_app] at hk
    rw [show k ≫ emptyCurves.ι = Q.ι ≫ Functor.whiskerLeft forgetLast orientedSlice from rfl,
      show k ≫ toPoint emptyCurves.toDiagram =
          preimageMap levelInclusion orientedEmpty ≫ toPoint orientedEmpty.toDiagram from
        NatTrans.ext (funext fun d ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)] at hk
    simp only [S, E]
    rw [precomp_precomp_app, precomp_precomp_app]
    exact hk.symm
  obtain ⟨g, hgE, hgS⟩ :=
    exists_union_value levelInclusion orientedEmpty (Local.model C) E S hagree
  let x := (Bridge.coherentNatIso orientedUnion.toDiagram G).inv.app (op ⦋0⦌) g
  have hx' : (Bridge.coherentNatIso orientedUnion.toDiagram G).hom.app (op ⦋0⦌) x = g :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) g) (Bridge.coherentNatIso orientedUnion.toDiagram G).inv_hom_id
  have hx : (coherentNat.precomp unionProduct G).app (op ⦋0⦌) x = u := by
    refine ((mono_iff_injective ((Bridge.coherentNatIso _ G).hom.app (op ⦋0⦌))).1 inferInstance) ?_
    rw [← precomp_coherentNatIso_app, hx', unionProduct]
    refine (precomp_precomp_app _ _ _).symm.trans ((congrArg _ hgS).trans ?_)
    simp only [S]
    rw [precomp_precomp_app, ← Functor.whiskerLeft_comp,
      Extension.orientedLevel_orientedSlice, Functor.whiskerLeft_id', Canon.mapSpace.precomp_id]
    rfl
  exact ⟨x, hx, (congrArg _ hx').trans hgS, (congrArg _ hx').trans hgE⟩

/-- **The oriented theory reading the cuts.** Let `u` be a point on the empty curves. If the
constant fixed point at the pullback of `W` shares a component with the fixed theory of a fixed
point over the cap `v`, some theory in the component of `W` reads the cuts of `u` on the bordisms
over one level, is that point on all bordisms without points, and has its vertex in the component
of `v`. -/
theorem exists_positiveLift_empty (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    {p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyCurves.ι (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (Local.model C)).app (op ⦋0⦌) p)
    (v : (fieldsFibre C u) _⦋0⦌)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (a : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints planeRotations
        (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u))) _⦋0⦌)
    (ha : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) a =
        (fibreComparison C u).app (op ⦋0⦌) v)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌)
    (hb : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel C).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))))
    (h : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      SSet.π₀.mk b = SSet.π₀.mk
        ((fixedTheories C ((smoothTheory C).app (op ⦋0⦌) u)).app
          (op ⦋0⦌) a)) :
    ∃ (W' : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj C)) _⦋0⦌) (v' : (fieldsFibre C u) _⦋0⦌),
      SSet.π₀.mk W' = SSet.π₀.mk W ∧
        (mapSpace.precomp levelInclusion (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W') =
          (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
            (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) ∧
        (mapSpace.precomp orientedEmpty.ι (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W') =
          (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (Local.model C)).app (op ⦋0⦌) p ∧
        (fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v' =
          (positiveVertices C).app (op ⦋0⦌) W' ∧
        SSet.π₀.mk v' = SSet.π₀.mk v := by
  have := mono_unionProduct
  obtain ⟨x, hx, hS, hE⟩ := exists_unionTheory u hp
  obtain ⟨W', v', hW, hW', hv', hvv⟩ := exists_positiveLift hC u v W
    (π₀_mk_positiveVertex_eq hC hd u v W a ha b hb h) orientedUnion.ι unionProduct unionProduct_ι
    (isWeakEquivalence_precomp_unionProduct hC) x hx
  have hU : (mapSpace.precomp orientedUnion.ι (Local.model C)).app (op ⦋0⦌)
      ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W') =
        (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) x := by
    rw [← hW', precomp_coherentNatIso_app]
  refine ⟨W', v', hW, ?_, ?_, hv', hvv⟩
  · rw [← hS, ← hU, precomp_precomp_app]
    rfl
  · rw [← hE, ← hU, precomp_precomp_app]
    rfl

/-- Framed bordisms without critical points over one level as oriented ones. -/
def orientPlane : appendLast ⋙ planeRegular.toDiagram ⟶ appendLast ⋙ orientedRegular.toDiagram :=
  Functor.whiskerLeft appendLast (inv planeFrames ≫ positiveFrames)

/-- The oriented frames of bordisms without critical points are theirs. -/
theorem inv_planeFrames_positiveFrames :
    inv planeFrames ≫ positiveFrames ≫ orientedRegular.ι =
      planeRegular.ι ≫ frameAt (QuotientGroup.mk 1 : Signs 2) := by
  refine (IsIso.inv_comp_eq planeFrames).2 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  change (CobordismLow.Slices.regularSub (framingStructure 2)).ι ≫
      Extension.pairingAt (QuotientGroup.mk 1 : Signs 2) =
    ((CobordismLow.Slices.regularSub (framingStructure 2)).ι ≫ CobordismLow.Slices.framesIso.hom) ≫
      CobordismLow.Slices.framesIso.inv ≫ Extension.pairingAt (QuotientGroup.mk 1 : Signs 2)
  rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- Over one level the positive frames are the oriented ones. -/
theorem planeInclusion_frameAt :
    planeInclusion ≫ planeRegular.ι ≫ frameAt (QuotientGroup.mk 1 : Signs 2) =
      Functor.whiskerLeft forgetLast orientPlane ≫ levelInclusion := by
  rw [← inv_planeFrames_positiveFrames, ← Category.assoc (inv planeFrames),
    ← Category.assoc planeInclusion]
  refine NatTrans.ext (funext fun d ↦ ?_)
  exact congrArg (· ≫ orientedRegular.ι.app d)
    ((inv planeFrames ≫ positiveFrames).naturality (appendLastAdjunction.counit.app d))

/-- The frame singled out by the orientation keeps the slices. -/
theorem positiveFrames_slice (d : Local.Index 2) :
    positiveFrames.app d ≫ regularFrame.app d ≫ ofRegular d ≫
        (Extension.forgetColour Directions).app (forgetLast.obj d) =
      ofRegular d ≫ (Extension.forgetColour Directions).app (forgetLast.obj d) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_
  · rfl
  let σ : StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) L.unop := z.1
  let q := CobordismLow.Slices.levelBase (σ := σ.family) z.2 ⟨p, hp'⟩
  refine funext fun _ ↦ ?_
  change CobordismLow.Slices.sliceVector (Extension.orientedFrame (Quotient.mk _
      ((QuotientGroup.mk 1 : Signs 2), σ.str.vec q))) =
    CobordismLow.Slices.sliceVector (σ.str.vec q)
  rw [Extension.sliceVector_orientedFrame]
  · rw [Extension.signDet_mk, show ((1 : Matrix.orthogonalGroup (Fin 2) ℝ).1).det = 1 from
      Matrix.det_one, one_smul]
  · intro h₀
    refine CobordismLow.Slices.lastTimes_ne_zero (σ := σ.family) z.2 σ.str q
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg ((σ.str.vec q 1).2 1)]) (sq_nonneg _))
    · exact pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg ((σ.str.vec q 0).2 1)]) (sq_nonneg _))

/-- **Framed and oriented cuts agree** once colours are forgotten. -/
theorem orientPlane_orientedSlice :
    orientPlane ≫ orientedSlice = planeSlice ≫ Extension.forgetColour Directions := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  let y := appendLast.obj x
  let e := CobordismLow.Slices.forgetAppendIso.hom.app x
  have hn : (fieldBord (colouredFrameType Directions)).map e ≫
        (Extension.forgetColour Directions).app x =
      (Extension.forgetColour Directions).app (forgetLast.obj y) ≫
        (fieldBord (frameType 1 1)).map e :=
    (Extension.forgetColour Directions).naturality e
  change ((inv planeFrames).app y ≫ positiveFrames.app y) ≫ regularFrame.app y ≫
      (ofRegular y ≫ (fieldBord (colouredFrameType Directions)).map e) ≫
        (Extension.forgetColour Directions).app x =
    ((inv planeFrames).app y ≫ ofRegular y ≫ (fieldBord (colouredFrameType Directions)).map e) ≫
        (Extension.forgetColour Directions).app x
  simp only [Category.assoc]
  rw [hn, reassoc_of% (positiveFrames_slice y)]

variable {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
  {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌}

/-- The pullback of a theory which reads the cuts reads the cuts of coloured curves. -/
theorem precomp_planeInclusion_frameAt
    (hW : (mapSpace.precomp levelInclusion (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)) :
    (mapSpace.precomp planeInclusion (Local.model C)).app (op ⦋0⦌)
        ((mapSpace.precomp (planeRegular.ι ≫ frameAt (QuotientGroup.mk 1 : Signs 2))
          (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W)) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)).app (op ⦋0⦌)
        ((mapSpace.precomp RotationSphere.forgetColour (Local.model C)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)) := by
  rw [precomp_precomp_app, planeInclusion_frameAt, ← precomp_precomp_app, hW,
    precomp_precomp_app, precomp_precomp_app, ← Functor.whiskerLeft_comp,
    orientPlane_orientedSlice, Functor.whiskerLeft_comp]
  rfl

/-- The pullback of a theory which is a point on the bordisms without points is that point on
them. -/
theorem precomp_emptyPlane_frameAt {p : (mapSpace pointDiagram (Local.model C)) _⦋0⦌}
    (hW : (mapSpace.precomp orientedEmpty.ι (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (Local.model C)).app (op ⦋0⦌) p) :
    (mapSpace.precomp emptyPlane.ι (Local.model C)).app (op ⦋0⦌)
        ((mapSpace.precomp (planeRegular.ι ≫ frameAt (QuotientGroup.mk 1 : Signs 2))
          (Local.model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W)) =
      (mapSpace.precomp (toPoint emptyPlane.toDiagram) (Local.model C)).app (op ⦋0⦌) p := by
  let k : emptyPlane.toDiagram ⟶ orientedEmpty.toDiagram :=
    Sub.lift (emptyPlane.ι ≫ planeRegular.ι ≫ frameAt (QuotientGroup.mk 1 : Signs 2))
      orientedEmpty fun {d L} z ↦ by
        have e := (Extension.value_frameAt (QuotientGroup.mk 1 : Signs 2)
          ((planeRegular.ι.app d).app L z.1)).1
        exact (congrArg BordismFamily.total e).trans z.2
  rw [precomp_precomp_app]
  have h := congrArg ((mapSpace.precomp k (Local.model C)).app (op ⦋0⦌)) hW
  rw [precomp_precomp_app, precomp_precomp_app] at h
  exact h.trans (congrArg (fun f ↦ (mapSpace.precomp f (Local.model C)).app (op ⦋0⦌) p)
    (NatTrans.ext (funext fun d ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- The pullback of a theory which reads the cuts restricts to the theory without colours. -/
theorem restrictFields_frameAt_eq
    (hW : (mapSpace.precomp levelInclusion (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)) :
    (restrictFields C).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W) =
      (forgetColourTheory C).app (op ⦋0⦌) u := by
  let t := (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌)
    ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)
  have h := restrictFields_planeExtension
    (precomp_regularFields_sliceTheory (precomp_planeInclusion_frameAt hW)) t
    ((congrArg _ (precomp_coherentNatIso_app (frameAt (QuotientGroup.mk 1 : Signs 2)) W).symm).trans
      (precomp_precomp_app _ _ _))
  refine Eq.trans ?_ h
  let x := (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2))
    (Functor.uncurry.obj C)).app (op ⦋0⦌) W
  exact congrArg ((restrictFields C).app (op ⦋0⦌))
    (congrArg (fun f ↦ f.app (op ⦋0⦌) x)
      (Bridge.coherentNatIso (fieldBord (frameType 2 2))
        (Functor.uncurry.obj C)).hom_inv_id).symm

/-- For a theory which reads the cuts the moved lengths are constant. -/
theorem restrict_lengthPairing_eq_const
    (hW : (mapSpace.precomp levelInclusion (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)) :
    coherentNat.restrict lengthPairing map_lengthPairing W =
      SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) := by
  let G := Functor.uncurry.obj C
  let H := RotationSphere.fieldProduct ≫ frameAt (QuotientGroup.mk 1 : Signs 2)
  have h : (coherentNat.precomp H G).app (op ⦋0⦌) W =
      (coherentNat.precomp RotationSphere.forgetColour G).app (op ⦋0⦌) u := by
    refine Eq.trans ?_ (restrictFields_frameAt_eq hW)
    rw [coherentNat.precomp_comp, NatTrans.comp_app_apply]
    rfl
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  let c := (L.unop.const ⦋0⦌ 0).op
  have hL : (coherentNat.precomp H G).app L ((coherentNat _ G).map c W) =
      (coherentNat.precomp RotationSphere.forgetColour G).app L ((coherentNat _ G).map c u) := by
    rw [NatTrans.naturality_apply, h, ← NatTrans.naturality_apply]
  refine Eq.trans ?_ (NatTrans.naturality_apply (coherentNat.precomp RotationSphere.forgetColour G)
    c u)
  refine Subtype.ext (funext fun n ↦ funext fun σ ↦ ?_)
  let β : (Δ[L.unop.len] : SSet.{0}) ⟶ Δ[1] := SSet.yonedaEquiv.symm t
  let D := deformMap lengthPath isAdmissible_lengthPath (forgetLast.obj σ.left)
  have hσ := congrArg (fun z ↦ z.1 n σ) hL
  change pairTwist Δ[1] Δ[n] (lengthPairing σ.left) β ≫ ((coherentNat _ G).map c W).1 n σ =
    RotationSphere.forgetColour.app σ.left ▷ _ ≫ ((coherentNat _ G).map c u).1 n σ
  change H.app σ.left ▷ _ ≫ ((coherentNat _ G).map c W).1 n σ =
    RotationSphere.forgetColour.app σ.left ▷ _ ≫ ((coherentNat _ G).map c u).1 n σ at hσ
  rw [show pairTwist Δ[1] Δ[n] (lengthPairing σ.left) β =
      pairTwist Δ[1] Δ[n] D β ≫ H.app σ.left ▷ _ from rfl, Category.assoc, hσ, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine SSet.hom_ext fun K ↦ ?_
  ext x
  refine Prod.ext ?_ rfl
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- **The vertex of a theory which reads the cuts** is its pullback on the nose over the theory of
curves. -/
theorem positiveVertices_eq_strictVertex
    (hW : (mapSpace.precomp levelInclusion (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model C)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)) :
    (positiveVertices C).app (op ⦋0⦌) W =
      (fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌)
        (strictVertex (restrictFields C) _ (restrictFields_frameAt_eq hW)) := by
  let G := Functor.uncurry.obj C
  have hu : (coherentNat.precomp orientedProduct G).app (op ⦋0⦌) W = u := by
    refine (mono_iff_injective ((Bridge.coherentNatIso _ G).hom.app (op ⦋0⦌))).1 inferInstance ?_
    rw [← precomp_coherentNatIso_app, ← Extension.orientedLevel_levelInclusion,
      ← precomp_precomp_app, hW, precomp_precomp_app, ← Functor.whiskerLeft_comp,
      Extension.orientedLevel_orientedSlice, Functor.whiskerLeft_id', Canon.mapSpace.precomp_id]
    rfl
  rw [positiveVertices_app, positiveCap, strictVertex]
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, fibreInclusion, hoPullback.map_fst, Category.comp_id,
      hoPullback.mk_fst, hoPullback.lift_fst]
  · simp only [Category.assoc, fibreInclusion, hoPullback.map_snd]
    rw [← Category.assoc, ← Category.assoc, hoPullback.mk_snd, hoPullback.lift_snd, hu]
  · simp only [Category.assoc, fibreInclusion, hoPullback.map_path, CategoryTheory.Functor.map_id,
      Category.comp_id, hoPullback.mk_path, hoPullback.lift_path]
    rw [restrict_lengthPairing_eq_const hW, SSet.comp_const, ← Category.assoc, SSet.const_comp,
      restrictFields_frameAt_eq hW, pathSpace.const, ← MonoidalClosed.curry_natural_left]
    exact congrArg MonoidalClosed.curry (by simp [SSet.comp_const])

end FusionFieldTheory.TwoDim
