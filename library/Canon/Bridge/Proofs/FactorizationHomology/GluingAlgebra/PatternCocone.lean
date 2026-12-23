/-
The disc cocone of the surface of a gluing pattern in a factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Laws
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.EmptyValue
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadRestricted
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.JointPath

/-!
# The disc cocone of the surface of a gluing pattern

For a map on surfaces left Kan extended from the disks, which sends the attachments along the
collar of the surface of a gluing pattern to an action and its empty surface to an object, the
values read at the surface form a disc cocone exhibiting factorization homology with that object
as the distinguished one; at tame planes it compares with the values at families of planes.

## Main results

* `FactorizationHomology.Bridge.small_markedInterval_surface`: the surface is small.
* `FactorizationHomology.Bridge.exists_patternCocone`: the cocone and the comparison.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

/-- The surface of a gluing pattern is small. -/
theorem small_markedInterval_surface {n : ℕ} (P : Surface.GluingPattern n) :
    Small.{w} (GluingPattern.markedInterval.surface.{w + 1} P) := by
  have : Small.{w} (ofPattern P).Surface := small_map (equivShrink.{0} _)
  exact small_map (surfaceHomeomorph.{w + 1} P).toEquiv.symm

section OfLE

open DiskFunctor

variable {k : Type w} [CommRing k]
  {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P' P₀ : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) → Prop}
  (G : DiskFunctor.{w, w + 1} hC P') (h : ∀ X, P₀ X → P' X)
  (h₀ : ∀ X : Surface.{w + 1} false, Surface.IsDiskUnion false X →
    P₀ ((singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).obj X))
  (V : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ (unionRestriction (G.ofLE h) h₀).obj X)
  (e : ∀ X, (unionRestriction (G.ofLE h) h₀).obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 ((unionRestriction (G.ofLE h) h₀).obj X))
  (L : ((unionRestriction (G.ofLE h) h₀).conj V i e hie hei).LinearStructure k)

/-- A linear structure of a restricted functor, as one of the functor restricted at once. -/
abbrev linearOfLE :
    ((unionRestriction G fun X hX => h _ (h₀ X hX)).conj V i e hie hei).LinearStructure k :=
  L

/-- A universal restricted cocone is one of the functor restricted at once. -/
theorem isUniversal_linearOfLE {S : Surface.{w + 1} false}
    {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    (H : G.PathCocone (Mfld2Op.single S) D.carrier)
    (hU : L.IsUniversal (restrictedCoconeLE G h h₀ V i e hie hei H)) :
    (linearOfLE G h h₀ V i e hie hei L).IsUniversal
      (restrictedCocone G (fun X hX => h _ (h₀ X hX)) V i e hie hei H) :=
  hU

end OfLE

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] {M : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalRightAction A.carrier M.carrier]
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))

/-- The category of a disjoint union of planes. -/
abbrev unionValue (X : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X}) :
    Cat.{w, w + 1} :=
  Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier

/-- An object of it as one of the value at the family of one union. -/
abbrev unionObjIn (X : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X}) :=
  oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X)

/-- The value at the family of one union as that category. -/
abbrev unionObjOut (X : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X}) :=
  oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X)

/-- The linear structure of the values at unions of planes. -/
abbrev familiesLinear :
    ((unionRestriction (familiesReading 𝔽) fun _ _ => trivial).conj (unionValue hA) (unionObjIn hA)
      (unionObjOut hA) (fun _ => oneIncl_comp_oneEval _)
      (fun _ => oneEval_comp_oneIncl _)).LinearStructure k :=
  linearOfLE (familiesReading 𝔽) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
    isDiskFamily_singleObj (unionValue hA) (unionObjIn hA) (unionObjOut hA)
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _) (diskReadingLinear hA)

/-- The products at the unions of planes, from those at all families, are universal. -/
theorem isUniversal_ofDisk_products {K : PlaneCoordinates (disksReading 𝔽) A.carrier}
    (Q : PlaneMultiplication K)
    (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
      ⟨Disk2Op.planes 1, K.mem 1⟩ = PrOp.Fam.single A)
    (he : (K.one ⋙ oneEval eB).IsEquivalence)
    (hl : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) :
    (Q.ofDisk.products.transfer (familyModelMap (familiesReading 𝔽) (fun _ _ => trivial)
      (K.ofDisk 𝔽).mem (unionValue hA) (unionObjIn hA) (unionObjOut hA)
      (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _))).IsUniversal
        (familiesLinear hA) :=
  fun n => isUniversal_unionProducts hA Q eB he hl n

variable {n : ℕ} {P : Surface.GluingPattern n}

/-- The values at the surface of a gluing pattern are universal on unions of planes. -/
theorem isUniversal_surfaceRestricted
    (hF : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽)
    (hS : SendsAttachmentsTo 𝔽 (GluingPattern.collarHom.{w + 1} P) A M) :
    (familiesLinear hA).IsUniversal (D := ofPr M) (restrictedCocone (familiesReading 𝔽)
      (fun _ _ => trivial) (unionValue hA) (unionObjIn hA) (unionObjOut hA)
      (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
      (((familiesReading 𝔽).tautCocone
        ⟨Mfld2Op.single (GluingPattern.markedInterval.surface.{w + 1} P), trivial⟩).postcomp
          (surfaceEquiv hS).inverse)) := by
  have hsmall := small_markedInterval_surface.{w} P
  obtain ⟨E, eM, -, hU⟩ := exists_isUniversal_allTautCocone hA hsmall (hF _ hsmall)
  obtain rfl : M = E := eq_of_single_eq_single ((readObj_single hS).symm.trans eM)
  rw [show (surfaceEquiv hS).inverse = oneEval eM from singleEquiv_inverse _]
  exact isUniversal_linearOfLE (familiesReading 𝔽) (P₀ := IsDiskFamily.{w})
    (fun _ _ => trivial) isDiskFamily_singleObj (unionValue hA) (unionObjIn hA) (unionObjOut hA)
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _) (diskReadingLinear hA)
    (D := ofPr M) _ hU

variable [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier]

section Bundle

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P' : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  (G : DiskFunctor.{w, w + 1} hC P')
  (hP : ∀ X : Surface.{w + 1} false, Surface.IsDiskUnion false X →
    P' ((singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).obj X))
  (V : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ (unionRestriction G hP).obj X) (e : ∀ X, (unionRestriction G hP).obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X)) (hei : ∀ X, e X ⋙ i X = 𝟭 ((unionRestriction G hP).obj X))
  {K : PlaneCoordinates G A.carrier} (Q : PlaneMultiplication K)
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  (hX : P' (Mfld2Op.single (GluingPattern.markedInterval.surface.{w + 1} P)))
  (ι : D.carrier ≌ G.obj ⟨_, hX⟩)
  {L : ((unionRestriction G hP).conj V i e hie hei).LinearStructure k}

/-- A universal restricted cocone gives the disc cocone, its comparison and its value at no
planes. -/
theorem exists_cocone_of_isUniversal
    (hQ : (Q.products.transfer (familyModelMap G hP K.mem V i e hie hei)).IsUniversal L)
    (hl : Q.products.Laws) (hU : L.IsUniversal (surfaceRestricted G hP V i e hie hei P hX ι))
    {O : D.carrier}
    (hO : ∀ y, Nonempty ((Q.surfaceValue ι
      (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) K.mem)).obj y Fin.elim0 ≅ O)) :
    ∃ τ : Canon.DiscCocone k A.carrier D.carrier (ofPattern P).orientation,
      τ.IsFactorizationHomology ∧ Nonempty (τ.distinguished ≅ O) ∧
        Nonempty (DiscSystem.Comparison
          (Q.surfaceOps ι (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) K.mem))
          (⟨τ.relabel, τ.fuse, τ.unit⟩ : DiscSystem.Ops
            (S := DiscSystem.disc (ofPattern P).orientation) τ.value)
          (DiscSystem.smoothPatternMap.{w + 1} P) (𝟭 _)) := by
  obtain ⟨d⟩ := nonempty_surfaceDiscCocone_distinguished_iso G hP V i e hie hei P Q hX ι hQ hl
    hU.isLinearLeg ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨d'⟩ := hO ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  exact ⟨_, isFactorizationHomology_surfaceDiscCocone G hP V i e hie hei P Q hX ι hQ hl hU,
    ⟨d ≪≫ d'⟩, ⟨surfaceComparison G hP V i e hie hei P Q hX ι hQ hl hU.isLinearLeg⟩⟩

end Bundle

include hA in
/-- **The disc cocone of the surface of a gluing pattern** in a factorization homology. -/
theorem exists_patternCocone
    (hF : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽)
    (hS : SendsAttachmentsTo 𝔽 (GluingPattern.collarHom.{w + 1} P) A M)
    {O : M.carrier}
    (hO : SendsEmptyTo 𝔽 (GluingPattern.markedInterval.surface.{w + 1} P) M O)
    {K : PlaneCoordinates (disksReading 𝔽) A.carrier} (Q : PlaneMultiplication K)
    (hQ : Q.IsBalanced)
    (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
      ⟨Disk2Op.planes 1, K.mem 1⟩ = PrOp.Fam.single A)
    (he : (K.one ⋙ oneEval eB).IsEquivalence)
    (hl : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) :
    ∃ τ : Canon.DiscCocone k A.carrier (ofPr M).carrier (ofPattern P).orientation,
      τ.IsFactorizationHomology ∧ Nonempty (τ.distinguished ≅ O) ∧
        Nonempty (DiscSystem.Comparison
          (Q.ofDisk.surfaceOps (surfaceEquiv hS)
            (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) (K.ofDisk 𝔽).mem))
          (⟨τ.relabel, τ.fuse, τ.unit⟩ : DiscSystem.Ops
            (S := DiscSystem.disc (ofPattern P).orientation) τ.value)
          (DiscSystem.smoothPatternMap.{w + 1} P) (𝟭 _)) :=
  exists_cocone_of_isUniversal (familiesReading 𝔽) (fun _ _ => trivial) (unionValue hA)
    (unionObjIn hA) (unionObjOut hA) (fun _ => oneIncl_comp_oneEval _)
    (fun _ => oneEval_comp_oneIncl _) Q.ofDisk (D := ofPr M) trivial (surfaceEquiv hS)
    (isUniversal_ofDisk_products hA Q eB he hl) hQ.ofDisk.laws_products
    (isUniversal_surfaceRestricted hA hF hS) (nonempty_surfaceValue_zero_iso hS hO Q.ofDisk)

end FactorizationHomology.Bridge

end
