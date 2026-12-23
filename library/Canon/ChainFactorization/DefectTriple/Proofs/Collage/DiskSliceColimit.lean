/-
Colimits over the disks in the coherent nerve of unions of pieces.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Underlying
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PieceUnionNerve
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Colimits over the disks among unions of pieces

A map extended by colimits from the unions of disks is, in the coherent nerve of unions of pieces,
the colimit of its values on the slice of the unions of disks over each union.  A union mapping to
that of one piece has plain split pieces only, so over one piece the disks may be taken to be
plain split cubes.

See more: Lurie, *Higher topos theory*, Definition 4.3.2.2; Ayala–Francis–Tanaka, *Factorization
homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isColimitCylinder_fullSlice`
* `FieldTheoryResults.DefectTriple.fullSlice_isDisk_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat ChainFactorization
open InfinityCat.OperadicNerve InfinityCat.Rectification InfinityCat.DiskKanExtension
open FactorizationHomology
open SSet.overVertex (fullSlice forget)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The collapsing cylinders on parts of slices commute with maps. -/
theorem partSliceMap_slimCocone {X Z Y : SSet.{1}} (f : X ⟶ Z) {P : X _⦋0⦌ → Prop}
    {Q : Z _⦋0⦌ → Prop} (hPQ : ∀ a, P a → Q (f.app _ a)) (x : X _⦋0⦌) (g : Z ⟶ Y) :
    partSliceMap f hPQ x ▷ Δ[1] ≫ (fullSlice (f.app _ x) Q).ι ▷ Δ[1] ≫
        altSliceOver.slimCocone (f.app _ x) ≫ g =
      (fullSlice x P).ι ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ f ≫ g := by
  have e : partSliceMap f hPQ x ≫ (fullSlice (f.app _ x) Q).ι =
      (fullSlice x P).ι ≫ SSet.overVertex.mapTo f x := Subcomplex.lift_ι _ _
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc,
    reassoc_of% (altSliceOver.mapTo_slimCocone f x)]

/-- Colimit cylinders on the same part are the same. -/
theorem isColimitCylinder_congr_subcomplex {B Y : SSet.{1}} {A A' : B.Subcomplex} (e : A = A')
    {k : B ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (h : IsColimitCylinder (A.ι ▷ Δ[1] ≫ k) z) : IsColimitCylinder (A'.ι ▷ Δ[1] ≫ k) z := by
  subst e
  exact h

/-- A vertex of a slice of a coherent nerve gives a morphism to the object. -/
theorem nonempty_hom_of_overVertex {C : Type 1} [Category.{0} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {x : (SimplicialNerve (Objects hC)) _⦋0⦌} (w : (SSet.overVertex x) _⦋0⦌) :
    Nonempty (Canon.coherentNerve.point (C := Objects hC) ((forget x).app _ w) ⟶
      Canon.coherentNerve.point (C := Objects hC) x) := by
  obtain ⟨s, hs⟩ := w
  let S : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 2))) (Objects hC) := s
  have h₁ : S.obj ⟨⟨1⟩⟩ = Canon.coherentNerve.point (C := Objects hC) x :=
    congrArg (fun T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1)))
      (Objects hC) => T.obj ⟨⟨0⟩⟩) hs
  exact ⟨(CoherentNerve.underlying S).map (CoherentNerve.edgePath (⟨0⟩ : ULift.{0} (Fin 2)) ⟨1⟩
    (Fin.zero_le (1 : Fin 2))) ≫ eqToHom h₁⟩

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- A map extended from the unions of disks lies over pointed finite sets. -/
theorem IsExtendedFrom.comp_eq_defectProj {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F) :
    F ≫ q = defectProj d n := by
  obtain ⟨b, hb, hbF, -⟩ := hF
  rw [InfinityCat.CatTransfer.comp_eq_of_areNaturallyEquivalentOver hbF]
  exact (Category.assoc _ _ _).trans
    ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{1}) (p := q))).trans
      ((Category.assoc _ _ _).symm.trans hb))

variable (d n) in
/-- The coherent nerve of unions of pieces. -/
abbrev unionsNerve : SSet.{1} :=
  SimplicialNerve (Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
    DefectPiece.continuous_comp))

/-- The union of a vertex. -/
abbrev vertexUnion (v : (unionsNerve d n) _⦋0⦌) : DefectUnion d n :=
  Canon.coherentNerve.point (C := Objects (FormalUnion.continuous_comp
    (UA := DefectPiece.points d n) DefectPiece.continuous_comp)) v

/-- The vertex of a union. -/
abbrev unionVertex (S : DefectUnion d n) : (unionsNerve d n) _⦋0⦌ :=
  CoherentNerve.objVertex (show Objects (FormalUnion.continuous_comp
    (UA := DefectPiece.points d n) DefectPiece.continuous_comp) from S)

variable (d n) in
/-- Single unions of pieces in the underlying infinity-category. -/
abbrev defectUnderlying : unionsNerve d n ⟶ (underlying (defectProj d n) : SSet.{1}) :=
  toUnderlying (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map

/-- A vertex all whose pieces have the property. -/
abbrev HasAtoms (P : DefectPiece d n → Prop) (v : (unionsNerve d n) _⦋0⦌) : Prop :=
  DefectUnion.All P (vertexUnion v)

/-- **An extended map is the colimit over the unions of disks in the slice of each union.** -/
theorem IsExtendedFrom.isColimitCylinder_fullSlice [hq : InfinityCat.IsSymmetricMonoidal q]
    {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hFq : F ≫ q = defectProj d n)
    (v : (unionsNerve d n) _⦋0⦌) :
    IsColimitCylinder
      ((fullSlice v (HasAtoms DefectPiece.IsDisk)).ι ▷ Δ[1] ≫ altSliceOver.slimCocone v ≫
        defectUnderlying d n ≫ underlyingMap F hFq)
      ((defectUnderlying d n ≫ underlyingMap F hFq).app _ v) := by
  obtain ⟨b, hb, hbF, hcol⟩ := hF
  have hπ := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := hπ.1
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (defectNerve d n) := quasicategory_of_innerFibration (defectProj d n)
  have : Quasicategory (underlying (defectProj d n) : SSet.{1}) :=
    quasicategory_fibre (defectProj d n) _
  let P : (defectNerve d n) _⦋0⦌ → Prop := piecesPart DefectPiece.IsDisk
  let D := ((defectNerve d n).fullSubcomplex_o P).preimage (underlying (defectProj d n)).ι
  have : Quasicategory (D : SSet.{1}) := by
    simp only [D]
    rw [SSet.preimage_fullSubcomplex]
    exact SSet.quasicategory_fullSubcomplex _
  let x₀ := (defectUnderlying d n).app _ v
  have hsec : IsColimitCylinder
      (Canon.RelativeExtension.sliceCocone (defectProj d n ≫ toSegalNerve) (P := P)
        (sectionOfMap _ hb) x₀.1 (𝟙 _))
      (Canon.RelativeExtension.vertexValue (defectProj d n ≫ toSegalNerve) (sectionOfMap _ hb)
        x₀.1 (𝟙 _)) := by
    have : Quasicategory ((FinPtd.ofSegal.{1} ⋙ straighten q).obj
        (Canon.RelativeExtension.vertexObj (defectProj d n ≫ toSegalNerve) x₀.1)) :=
      quasicategory_straightenObj hc _
    by_cases hx : P x₀.1
    · exact Canon.RelativeExtension.isColimitCylinder_sliceCocone_of_prop _ hx _
    · exact hcol _ hx
  have hbase : (b ≫ elementsToTotal q) ≫ q = defectProj d n :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{1}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  have hkan := (isLeftKanExtendedAt_of_hasSectionColimit hπ
    (exists_isCoCartesianEdge_piecesPart fun a b h ha => ha.of_iso h) b hb x₀
      hsec).of_areNaturallyEquivalentOver hbase hbF
  have hslim := (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone _ F hFq
    x₀).1 hkan
  replace hslim := isColimitCylinder_congr_subcomplex
    (fullSlice_subcomplex (underlying (defectProj d n)) P x₀).symm hslim
  have : IsIso (defectUnderlying d n) :=
    isIso_toUnderlying (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
  let P₁ : (unionsNerve d n) _⦋0⦌ → Prop := fun a => P ((defectUnderlying d n).app _ a).1
  let P₀ : (underlying (defectProj d n) : SSet.{1}) _⦋0⦌ → Prop := fun a => P a.1
  have : IsIso (partSliceMap (defectUnderlying d n) (P := P₁) (Q := P₀) (fun _ h => h) v) :=
    isIso_partSliceMap _ P₀ v
  replace hslim := (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff
    (partSliceMap (defectUnderlying d n) (P := P₁) (Q := P₀) (fun _ h => h) v)).2 hslim
  rw [partSliceMap_slimCocone] at hslim
  refine isColimitCylinder_congr_subcomplex (congrArg (fullSlice v) ?_) hslim
  exact funext fun _ => propext ⟨fun hv => hv (0 : Fin 1), fun hv _ => hv⟩

/-- A plain split disk is a plain split cube. -/
theorem nonempty_iso_cube_of_isDisk {a : DefectPiece d n} (ha : DefectPiece.IsDisk a)
    (hp : DefectPiece.IsPlainSplit a) : Nonempty (a ≅ DefectPiece.cube d n false true) := by
  obtain ⟨m, s, ⟨φ⟩⟩ := ha
  obtain ⟨-, hm, hs⟩ := hp.of_hom φ.inv
  obtain rfl : m = false := hm
  obtain rfl : s = true := hs
  exact ⟨φ⟩

/-- **Over one piece the disks are plain split cubes.** -/
theorem fullSlice_isDisk_eq (P : Piece n) :
    fullSlice (unionVertex (pieceUnion d P)) (HasAtoms DefectPiece.IsDisk) =
    fullSlice (unionVertex (pieceUnion d P))
      (HasAtoms fun a => Nonempty (a ≅ DefectPiece.cube d n false true)) := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ?_)
  refine forall_congr' fun i => ⟨fun h t => ?_, fun h t => ⟨false, true, h t⟩⟩
  refine nonempty_iso_cube_of_isDisk (h t) ?_
  let w := (SSet.overVertex _).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ
  obtain ⟨f⟩ := nonempty_hom_of_overVertex w
  exact DefectPiece.IsPlainSplit.of_hom (f.1 t).2 (DefectPiece.isPlainSplit_plainSplit P _)

end FieldTheoryResults.DefectTriple

end
