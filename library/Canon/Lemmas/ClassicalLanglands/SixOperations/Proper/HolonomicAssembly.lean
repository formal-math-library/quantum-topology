import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionAdjunctionPieces
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicLine

/-!
# Assembly of the six operations on holonomic complexes

Duality keeps holonomic complexes, so direct and extraordinary inverse images doing so give all
preservation statements. Kashiwara's adjunction and duality along closed immersions, composition
of direct images along graphs, and duality commuting with `Lf^*` along smooth maps of pure
relative dimension then give the adjunctions, base change and the comparison for proper maps.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.of_push_pull`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.six_operations_clauses`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry Opposite

noncomputable section

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Preservation by direct and extraordinary inverse images is all there is to prove: duality
keeps holonomic complexes. -/
theorem of_push_pull
    (push : ∀ {X Y : SmoothVariety k} (f : X ⟶ Y), ∀ M, holonomicComplexes X.obj M →
      holonomicComplexes Y.obj ((directImage f.hom).obj M))
    (pull : ∀ {X Y : SmoothVariety k} (f : X ⟶ Y), ∀ N, holonomicComplexes Y.obj N →
      holonomicComplexes X.obj ((shriekPullback f.hom).obj N)) :
    HolonomicPreservation.{w} k :=
  ⟨fun X => holonomicComplexes_duality X.obj, push, pull⟩

/-- **The six operations on holonomic complexes**, apart from the tensor product: from
preservation, the adjunction and duality along closed immersions, composition along graphs, and
duality along smooth maps of pure relative dimension. -/
theorem six_operations_clauses [IsAlgClosed k] (P : HolonomicPreservation.{w} k)
    (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit)
    (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))
    (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
      IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
        P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
    (smoothDual : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
      SmoothOfRelativeDimension d (toSchemeHom f) →
      Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
        (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj)) :
    (∀ (Y Y' : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      (f : Y ⟶ Y'),
        (∃ (hpush : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
          (hpull : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((shriekPullback f).obj N))
          (hbang : ∀ M, holonomicComplexes Y M →
            holonomicComplexes Y' ((exceptionalDirectImage f).obj M))
          (hstar : ∀ N, holonomicComplexes Y' N →
            holonomicComplexes Y ((starPullback f).obj N)),
          Nonempty ((holonomicComplexes Y').lift
                ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f)
                (fun M => hbang M.obj M.property) ⊣
              (holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ shriekPullback f)
                (fun N => hpull N.obj N.property)) ∧
          Nonempty ((holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ starPullback f)
                (fun N => hstar N.obj N.property) ⊣
              (holonomicComplexes Y').lift ((holonomicComplexes Y).ι ⋙ directImage f)
                (fun M => hpush M.obj M.property))) ∧
        (IsProper f.left → Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
          (holonomicComplexes Y).ι ⋙ directImage f))) ∧
    ∀ (Y Y' Y'' Z : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
      [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
      (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y'),
        IsPullback g'.left f'.left f.left g.left →
          ∃ e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
            (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f',
            IsBaseChangeMap g' f' f g e ∧ IsIso e := by
  have hcomm : ∀ X Y : SmoothVariety k, Nonempty (ProjectionDual.{w} X Y) := fun X Y =>
    P.nonempty_projectionDual X Y smoothDual
  have starAdj := P.nonempty_starAdjunction smoothDual closedDual graphComp
  obtain ⟨I⟩ := nonempty_holonomicInputs closedAdj closedDual starAdj graphComp hcomm
  refine ⟨fun Y Y' _ _ _ _ _ _ f => ⟨I.exists_preservation_adjunctions f, fun _ =>
    I.nonempty_exceptional_iso_of_projectionDual hcomm f⟩, ?_⟩
  intro Y Y' Y'' Z _ _ _ _ _ _ _ _ _ _ _ _ g' f' f g h
  exact I.exists_isBaseChangeMap Y Y' Y'' Z g' f' f g h

end ClassicalLanglands.ProperComparison.HolonomicPreservation
