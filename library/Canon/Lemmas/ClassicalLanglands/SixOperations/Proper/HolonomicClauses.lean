import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations

/-!
# Adjunctions and proper maps for schemes over a field

The formal consequences for smooth varieties, in the form for smooth separated schemes of finite
type over a field: duality is an involution of holonomic complexes, `f_! ⊣ f^!` and `f^* ⊣ f_*`
there, and `f_! ≅ f_*` for proper `f`.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_duality_iso`
* `ClassicalLanglands.ProperComparison.HolonomicInputs.exists_preservation_adjunctions`
* `ClassicalLanglands.ProperComparison.HolonomicInputs.nonempty_exceptional_iso_of_isProper`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

/-- An isomorphism of restricted functors, for the functors themselves. -/
def ιIsoOfLiftIso {A B : Type*} [Category* A] [Category* B] {PA : ObjectProperty A}
    {PB : ObjectProperty B} {F G : A ⥤ B} {hF : ∀ M : PA.FullSubcategory, PB (F.obj M.obj)}
    {hG : ∀ M : PA.FullSubcategory, PB (G.obj M.obj)}
    (e : PB.lift (PA.ι ⋙ F) hF ≅ PB.lift (PA.ι ⋙ G) hG) : PA.ι ⋙ F ≅ PA.ι ⋙ G :=
  (PB.liftCompιIso _ hF).symm ≪≫ Functor.isoWhiskerRight e PB.ι ≪≫ PB.liftCompιIso _ hG

/-- A statement about maps of smooth varieties, for maps of schemes over the field. The statement
is a variable here, so that the kernel does not compare the functors inside it. -/
theorem prop_of_forall_smoothVariety {k : Type u} [Field k]
    {motive : ∀ (Y Y' : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom],
      (Y ⟶ Y') → Prop}
    (h : ∀ (X X' : SmoothVariety k) (g : X ⟶ X'),
      @motive X.obj X'.obj X.property.1 X.property.2.1 X.property.2.2 X'.property.1 X'.property.2.1
        X'.property.2.2 g.hom)
    {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom] (f : Y ⟶ Y') :
    motive Y Y' f :=
  h ⟨Y, ‹_›, ‹_›, ‹_›⟩ ⟨Y', ‹_›, ‹_›, ‹_›⟩ (ObjectProperty.homMk f)

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

namespace HolonomicPreservation

include P in
/-- Duality keeps holonomic complexes and is an involution of them. -/
theorem nonempty_duality_iso (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] :
    (∀ M, holonomicComplexes Y M → holonomicComplexes Y ((duality Y).obj (.op M))) ∧
      Nonempty ((holonomicComplexes Y).ι ⋙ (duality Y).rightOp ⋙ duality Y ≅
        (holonomicComplexes Y).ι) :=
  let V : SmoothVariety k := ⟨Y, ‹_›, ‹_›, ‹_›⟩
  ⟨P.dual V,
    ⟨(Functor.isoWhiskerRight (P.holBiduality V) (holonomicComplexes Y).ι).symm ≪≫
      Functor.leftUnitor _⟩⟩

end HolonomicPreservation

namespace HolonomicInputs

variable (I : HolonomicInputs P) {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
  [QuasiCompact Y'.hom] (f : Y ⟶ Y')

include I in
/-- **The operations keep holonomic complexes, with `f_! ⊣ f^!` and `f^* ⊣ f_*` there.** -/
theorem exists_preservation_adjunctions :
    ∃ (hpush : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
      (hpull : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((shriekPullback f).obj N))
      (hbang : ∀ M, holonomicComplexes Y M →
        holonomicComplexes Y' ((exceptionalDirectImage f).obj M))
      (hstar : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((starPullback f).obj N)),
      Nonempty ((holonomicComplexes Y').lift
            ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f)
            (fun M => hbang M.obj M.property) ⊣
          (holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ shriekPullback f)
            (fun N => hpull N.obj N.property)) ∧
      Nonempty ((holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ starPullback f)
            (fun N => hstar N.obj N.property) ⊣
          (holonomicComplexes Y').lift ((holonomicComplexes Y).ι ⋙ directImage f)
            (fun M => hpush M.obj M.property)) := by
  refine prop_of_forall_smoothVariety (motive := fun Y Y' _ _ _ _ _ _ f =>
        ∃ (hpush : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
          (hpull : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((shriekPullback f).obj N))
          (hbang : ∀ M, holonomicComplexes Y M →
            holonomicComplexes Y' ((exceptionalDirectImage f).obj M))
          (hstar : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((starPullback f).obj N)),
          Nonempty ((holonomicComplexes Y').lift
                ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f)
                (fun M => hbang M.obj M.property) ⊣
              (holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ shriekPullback f)
                (fun N => hpull N.obj N.property)) ∧
          Nonempty ((holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ starPullback f)
                (fun N => hstar N.obj N.property) ⊣
              (holonomicComplexes Y').lift ((holonomicComplexes Y).ι ⋙ directImage f)
                (fun M => hpush M.obj M.property))) (fun X X' g => ?_) f
  exact ⟨P.push g, P.pull g, P.bang g, P.star g, I.nonempty_adjunctions g⟩

include I in
/-- **Proper maps: `f_! ≅ f_*` on holonomic complexes.** -/
theorem nonempty_exceptional_iso_of_isProper [IsAlgClosed k]
    (hline : ∀ V : SmoothVariety k, Nonempty
      (I.operations.bang (pullbackSnd (toPoint lineVariety) (toPoint V)) ≅
        I.operations.push (pullbackSnd (toPoint lineVariety) (toPoint V))))
    [IsProper f.left] :
    Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
      (holonomicComplexes Y).ι ⋙ directImage f) := by
  refine prop_of_forall_smoothVariety (motive := fun Y Y' _ _ _ _ _ _ f => IsProper f.left →
    Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
      (holonomicComplexes Y).ι ⋙ directImage f)) (fun X X' g _ => ?_) f ‹_›
  have : IsProper (toSchemeHom g) := ‹IsProper g.hom.left›
  obtain ⟨e⟩ : Nonempty (P.holBang g ≅ P.holPush g) :=
    I.operations.nonempty_bangIsoPush_of_isProper hline g
  exact ⟨ιIsoOfLiftIso e⟩

end HolonomicInputs

end ClassicalLanglands.ProperComparison
