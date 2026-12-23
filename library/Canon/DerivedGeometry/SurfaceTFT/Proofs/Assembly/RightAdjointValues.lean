import Canon.InfinityCat.PrLModules
import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Right adjoint values at images

An object `w` is a value of a right adjoint of `f` at the image of `v` when it represents the
arrows from images to that of `v`.  Such pairs move both ways across squares with equivalences as
sides.

## Main results

* `FieldTheoryResults.SurfaceTFT.RepresentsImage`, with `representsImage_of_square` and
  `representsImage_of_square'`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {A B A' B' : SSet.{u}}

/-- The object `w` is a value of a right adjoint of `f` at the image of `v`. -/
abbrev RepresentsImage (f : A ⟶ B) (v w : A _⦋0⦌) : Prop :=
  Nonempty (((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj (f.app _ v))).RepresentableBy
    (hoObj w))

/-- Such pairs only depend on the objects up to equivalence. -/
theorem representsImage_congr {f : A ⟶ B} {v v' w w' : A _⦋0⦌} (hv : A.VertexIso v v')
    (hw : A.VertexIso w w') (h : RepresentsImage f v w) : RepresentsImage f v' w' := by
  obtain ⟨i⟩ := hv
  obtain ⟨j⟩ := hw
  obtain ⟨e⟩ := h
  exact ⟨(e.ofIsoObj j.symm).ofIso (Functor.isoWhiskerLeft _
    (yoneda.mapIso ((hoFunctor.map f).toFunctor.mapIso i)))⟩

variable {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} {v w : A _⦋0⦌}
  [Quasicategory A] [Quasicategory B']

/-- A square of functors gives one of homotopy categories. -/
theorem exists_iso_of_square (h : AreNaturallyEquivalent (f ≫ b) (a ≫ f')) :
    Nonempty ((hoFunctor.map a).toFunctor ⋙ (hoFunctor.map f').toFunctor ≅
      (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map b).toFunctor) := by
  obtain ⟨τ⟩ := h.symm.nonempty_iso_hoFunctor
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a f')).symm ≪≫ τ ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f b))⟩

/-- Values at images are carried along squares of equivalences. -/
theorem representsImage_of_square (ha : InfinityCat.IsEquivalence a)
    (hb : InfinityCat.IsEquivalence b) (h : AreNaturallyEquivalent (f ≫ b) (a ≫ f'))
    (hw : RepresentsImage f v w) : RepresentsImage f' (a.app _ v) (a.app _ w) := by
  obtain ⟨e⟩ := hw
  obtain ⟨τ⟩ := exists_iso_of_square h
  have := isEquivalence_hoFunctor_map ha
  have := isEquivalence_hoFunctor_map hb
  obtain ⟨e'⟩ := Functor.RepresentableBy.nonempty_of_square τ e
  exact ⟨e'.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso (τ.app (hoObj v)).symm))⟩

/-- Values at images are reflected by squares of equivalences. -/
theorem representsImage_of_square' (ha : InfinityCat.IsEquivalence a)
    (hb : InfinityCat.IsEquivalence b) (h : AreNaturallyEquivalent (f ≫ b) (a ≫ f'))
    (hw : RepresentsImage f' (a.app _ v) (a.app _ w)) : RepresentsImage f v w := by
  obtain ⟨e⟩ := hw
  obtain ⟨τ⟩ := exists_iso_of_square h
  have := isEquivalence_hoFunctor_map ha
  have := isEquivalence_hoFunctor_map hb
  exact Functor.RepresentableBy.nonempty_of_square' τ
    (e.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso (τ.app (hoObj v)))))

omit [Quasicategory A] [Quasicategory B'] in
/-- An equivalence reaches every object, up to equivalence. -/
theorem exists_vertexIso_app (ha : InfinityCat.IsEquivalence a) (v : A' _⦋0⦌) :
    ∃ x : A _⦋0⦌, A'.VertexIso (a.app _ x) v := by
  obtain ⟨-, -, g, -, hg⟩ := id ha
  have := ha.1
  have := ha.2.1
  exact ⟨g.app _ v, vertexIso_app_of_areNaturallyEquivalent hg v⟩

end FieldTheoryResults.SurfaceTFT
