/-
Tuples of complexes on one scheme as powers of the category of complexes.
-/
import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TuplePowers
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.FurtherNotions.KFlatTuples.Fibres
import Canon.Lemmas.FurtherNotions.KFlatTuples.PowerFibres
import Canon.Lemmas.FurtherNotions.NerveFibre

/-!
# Tuples of complexes on one scheme

The simplices over a scheme `X` of the tuples of complexes, of quasi-coherent sheaves or of
D-modules, lie over pointed finite sets.  The part over `{*, 1, …, n}` is the `n`-th power of the
category of complexes on `X`.

## Main results

* `DerivedGeometry.exists_iso_operatorFibre`: the part over one pointed finite set is the nerve of a
  category.
* `DerivedGeometry.exists_isEquivalence_kFlatFibre`: it is a power for quasi-coherent sheaves.
* `DerivedGeometry.exists_isEquivalence_dModuleFibre`: it is a power for D-modules.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

section Operators

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) (n : ℕ)

/-- The simplices over `c` and over `{*, 1, …, n}` form the nerve of the fibre category. -/
theorem exists_iso_operatorFibre :
    ∃ e : nerve (Functor.Fiber pr ((op c, FinPtd.of n) : _ × FinPtd.{u + 1})) ≅
        (fibre ((operatorFibre pr c).ι ≫ operatorToNFin pr) (NFin.pt n) : SSet.{u + 1}),
      e.hom ≫ Subcomplex.ι _ ≫ (operatorFibre pr c).ι = nerveMap Functor.Fiber.fiberInclusion := by
  obtain ⟨e, he⟩ := FurtherNotions.NerveFibre.exists_iso_fibre pr
    ((op c, FinPtd.of n) : _ × FinPtd.{u + 1})
  let A := fibre (nerveMap pr) (nerveEquiv.symm ((op c, FinPtd.of n) : _ × FinPtd.{u + 1}))
  let B := fibre ((operatorFibre pr c).ι ≫ operatorToNFin pr) (NFin.pt n)
  have hA {m : ℕ} (x : ComposableArrows T m) : x ∈ A.obj (op ⦋m⦌) ↔
      x ⋙ pr = (Functor.const _).obj ((op c, FinPtd.of n) : _ × FinPtd.{u + 1}) :=
    FurtherNotions.NerveFibre.mem_fibre_iff pr _ x
  have hc {m : ℕ} (x : ComposableArrows T m) : x ∈ (operatorFibre pr c).obj (op ⦋m⦌) ↔
      x ⋙ pr ⋙ CategoryTheory.Prod.fst _ _ = (Functor.const _).obj (op c) :=
    FurtherNotions.NerveFibre.mem_fibre_iff _ _ x
  have hB {m : ℕ} (x : (operatorFibre pr c : SSet.{u + 1}) _⦋m⦌) : x ∈ B.obj (op ⦋m⦌) ↔
      (show ComposableArrows T m from x.1) ⋙ pr ⋙ CategoryTheory.Prod.snd _ _ =
        (Functor.const _).obj (FinPtd.of n) :=
    FurtherNotions.KFlatTuples.mem_fibre_nerve_iff (C := FinPtd.{u + 1}) _ _ x
  let f : (A : SSet.{u + 1}) ⟶ (operatorFibre pr c : SSet.{u + 1}) := Subcomplex.lift A.ι (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    exact (hc (m := d.len) x.1).2
      (congrArg (· ⋙ CategoryTheory.Prod.fst _ _) ((hA (m := d.len) x.1).1 x.2)))
  let g : (A : SSet.{u + 1}) ⟶ (B : SSet.{u + 1}) := Subcomplex.lift f (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    exact (hB (m := d.len) _).2
      (congrArg (· ⋙ CategoryTheory.Prod.snd _ _) ((hA (m := d.len) x.1).1 x.2)))
  let h : (B : SSet.{u + 1}) ⟶ (A : SSet.{u + 1}) :=
    Subcomplex.lift (B.ι ≫ (operatorFibre pr c).ι) (by
      rintro ⟨d⟩ _ ⟨x, rfl⟩
      exact (hA (m := d.len) x.1.1).2 (congrArg₂ Functor.prod' ((hc (m := d.len) x.1.1).1 x.1.2)
        ((hB (m := d.len) x.1).1 x.2)))
  exact ⟨e ≪≫ ⟨g, h, rfl, rfl⟩, he⟩

end Operators

/-- **Tuples of quasi-coherent complexes on one scheme.**  In the simplices over the scheme `X`
those over `{*, 1, …, n}` are the `n`-th power of the category of K-flat complexes on `X`. -/
theorem exists_isEquivalence_kFlatFibre {k : Type u} [CommRing k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (X : P.FullSubcategory) (n : ℕ) :
    ∃ e : nerve (Fin n → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) ⟶
        (fibre (X := kFlatFibre X) ((kFlatOver X).ι ≫ operatorToNFin (kFlatTuples P))
          (NFin.pt n) : SSet.{u + 1}),
      IsEquivalence e ∧ e ≫ Subcomplex.ι _ ≫ (kFlatOver X).ι =
        nerveMap (FurtherNotions.KFlatTuples.powerFibre X n ⋙ Functor.Fiber.fiberInclusion) := by
  obtain ⟨e, he⟩ := exists_iso_operatorFibre (kFlatTuples P) X n
  have h := isEquivalence_nerveMap_of_isEquivalence (FurtherNotions.KFlatTuples.powerFibre X n)
  obtain ⟨-, _, -⟩ := id h
  exact ⟨nerveMap (FurtherNotions.KFlatTuples.powerFibre X n) ≫ e.hom,
    h.comp (isEquivalence_of_isIso e.hom), congrArg (nerveMap _ ≫ ·) he⟩

/-- **Tuples of complexes of D-modules on one smooth scheme.**  In the simplices over the scheme `X`
those over `{*, 1, …, n}` are the `n`-th power of the category of the complexes of left D-modules on
`X` that are K-flat over `O`. -/
theorem exists_isEquivalence_dModuleFibre {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : ∀ X, P X → Smooth X.hom)
    (X : P.FullSubcategory) [Smooth X.obj.hom] (n : ℕ) :
    ∃ e : nerve (Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) ⟶
        (fibre (X := dModuleFibre X) ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P))
          (NFin.pt n) : SSet.{u + 1}),
      IsEquivalence e ∧ e ≫ Subcomplex.ι _ ≫ (dModuleOver X).ι =
        nerveMap (DModuleTuple.powers X n) := by
  obtain ⟨e, he⟩ := exists_iso_operatorFibre (dModuleTuples P) X n
  have := DModuleTuple.isEquivalence_tupleFunctor (X := X) (n := n) hP
  have h := isEquivalence_nerveMap_of_isEquivalence (DModuleTuple.tupleFunctor X n)
  obtain ⟨-, _, -⟩ := id h
  have hn {A A' B : Type (u + 1)} [Category.{u} A] [Category.{u} A'] [Category.{u} B]
      (F : A ⥤ A') (G : A' ⥤ B) : nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := rfl
  have hF : DModuleTuple.tupleFunctor X n ⋙ Functor.Fiber.fiberInclusion =
      DModuleTuple.powers X n :=
    Functor.Fiber.inducedFunctor_comp (DModuleTuple.powers_comp_proj (X := X) (n := n))
  exact ⟨nerveMap (DModuleTuple.tupleFunctor X n) ≫ e.hom, h.comp (isEquivalence_of_isIso e.hom),
    (congrArg (nerveMap _ ≫ ·) he).trans ((hn _ _).trans (congrArg nerveMap hF))⟩

end DerivedGeometry
