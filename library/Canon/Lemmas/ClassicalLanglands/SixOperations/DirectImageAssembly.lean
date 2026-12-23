import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Canon.ClassicalLanglands.DModule.HolonomicComplexes

/-!
# Direct images of holonomic complexes are reduced to charts

Let `f : X ⟶ Y` be a map of smooth schemes with `X` quasi-compact. By dévissage it is enough to
treat the direct image of one holonomic module `M`, computed by a K-injective complex `I` of
injective, so flasque, modules isomorphic to `D_{Y←X} ⊗^L M`. By Mayer–Vietoris it is then enough
to treat the extensions of `I` from the charts of `X` that map into charts of `Y`.

## Main results

* `ClassicalLanglands.holonomicComplexes_directImage_of_chart`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

/-- A compact open of an affine open is a finite union of its basic opens. -/
theorem exists_finset_sup_basicOpen_eq {X : Scheme.{u}} {U W : X.Opens} (hU : IsAffineOpen U)
    (hWU : W ≤ U) (hW : IsCompact (W : Set X)) :
    ∃ s : Finset X.Opens, (∀ D ∈ s, ∃ g : Γ(X, U), D = X.basicOpen g) ∧ s.sup id = W := by
  classical
  choose g hgW hxg using fun x : W => hU.exists_basicOpen_le x (hWU x.2)
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun x : W => (X.basicOpen (g x) : Set X))
    (fun x => (X.basicOpen (g x)).2) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
  refine ⟨t.image fun x => X.basicOpen (g x), fun D hD => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hD
    exact ⟨g x, rfl⟩
  · exact Finset.sup_le fun D hD => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hD
      exact hgW x
  · intro y hy
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun x => X.basicOpen (g x)) hxt) hxy

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [CharZero k]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- The source is covered by finitely many affine charts, each inside the preimage of a chart of
the target. -/
theorem exists_finset_charts_over_charts :
    ∃ s : Finset X.left.Opens, s.sup id = ⊤ ∧ ∀ U ∈ s, IsAffineOpen U ∧
      (∃ d : ℕ, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin d))) ∧
      ∃ V : Y.left.Opens, IsAffineOpen V ∧ U ≤ f.left ⁻¹ᵁ V ∧
        ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(Y.left, V) (Fin n)) := by
  classical
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose V hxV hV n hc using fun x : X.left => exists_isAffineOpen_coordinateSystem Y (f.left x)
  choose U hxU hUV hU d he using fun x : X.left =>
    exists_coordinateSystem_le (V := f.left ⁻¹ᵁ V x) (y := x) (hxV x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨t.image U, eq_top_iff.2 fun y _ => ?_, fun W hW => ?_⟩
  · obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem U hxt) hxy
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨hU x, ⟨d x, he x⟩, V x, hV x, hUV x, n x, hc x⟩

/-- **The direct image preserves bounded complexes with holonomic cohomology as soon as it does
so on charts lying over charts.** -/
theorem holonomicComplexes_directImage_of_chart
    (hchart :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsHolonomicDModule M →
      ∀ (I : CochainComplex (SheafOfModules.{u}
          (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ℤ)
        [I.IsKInjective],
      (DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex (constantsHom X)
          (transferBimoduleLeft f)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅ DerivedCategory.Q.obj I) →
      ∀ {V : Y.left.Opens} (_ : IsAffineOpen V) {n : ℕ}
        (_ : CoordinateSystem k Γ(Y.left, V) (Fin n)) (_ : V ≤ dimensionLocus Y n)
        {A : X.left.Opens} (_ : IsAffineOpen A) {d : ℕ}
        (_ : CoordinateSystem k Γ(X.left, A) (Fin d)) (_ : A ≤ dimensionLocus X d)
        (_ : A ≤ f.left ⁻¹ᵁ V),
      DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
        ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj (extendComplex A I))))
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : holonomicComplexes Y ((directImage f).obj M) := by
  classical
  let R' := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj
  let := HasDerivedCategory.standard (SheafOfModules.{u} R')
  let PY := DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
  refine DerivedCategory.boundedHomologyIn_obj_of_single _ (directImage f) _ (fun m N hN => ?_) hM
  suffices PY ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj N)) by
    refine PY.prop_of_iso ((directImage f).mapIso
      (((DerivedCategory.singleFunctors _).shiftIso (-m) m 0 (by omega)).app N)) ?_
    exact PY.prop_of_iso (((directImage f).commShiftIso (-m)).app _).symm
      (PY.le_shift (-m) _ this)
  have := SheafOfModules.isGrothendieckAbelian R'
  obtain ⟨Res, η, hRes⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R')
  let K : CochainComplex (SheafOfModules.{u} R') ℤ :=
    (RelativeBimodule.tensorComplex (constantsHom X) (transferBimoduleLeft f)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)
  let I := Res.obj K
  obtain ⟨-, hη, hI, hinj⟩ := hRes K
  have : IsIso (DerivedCategory.Q.map (η.app K)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) (η.app K) hη
  let e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I :=
    @asIso _ _ _ _ (DerivedCategory.Q.map (η.app K)) this
  have hflasque : ∀ i, IsFlasqueModule (I.X i) := fun i U V h =>
    have := hinj i
    Scheme.Modules.surjective_map_of_injective (I.X i) (homOfLE h)
  suffices h : PY ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj I)) by
    refine PY.prop_of_iso ?_ h
    exact ((derivedPushforwardModules f).mapIso
      ((RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N) ≪≫
        (RelativeBimodule.derivedTensorFactors (constantsHom X) (transferBimoduleLeft f)).app _ ≪≫
          e)).symm
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R')) :=
    PY.inverseImage (derivedPushforwardModules f)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hbasic : ∀ {U : X.left.Opens} {d : ℕ}, IsAffineOpen U →
      CoordinateSystem k Γ(X.left, U) (Fin d) → ∀ {V : Y.left.Opens} {n : ℕ}, IsAffineOpen V →
      CoordinateSystem k Γ(Y.left, V) (Fin n) → U ≤ f.left ⁻¹ᵁ V → ∀ g : Γ(X.left, U),
        P (DerivedCategory.Q.obj (extendComplex (X.left.basicOpen g) I)) := by
    intro U d hU cU V n hV c hUV g
    have : Algebra.Smooth k Γ(Y.left, V) := smooth_sections hV
    have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (hU.basicOpen g)
    exact hchart N hN I e hV c (le_dimensionLocus_of_coordinateSystem hV c) (hU.basicOpen g)
      (basicOpenCoordinates X hU g cU)
      (le_dimensionLocus_of_coordinateSystem (hU.basicOpen g) (basicOpenCoordinates X hU g cU))
      ((X.left.basicOpen_le g).trans hUV)
  obtain ⟨s, hsup, hs⟩ := exists_finset_charts_over_charts f
  let S : Set (Opens X.left) := {W | IsCompact (W : Set X.left) ∧ ∃ U ∈ s, W ≤ U}
  have hinf : ∀ W ∈ S, ∀ W' ∈ S, W ⊓ W' ∈ S := by
    rintro W ⟨-, U, hU, hWU⟩ W' -
    refine ⟨?_, U, hU, inf_le_left.trans hWU⟩
    have h := isCompact_inf_of_smooth (hs U hU).1 (W ⊓ W')
    rwa [inf_eq_right.2 (inf_le_left.trans hWU)] at h
  have hPS : ∀ W ∈ S, P (DerivedCategory.Q.obj (extendComplex W I)) := by
    rintro W ⟨hW, U, hU, hWU⟩
    obtain ⟨hUaff, ⟨d, ⟨cU⟩⟩, V, hV, hUV, n, ⟨c⟩⟩ := hs U hU
    obtain ⟨t, ht, htsup⟩ := exists_finset_sup_basicOpen_eq hUaff hWU hW
    rw [← htsup]
    refine prop_extendFromOpen_finset_sup (K := I) P hflasque
      {D | ∃ g : Γ(X.left, U), D = X.left.basicOpen g} ?_ ?_ t ht
    · rintro D ⟨a, rfl⟩ D' ⟨b, rfl⟩
      exact ⟨a * b, (X.left.basicOpen_mul a b).symm⟩
    · rintro D ⟨g, rfl⟩
      exact hbasic hUaff cU hV c hUV g
  have htop : P (DerivedCategory.Q.obj (extendComplex ⊤ I)) := by
    rw [← hsup]
    exact prop_extendFromOpen_finset_sup (K := I) P hflasque S hinf hPS s
      fun U hU => ⟨(hs U hU).1.isCompact, U, hU, le_rfl⟩
  exact P.prop_of_iso (DerivedCategory.Q.mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun i => ((extendFromTopIso (R := R')).app (I.X i)).symm)
      fun i j _ => ((extendFromTopIso (R := R')).inv.naturality (I.d i j)).symm)) htop

end ClassicalLanglands
