import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.Connection.OneForms
import Canon.Lemmas.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.InfinityCat.LocalizationQuasiIso

/-!
# The transform of D-modules on an abelian variety exists and is unique

Let `A` be an abelian variety and `P` a line bundle on `A × T` with a connection along `A`. There is
a transform `M ↦ R q_* DR(p^* M ⊗ P)` between the derived infinity-categories of `D_A`-modules and
of modules on `T`, and the maps naturally equivalent to it are all transforms with kernel `P`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat

namespace ClassicalLanglands.ConnectionAlong

/-- The maps of complexes of left `D_X`-modules that are quasi-isomorphisms. -/
private abbrev quasiIsos {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) :
    MorphismProperty (CochainComplex (DModule X) ℤ) := fun _ _ f =>
  QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f)

section Transform

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S}
  {P : Z.left.Modules} {C : ConnectionAlong p q P} {n : ℕ} {D D' : SSet.{u + 1}}
  {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
  {L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D'}

/-- A functorial resolution takes quasi-isomorphisms to quasi-isomorphisms. -/
private theorem quasiIso_resolution {B : Type*} [Category* B] [Abelian B]
    {R : CochainComplex B ℤ ⥤ CochainComplex B ℤ} (ρ : 𝟭 _ ⟶ R) (hρ : ∀ K, QuasiIso (ρ.app K))
    {K N : CochainComplex B ℤ} (f : K ⟶ N) (hf : QuasiIso f) : QuasiIso (R.map f) := by
  have := hρ K
  have := hρ N
  have : QuasiIso (ρ.app K ≫ R.map f) := by
    rw [← ρ.naturality]
    exact quasiIso_comp f _
  exact quasiIso_of_comp_left (ρ.app K) _

/-- The direct image takes quasi-isomorphisms of K-injective complexes to quasi-isomorphisms. -/
private theorem quasiIso_push {K N : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ}
    (hK : K.IsKInjective) (hN : N.IsKInjective) (f : K ⟶ N) (hf : QuasiIso f) :
    QuasiIso (((relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 hf
  exact ((relativePushforward q.left).mapHomotopyEquiv e).quasiIso_hom

/-- Two resolutions give naturally equivalent maps to the derived category. -/
private theorem areNaturallyEquivalent_transform (hL' : IsDerivedCategoryOfModules S.left L')
    (I J : C.DeRhamResolution n) :
    AreNaturallyEquivalent (nerveMap (C.deRhamTransform n I) ≫ L')
      (nerveMap (C.deRhamTransform n J) ≫ L') := by
  have := hL'.1
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  obtain ⟨R, ρ, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (pulledBackSheaf q.left))
  let F := (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)
  have key (I : C.DeRhamResolution n) : AreNaturallyEquivalent
      (nerveMap (C.deRhamTransform n I) ≫ L') (nerveMap (C.totalDeRham n ⋙ R ⋙ F) ≫ L') := by
    obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
    exact (areNaturallyEquivalent_of_app (W := fun _ _ f => QuasiIso f) hL'
      (Functor.whiskerRight (Functor.whiskerLeft I ρ) F) fun M => quasiIso_push (hη M).2
        (hR (I.obj M)).2.2.1 _ (hR (I.obj M)).2.1).trans
      (areNaturallyEquivalent_of_app (W := fun _ _ f => QuasiIso f) hL'
        (Functor.whiskerRight (Functor.whiskerRight η R) F) fun M => quasiIso_push
          (hR ((C.totalDeRham n).obj M)).2.2.1 (hR (I.obj M)).2.2.1 _
            (quasiIso_resolution ρ (fun N => (hR N).2.1) _ (hη M).1)).symm
  exact (key I).trans (key J).symm

/-- **The transform is unique**: the maps naturally equivalent to one transform are all transforms
with the same kernel. -/
theorem IsDerivedTransform.iff_areNaturallyEquivalent {G : D ⟶ D'}
    (hG : C.IsDerivedTransform n L L' G) (G' : D ⟶ D') :
    C.IsDerivedTransform n L L' G' ↔ AreNaturallyEquivalent G' G := by
  obtain ⟨hX, hp, hP, hL, hL', I, e⟩ := hG
  have := hL'.1
  refine ⟨fun ⟨_, _, _, _, _, J, e'⟩ => ?_, fun h =>
    ⟨hX, hp, hP, hL, hL', I, (AreNaturallyEquivalent.comp_left h L).trans e⟩⟩
  exact areNaturallyEquivalent_of_isLocalization (W := quasiIsos X) hL
    ((e'.trans (areNaturallyEquivalent_transform hL' J I)).trans e.symm)

end Transform

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A]
  [IsAbelianVariety A] {g : ℕ} {T : Over (Spec (CommRingCat.of K))} {P : (A ⊗ T).left.Modules}
  {D D' : SSet.{u + 1}} {L : nerve (CochainComplex (DModule A) ℤ) ⟶ D}
  {L' : nerve (CochainComplex T.left.Modules ℤ) ⟶ D'}

/-- **The transform of an abelian variety exists and is unique** for every line bundle `P` on
`A × T` with a connection along `A`: a map between the derived infinity-categories is a transform
with kernel `P` if and only if it is naturally equivalent to a given one. -/
theorem exists_isDerivedTransform_iff (C : ConnectionAlong (fst A T) (snd A T) P)
    (hg : topologicalKrullDim A.left = g) (hP : P.IsInvertible)
    (hL : IsDerivedCategoryOfDModules A L) (hL' : IsDerivedCategoryOfModules T.left L') :
    ∃ G : D ⟶ D', ∀ G' : D ⟶ D',
      C.IsDerivedTransform g L L' G' ↔ AreNaturallyEquivalent G' G := by
  have := IsAbelianVariety.smooth A
  have hfst : Flat (fst A T).left := inferInstanceAs (Flat (Limits.pullback.fst A.hom T.hom))
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain rfl : F.rank = g := F.rank_eq hg
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf (snd A T).left)
  obtain ⟨R, ρ, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (pulledBackSheaf (snd A T).left))
  have hI (M N : CochainComplex (DModule A) ℤ) (f : M ⟶ N) (hf : quasiIsos A f) :
      QuasiIso ((C.totalDeRham F.rank ⋙ R).map f) :=
    quasiIso_resolution ρ (fun N => (hR N).2.1) _
      (C.quasiIso_totalDeRham_map F.field F.bijective hfst hP f hf)
  let I : C.DeRhamResolution F.rank := ⟨C.totalDeRham F.rank ⋙ R,
    ⟨Functor.whiskerLeft (C.totalDeRham F.rank) ρ, fun M => ⟨(hR _).2.1, (hR _).2.2.1⟩⟩, hI⟩
  obtain ⟨G, hG⟩ := exists_functor_of_isLocalization (W := quasiIsos A)
    (V := fun _ _ f => QuasiIso f) hL hL' (C.deRhamTransform F.rank I) fun {M N} f hf =>
      quasiIso_push (hR _).2.2.1 (hR _).2.2.1 _ (hI M N f hf)
  exact ⟨G, IsDerivedTransform.iff_areNaturallyEquivalent
    ⟨F.smoothOfRelativeDimension, hfst, hP, hL, hL', I, hG⟩⟩

end ClassicalLanglands.ConnectionAlong
