/-
The bicategory of bimodules over von Neumann algebras.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Coherence

/-!
# The bicategory of bimodules

The objects are von Neumann algebras, the 1-morphisms from `P` to `Q` are the `P`-`Q`-bimodules and
the 2-morphisms are the homomorphisms of bimodules. Two bimodules are composed by Connes fusion over
the middle algebra, and the identity of `P` is its standard form `L²P`. The whiskerings, the unitors
and the associator are the maps with the evident values on elementary tensors, which determine them.

## Main definitions

* `VonNeumannAlgebra.Bimodule.IsWhiskerLeft`, `VonNeumannAlgebra.Bimodule.IsWhiskerRight`,
  `VonNeumannAlgebra.Bimodule.IsLeftUnitor`, `VonNeumannAlgebra.Bimodule.IsRightUnitor`,
  `VonNeumannAlgebra.Bimodule.IsAssociator`: the values of the structure maps on elementary tensors,
  for any choice of Connes fusions.
* `BimoduleBicategory`: the bicategory.
-/

universe u

open CategoryTheory

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm

variable {H K L L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra L'}
  {S : StandardForm N} {U : StandardForm P} {X X' : Bimodule M N} {Y Y' : Bimodule N P}
  {Z : Bimodule P Q}

/-- `W` is the whiskering `1_X ⊠ f`: it sends `ξ ⊠ η` to `ξ ⊠ f η`. -/
def IsWhiskerLeft (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X Y')
    (f : Y ⟶ Y') (W : F.toBimodule ⟶ F'.toBimodule) : Prop :=
  ∀ ξ η, W.toCLM (F.tmul ξ η) = F'.tmul ξ (f.toCLM η)

/-- `W` is the whiskering `f ⊠ 1_Y`: it sends `ξ ⊠ η` to `(f ∘ ξ) ⊠ η`. -/
def IsWhiskerRight (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y)
    (f : X ⟶ X') (W : F.toBimodule ⟶ F'.toBimodule) : Prop :=
  ∀ ξ η, W.toCLM (F.tmul ξ η) = F'.tmul (S.boundedVectorsComp f.toCLM f.comp_right ξ) η

/-- `i` is the left unitor `L²N ⊠_N Y ≅ Y`: it sends `n ⊠ η` to `n η`, the element `n` of `N`
being read as the bounded vector `v ↦ n v` of `L²N`. -/
def IsLeftUnitor (F : RelativeTensorProduct S S.toBimodule Y) (i : F.toBimodule ≅ Y) : Prop :=
  ∀ n η, i.hom.toCLM
    (F.tmul ⟨S.rep n, mem_boundedVectors.2 (S.toBimodule.left_right_comm n)⟩ η) = Y.left n η

/-- `i` is the right unitor `X ⊠_N L²N ≅ X`: it sends `ξ ⊠ v` to `ξ v`. -/
def IsRightUnitor (F : RelativeTensorProduct S X S.toBimodule) (i : F.toBimodule ≅ X) : Prop :=
  ∀ ξ v, i.hom.toCLM (F.tmul ξ v) = ξ.1 v

/-- `i` is the associator `(X ⊠ Y) ⊠ Z ≅ X ⊠ (Y ⊠ Z)`: it sends `(ξ ⊠ η) ⊠ ζ` to
`ξ ⊠ (η ⊠ ζ)`, the bounded vector `ξ ⊠ η` being `v ↦ ξ ⊠ η v`. -/
def IsAssociator (XY : RelativeTensorProduct S X Y) (YZ : RelativeTensorProduct U Y Z)
    (XY_Z : RelativeTensorProduct U XY.toBimodule Z)
    (X_YZ : RelativeTensorProduct S X YZ.toBimodule)
    (i : XY_Z.toBimodule ≅ X_YZ.toBimodule) : Prop :=
  ∀ ξ η ζ, i.hom.toCLM
    (XY_Z.tmul (U.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η) ζ) =
      X_YZ.tmul ξ (YZ.tmul η ζ)

end VonNeumannAlgebra.Bimodule

namespace BimoduleBicategory

open VonNeumannAlgebra Bimodule

/-- The objects of the bicategory of bimodules: the von Neumann algebras, each with a standard form,
which is its identity bimodule. -/
def Obj : Type (u + 1) :=
  (P : VonNeumannAlgCat.{u}) × StandardForm P.alg

/-- A von Neumann algebra with a standard form, as an object. -/
abbrev of {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (S : StandardForm M) : Obj.{u} :=
  Sigma.mk ⟨H, M⟩ S

/-- An object without its standard form. -/
abbrev Obj.toVonNeumannAlgCat (P : Obj.{u}) : VonNeumannAlgCat.{u} :=
  P.1

/-- The algebra of an object. -/
abbrev Obj.alg (P : Obj.{u}) : VonNeumannAlgebra P.toVonNeumannAlgCat.space :=
  P.toVonNeumannAlgCat.alg

/-- The standard form of an object. -/
abbrev Obj.std (P : Obj.{u}) : StandardForm P.alg :=
  P.2

variable {P Q R T V : Obj.{u}}

/-- The composite of two bimodules: a Connes fusion over the standard form of the middle
algebra. -/
def fusion (X : Bimodule P.alg Q.alg) (Y : Bimodule Q.alg R.alg) :
    RelativeTensorProduct Q.std X Y :=
  Classical.choice (Q.std.nonempty_relativeTensorProduct X Y)

theorem exists_isWhiskerLeft (X : Bimodule P.alg Q.alg) {Y Y' : Bimodule Q.alg R.alg}
    (f : Y ⟶ Y') : ∃ W, IsWhiskerLeft (fusion X Y) (fusion X Y') f W :=
  ((fusion X Y).exists_whiskerLeft (fusion X Y') f).exists

theorem exists_isWhiskerRight {X X' : Bimodule P.alg Q.alg} (f : X ⟶ X')
    (Y : Bimodule Q.alg R.alg) : ∃ W, IsWhiskerRight (fusion X Y) (fusion X' Y) f W :=
  ((fusion X Y).exists_whiskerRight (fusion X' Y) f).exists

theorem exists_isAssociator (X : Bimodule P.alg Q.alg) (Y : Bimodule Q.alg R.alg)
    (Z : Bimodule R.alg T.alg) :
    ∃ i, IsAssociator (fusion X Y) (fusion Y Z) (fusion (fusion X Y).toBimodule Z)
      (fusion X (fusion Y Z).toBimodule) i := by
  obtain ⟨i, -, hi⟩ := (fusion X Y).exists_associator (fusion (fusion X Y).toBimodule Z)
    (fusion Y Z) (fusion X (fusion Y Z).toBimodule)
  exact ⟨i, fun ξ η ζ => hi ξ η _ ζ fun _ => rfl⟩

theorem exists_isLeftUnitor (Y : Bimodule P.alg Q.alg) :
    ∃ i, IsLeftUnitor (fusion P.std.toBimodule Y) i := by
  obtain ⟨i, -, hi⟩ := (fusion P.std.toBimodule Y).exists_leftUnitor
  exact ⟨i, fun n η => hi _ n η rfl⟩

theorem exists_isRightUnitor (X : Bimodule P.alg Q.alg) :
    ∃ i, IsRightUnitor (fusion X Q.std.toBimodule) i := by
  obtain ⟨i, -, hi⟩ := (fusion X Q.std.toBimodule).exists_rightUnitor
  exact ⟨i, hi⟩

/-- The whiskering `1_X ⊠ f`. -/
def whiskerLeft (X : Bimodule P.alg Q.alg) {Y Y' : Bimodule Q.alg R.alg} (f : Y ⟶ Y') :
    (fusion X Y).toBimodule ⟶ (fusion X Y').toBimodule :=
  Classical.choose (p := IsWhiskerLeft (fusion X Y) (fusion X Y') f) (exists_isWhiskerLeft X f)

/-- The whiskering `f ⊠ 1_Y`. -/
def whiskerRight {X X' : Bimodule P.alg Q.alg} (f : X ⟶ X') (Y : Bimodule Q.alg R.alg) :
    (fusion X Y).toBimodule ⟶ (fusion X' Y).toBimodule :=
  Classical.choose (p := IsWhiskerRight (fusion X Y) (fusion X' Y) f) (exists_isWhiskerRight f Y)

/-- The associator. -/
def associator (X : Bimodule P.alg Q.alg) (Y : Bimodule Q.alg R.alg) (Z : Bimodule R.alg T.alg) :
    (fusion (fusion X Y).toBimodule Z).toBimodule ≅ (fusion X (fusion Y Z).toBimodule).toBimodule :=
  Classical.choose (p := IsAssociator (fusion X Y) (fusion Y Z) _ _) (exists_isAssociator X Y Z)

/-- The left unitor. -/
def leftUnitor (Y : Bimodule P.alg Q.alg) : (fusion P.std.toBimodule Y).toBimodule ≅ Y :=
  Classical.choose (p := IsLeftUnitor _) (exists_isLeftUnitor Y)

/-- The right unitor. -/
def rightUnitor (X : Bimodule P.alg Q.alg) : (fusion X Q.std.toBimodule).toBimodule ≅ X :=
  Classical.choose (p := IsRightUnitor _) (exists_isRightUnitor X)

theorem whiskerLeft_tmul (X : Bimodule P.alg Q.alg) {Y Y' : Bimodule Q.alg R.alg} (f : Y ⟶ Y')
    (ξ η) : (whiskerLeft X f).toCLM ((fusion X Y).tmul ξ η) = (fusion X Y').tmul ξ (f.toCLM η) :=
  Classical.choose_spec (exists_isWhiskerLeft X f) ξ η

theorem whiskerRight_tmul {X X' : Bimodule P.alg Q.alg} (f : X ⟶ X') (Y : Bimodule Q.alg R.alg)
    (ξ η) : (whiskerRight f Y).toCLM ((fusion X Y).tmul ξ η) =
      (fusion X' Y).tmul (Q.std.boundedVectorsComp f.toCLM f.comp_right ξ) η :=
  Classical.choose_spec (exists_isWhiskerRight f Y) ξ η

theorem associator_tmul (X : Bimodule P.alg Q.alg) (Y : Bimodule Q.alg R.alg)
    (Z : Bimodule R.alg T.alg) (ξ η ζ) :
    (associator X Y Z).hom.toCLM ((fusion (fusion X Y).toBimodule Z).tmul
      (FieldTheoryResults.ConnesFusion.pairVector (fusion X Y) ξ η) ζ) =
        (fusion X (fusion Y Z).toBimodule).tmul ξ ((fusion Y Z).tmul η ζ) :=
  Classical.choose_spec (exists_isAssociator X Y Z) ξ η ζ

theorem leftUnitor_tmul (Y : Bimodule P.alg Q.alg)
    (ξ : P.std.boundedVectors P.std.toBimodule) (n : P.alg.toStarSubalgebra) (η)
    (h : P.std.rep n = ξ.1) :
    (leftUnitor Y).hom.toCLM ((fusion P.std.toBimodule Y).tmul ξ η) = Y.left n η := by
  obtain rfl : ξ = ⟨P.std.rep n, StandardForm.mem_boundedVectors.2
    (P.std.toBimodule.left_right_comm n)⟩ := Subtype.ext h.symm
  exact Classical.choose_spec (exists_isLeftUnitor Y) n η

theorem rightUnitor_tmul (X : Bimodule P.alg Q.alg) (ξ v) :
    (rightUnitor X).hom.toCLM ((fusion X Q.std.toBimodule).tmul ξ v) = ξ.1 v :=
  Classical.choose_spec (exists_isRightUnitor X) ξ v

variable {X X' : Bimodule P.alg Q.alg} {Y Y' : Bimodule Q.alg R.alg} {Z Z' : Bimodule R.alg T.alg}

/-- Maps out of a composite are determined by their values on elementary tensors. -/
theorem hom_ext {B : Bimodule P.alg R.alg} {f g : (fusion X Y).toBimodule ⟶ B}
    (h : ∀ ξ η, f.toCLM ((fusion X Y).tmul ξ η) = g.toCLM ((fusion X Y).tmul ξ η)) : f = g :=
  Bimodule.Hom.ext ((fusion X Y).ext_tmul h)

/-- Maps out of a composite of three bimodules are determined by their values on elementary
tensors. -/
theorem hom_ext_triple {B : Bimodule P.alg T.alg}
    {f g : (fusion (fusion X Y).toBimodule Z).toBimodule ⟶ B}
    (h : ∀ ξ η ζ, f.toCLM ((fusion (fusion X Y).toBimodule Z).tmul
        (FieldTheoryResults.ConnesFusion.pairVector (fusion X Y) ξ η) ζ) =
      g.toCLM ((fusion (fusion X Y).toBimodule Z).tmul
        (FieldTheoryResults.ConnesFusion.pairVector (fusion X Y) ξ η) ζ)) : f = g :=
  Bimodule.Hom.ext (FieldTheoryResults.ConnesFusion.ext_triple _ h)

theorem whiskerLeft_id : whiskerLeft X (𝟙 Y) = 𝟙 (fusion X Y).toBimodule :=
  hom_ext fun ξ η => whiskerLeft_tmul X (𝟙 Y) ξ η

theorem whiskerLeft_comp {Y'' : Bimodule Q.alg R.alg} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    whiskerLeft X (f ≫ g) = whiskerLeft X f ≫ whiskerLeft X g :=
  hom_ext fun ξ η => by
    show _ = (whiskerLeft X g).toCLM ((whiskerLeft X f).toCLM _)
    rw [whiskerLeft_tmul, whiskerLeft_tmul, whiskerLeft_tmul]
    rfl

theorem id_whiskerRight : whiskerRight (𝟙 X) Y = 𝟙 (fusion X Y).toBimodule :=
  hom_ext fun ξ η => whiskerRight_tmul (𝟙 X) Y ξ η

theorem comp_whiskerRight {X'' : Bimodule P.alg Q.alg} (f : X ⟶ X') (g : X' ⟶ X'') :
    whiskerRight (f ≫ g) Y = whiskerRight f Y ≫ whiskerRight g Y :=
  hom_ext fun ξ η => by
    show _ = (whiskerRight g Y).toCLM ((whiskerRight f Y).toCLM _)
    rw [whiskerRight_tmul, whiskerRight_tmul, whiskerRight_tmul]
    rfl

theorem whisker_exchange (f : X ⟶ X') (g : Y ⟶ Y') :
    whiskerLeft X g ≫ whiskerRight f Y' = whiskerRight f Y ≫ whiskerLeft X' g :=
  hom_ext fun ξ η => by
    show (whiskerRight f Y').toCLM ((whiskerLeft X g).toCLM _) =
      (whiskerLeft X' g).toCLM ((whiskerRight f Y).toCLM _)
    rw [whiskerLeft_tmul, whiskerRight_tmul, whiskerRight_tmul, whiskerLeft_tmul]

theorem leftUnitor_naturality (f : X ⟶ X') :
    whiskerLeft P.std.toBimodule f ≫ (leftUnitor X').hom = (leftUnitor X).hom ≫ f :=
  hom_ext fun ξ η => by
    obtain ⟨n, hn⟩ := FieldTheoryResults.ConnesFusion.exists_rep_eq ξ
    show (leftUnitor X').hom.toCLM ((whiskerLeft P.std.toBimodule f).toCLM _) =
      f.toCLM ((leftUnitor X).hom.toCLM _)
    rw [whiskerLeft_tmul, leftUnitor_tmul X' ξ n _ hn, leftUnitor_tmul X ξ n _ hn]
    exact (DFunLike.congr_fun (f.comp_left n) η).symm

theorem rightUnitor_naturality (f : X ⟶ X') :
    whiskerRight f Q.std.toBimodule ≫ (rightUnitor X').hom = (rightUnitor X).hom ≫ f :=
  hom_ext fun ξ η => by
    show (rightUnitor X').hom.toCLM ((whiskerRight f Q.std.toBimodule).toCLM _) =
      f.toCLM ((rightUnitor X).hom.toCLM _)
    rw [whiskerRight_tmul, rightUnitor_tmul, rightUnitor_tmul]
    rfl

theorem associator_naturality_first (f : X ⟶ X') :
    whiskerRight (whiskerRight f Y) Z ≫ (associator X' Y Z).hom =
      (associator X Y Z).hom ≫ whiskerRight f (fusion Y Z).toBimodule :=
  hom_ext_triple fun ξ η ζ => by
    show (associator X' Y Z).hom.toCLM ((whiskerRight (whiskerRight f Y) Z).toCLM _) =
      (whiskerRight f (fusion Y Z).toBimodule).toCLM ((associator X Y Z).hom.toCLM _)
    rw [whiskerRight_tmul, associator_tmul, whiskerRight_tmul, ← associator_tmul]
    refine congrArg (fun θ => (associator X' Y Z).hom.toCLM ((fusion _ Z).tmul θ ζ)) ?_
    exact Subtype.ext (ContinuousLinearMap.ext fun v => whiskerRight_tmul f Y ξ (η.1 v))

theorem associator_naturality_second (f : Y ⟶ Y') :
    whiskerRight (whiskerLeft X f) Z ≫ (associator X Y' Z).hom =
      (associator X Y Z).hom ≫ whiskerLeft X (whiskerRight f Z) :=
  hom_ext_triple fun ξ η ζ => by
    refine (congrArg (associator X Y' Z).hom.toCLM
      ((whiskerRight_tmul (whiskerLeft X f) Z _ ζ).trans
        (congrArg (fun θ => (fusion _ Z).tmul θ ζ) (Subtype.ext ?_)))).trans <|
      (associator_tmul X Y' Z ξ (R.std.boundedVectorsComp f.toCLM f.comp_right η) ζ).trans <|
      (congrArg ((fusion X _).tmul ξ) (whiskerRight_tmul f Z η ζ)).symm.trans <|
      (whiskerLeft_tmul X (whiskerRight f Z) ξ _).symm.trans <|
      congrArg (whiskerLeft X (whiskerRight f Z)).toCLM (associator_tmul X Y Z ξ η ζ).symm
    exact ContinuousLinearMap.ext fun v => whiskerLeft_tmul X f ξ (η.1 v)

theorem associator_naturality_third (f : Z ⟶ Z') :
    whiskerLeft (fusion X Y).toBimodule f ≫ (associator X Y Z').hom =
      (associator X Y Z).hom ≫ whiskerLeft X (whiskerLeft Y f) :=
  hom_ext_triple fun ξ η ζ => by
    show (associator X Y Z').hom.toCLM ((whiskerLeft (fusion X Y).toBimodule f).toCLM _) =
      (whiskerLeft X (whiskerLeft Y f)).toCLM ((associator X Y Z).hom.toCLM _)
    rw [whiskerLeft_tmul, associator_tmul, associator_tmul, whiskerLeft_tmul, whiskerLeft_tmul]

theorem pentagon (W : Bimodule T.alg V.alg) :
    whiskerRight (associator X Y Z).hom W ≫ (associator X (fusion Y Z).toBimodule W).hom ≫
        whiskerLeft X (associator Y Z W).hom =
      (associator (fusion X Y).toBimodule Z W).hom ≫
        (associator X Y (fusion Z W).toBimodule).hom :=
  Bimodule.Hom.ext <| FieldTheoryResults.ConnesFusion.ext_quadruple _ _ fun ξ η ζ w => by
    let ηζ := FieldTheoryResults.ConnesFusion.pairVector (fusion Y Z) η ζ
    refine (congrArg (whiskerLeft X (associator Y Z W).hom).toCLM ?_).trans <|
      (whiskerLeft_tmul X (associator Y Z W).hom ξ ((fusion _ W).tmul ηζ w)).trans <|
      (congrArg ((fusion X _).tmul ξ) (associator_tmul Y Z W η ζ w)).trans <|
      (associator_tmul X Y (fusion Z W).toBimodule ξ η ((fusion Z W).tmul ζ w)).symm.trans <|
      congrArg (associator X Y (fusion Z W).toBimodule).hom.toCLM
        (associator_tmul (fusion X Y).toBimodule Z W _ ζ w).symm
    refine (congrArg (associator X (fusion Y Z).toBimodule W).hom.toCLM ?_).trans
      (associator_tmul X (fusion Y Z).toBimodule W ξ ηζ w)
    refine (whiskerRight_tmul (associator X Y Z).hom W _ w).trans
      (congrArg (fun θ => (fusion _ W).tmul θ w) (Subtype.ext ?_))
    exact ContinuousLinearMap.ext fun v => associator_tmul X Y Z ξ η (ζ.1 v)

theorem triangle :
    (associator X Q.std.toBimodule Y).hom ≫ whiskerLeft X (leftUnitor Y).hom =
      whiskerRight (rightUnitor X).hom Y :=
  hom_ext_triple fun ξ η ζ => by
    obtain ⟨n, hn⟩ := FieldTheoryResults.ConnesFusion.exists_rep_eq η
    show (whiskerLeft X (leftUnitor Y).hom).toCLM
      ((associator X Q.std.toBimodule Y).hom.toCLM _) = _
    rw [associator_tmul, whiskerLeft_tmul, leftUnitor_tmul Y η n ζ hn, whiskerRight_tmul]
    refine ((fusion X Y).tmul_balanced ξ _ n ζ (ContinuousLinearMap.ext fun v => ?_)).symm
    show (rightUnitor X).hom.toCLM ((fusion X Q.std.toBimodule).tmul ξ (η.1 v)) =
      ξ.1 (Q.std.rep n v)
    rw [rightUnitor_tmul, hn]
    rfl

end BimoduleBicategory

/-- The bicategory of bimodules. Its objects are von Neumann algebras, its 1-morphisms from `P` to
`Q` are the `P`-`Q`-bimodules, composed by Connes fusion over the middle algebra, and its
2-morphisms are the homomorphisms of bimodules, composed as operators. The identity of `P` is its
standard form. The bimodules isomorphic to the composite of two bimodules are exactly their Connes
fusions, along every standard form of the middle algebra:
`BimoduleBicategory.nonempty_iso_comp_iff`. Every von Neumann algebra on a separable Hilbert space
has a standard form and so is an object (`VonNeumannAlgebra.nonempty_standardForm`); the factors,
with all 1-morphisms and 2-morphisms between them, are the bicategory of factors. Two objects with
the same von Neumann algebra are equivalent, so the choice of the standard form does not matter:
`BimoduleBicategory.nonempty_equivalence_standardForm`.

See more: standard textbooks
See more: bdh-conformal-nets-v p.4
Convention: the restriction of the objects to factors is dropped, so they are all von Neumann algebras with a standard form; a composite is a chosen Connes fusion, any other being isomorphic to it. -/
instance BimoduleBicategory : Bicategory.{u, u + 1} BimoduleBicategory.Obj.{u} where
  Hom P Q := VonNeumannAlgebra.Bimodule P.alg Q.alg
  id P := P.std.toBimodule
  comp X Y := (BimoduleBicategory.fusion X Y).toBimodule
  whiskerLeft X _ _ f := BimoduleBicategory.whiskerLeft X f
  whiskerRight f Y := BimoduleBicategory.whiskerRight f Y
  associator X Y Z := BimoduleBicategory.associator X Y Z
  leftUnitor X := BimoduleBicategory.leftUnitor X
  rightUnitor X := BimoduleBicategory.rightUnitor X
  whiskerLeft_id _ _ := BimoduleBicategory.whiskerLeft_id
  whiskerLeft_comp _ _ _ _ f g := BimoduleBicategory.whiskerLeft_comp f g
  id_whiskerLeft f := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 (BimoduleBicategory.leftUnitor_naturality f)
  comp_whiskerLeft X Y _ _ f := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 (BimoduleBicategory.associator_naturality_third f)
  id_whiskerRight _ _ := BimoduleBicategory.id_whiskerRight
  comp_whiskerRight f g _ := BimoduleBicategory.comp_whiskerRight f g
  whiskerRight_id f := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 (BimoduleBicategory.rightUnitor_naturality f)
  whiskerRight_comp f Y Z :=
    (Iso.eq_inv_comp _).2 (BimoduleBicategory.associator_naturality_first f).symm
  whisker_assoc X _ _ f Z := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 (BimoduleBicategory.associator_naturality_second f)
  whisker_exchange f g := BimoduleBicategory.whisker_exchange f g
  pentagon _ _ _ W := BimoduleBicategory.pentagon W
  triangle _ _ := BimoduleBicategory.triangle

end
