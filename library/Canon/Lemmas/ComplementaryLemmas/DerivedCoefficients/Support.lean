import Canon.AlgebraicGeometry.Hitchin.Support.Basic
import Canon.Lemmas.ComplementaryLemmas.DerivedCoefficients.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The constant sheaf and its support

In the constant formalism of complexes of vector spaces, with the t-structure whose heart lies in
degree `-d`, the constant sheaf has one perverse cohomology sheaf. It is simple, and its support is
the whole scheme.
-/

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.DerivedCoefficients

section Concentrated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : Triangulated.TStructure C) (Y : C) (b : ℤ) [t.IsLE Y b] [t.IsGE Y b]

/-- The cohomology of an object that is concentrated in degree `b`, in this degree. -/
def homologyObjIso : ((t.homology b).obj Y).obj ≅ Y⟦b⟧ :=
  have : t.IsLE (Y⟦b⟧) 0 := t.isLE_shift Y b b 0
  have : t.IsGE (Y⟦b⟧) 0 := t.isGE_shift Y b b 0
  (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (Y⟦b⟧))) ≪≫
    (asIso ((t.truncGEπ 0).app (Y⟦b⟧))).symm

/-- The cohomology of an object that is concentrated in degree `b`, in another degree. -/
theorem isZero_homology_obj {n : ℤ} (hn : n ≠ b) : IsZero ((t.homology n).obj Y) := by
  refine IsZero.of_full_of_faithful_of_isZero t.heart.ι _ ?_
  change IsZero ((t.truncGE 0).obj ((t.truncLE 0).obj (Y⟦n⟧)))
  rcases lt_or_gt_of_ne hn with h | h
  · have : t.IsGE (Y⟦n⟧) (b - n) := t.isGE_shift Y b n (b - n)
    have : t.IsGE (Y⟦n⟧) 1 := t.isGE_of_ge _ 1 (b - n)
    exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 rfl _)
  · have : t.IsLE (Y⟦n⟧) (b - n) := t.isLE_shift Y b n (b - n)
    have : t.IsLE (Y⟦n⟧) (-1) := t.isLE_of_le _ (b - n) (-1)
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 rfl _

end Concentrated

attribute [local instance] HasDerivedCategory.standard

variable (E : Type v) [Field E] (d c : ℤ)

/-- The one-dimensional space in degree `c`. -/
def line : DerivedCategory (ModuleCat.{v} E) :=
  (DerivedCategory.singleFunctor (ModuleCat.{v} E) c).obj (ModuleCat.of E E)

/-- The t-structure whose heart lies in degree `-d`. -/
abbrev t : Triangulated.TStructure (DerivedCategory (ModuleCat.{v} E)) :=
  DerivedCategory.TStructure.t.shift (-d)

variable {E} in
theorem isLE_iff (X : DerivedCategory (ModuleCat.{v} E)) {m n : ℤ} (h : n - d = m) :
    (t E d).IsLE X n ↔ X.IsLE m := by
  subst h
  exact ⟨fun h => ⟨h.le⟩, fun h => ⟨h.le⟩⟩

variable {E} in
theorem isGE_iff (X : DerivedCategory (ModuleCat.{v} E)) {m n : ℤ} (h : n - d = m) :
    (t E d).IsGE X n ↔ X.IsGE m := by
  subst h
  exact ⟨fun h => ⟨h.ge⟩, fun h => ⟨h.ge⟩⟩

/-- Vector spaces as objects of the heart. -/
def singleHeart : ModuleCat.{v} E ⥤ (t E d).heart.FullSubcategory :=
  (t E d).heart.lift (DerivedCategory.singleFunctor (ModuleCat.{v} E) (-d)) fun _ =>
    ((t E d).mem_heart_iff _).2 ⟨(isLE_iff d _ (zero_sub d)).2 inferInstance,
      (isGE_iff d _ (zero_sub d)).2 inferInstance⟩

instance : (singleHeart E d).EssSurj where
  mem_essImage Y := by
    obtain ⟨hle, hge⟩ := ((t E d).mem_heart_iff _).1 Y.property
    have := (isLE_iff d Y.obj (zero_sub d)).1 hle
    have := (isGE_iff d Y.obj (zero_sub d)).1 hge
    obtain ⟨M, ⟨e⟩⟩ := Y.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-d)
    exact ⟨M, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

instance : (singleHeart E d).IsEquivalence where
  faithful := ⟨fun h =>
    (DerivedCategory.singleFunctor (ModuleCat.{v} E) (-d)).map_injective (congrArg (·.hom) h)⟩
  full := ⟨fun f => ⟨(DerivedCategory.singleFunctor (ModuleCat.{v} E) (-d)).preimage f.hom, by
    ext; exact (DerivedCategory.singleFunctor (ModuleCat.{v} E) (-d)).map_preimage f.hom⟩⟩

instance : (t E d).IsLE (line E c) (c + d) :=
  (isLE_iff d _ (add_sub_cancel_right c d)).2 (inferInstanceAs (DerivedCategory.IsLE
    ((DerivedCategory.singleFunctor (ModuleCat.{v} E) c).obj _) c))

instance : (t E d).IsGE (line E c) (c + d) :=
  (isGE_iff d _ (add_sub_cancel_right c d)).2 (inferInstanceAs (DerivedCategory.IsGE
    ((DerivedCategory.singleFunctor (ModuleCat.{v} E) c).obj _) c))

/-- The only perverse cohomology sheaf of the constant sheaf. -/
def homologyLineIso : (((t E d).homology (c + d)).obj (line E c)).obj ≅ line E (-d) :=
  homologyObjIso (t E d) (line E c) (c + d) ≪≫
    ((DerivedCategory.singleFunctors (ModuleCat.{v} E)).shiftIso (c + d) (-d) c (by lia)).app _

theorem simple_homology_line : Simple (((t E d).homology (c + d)).obj (line E c)) :=
  have : Simple ((singleHeart E d).obj (ModuleCat.of E E)) := simple_obj _ _
  Simple.of_iso (ObjectProperty.isoMk (Y := (singleHeart E d).obj (ModuleCat.of E E)) _
    (homologyLineIso E d c))

section Support

attribute [local instance] TensorComplexes.derivedMonoidal

variable (k : Type u) [Field k] [Fintype k] [CharZero E] [IsAlgClosed E]
  (X : LocallyDiscrete Scheme.{u}ᵒᵖ)

instance : Preadditive ((cohomology k E).formalism.sheaves.obj X) :=
  inferInstanceAs (Preadditive (DerivedCategory (ModuleCat.{v} E)))

instance : HasZeroObject ((cohomology k E).formalism.sheaves.obj X) :=
  inferInstanceAs (HasZeroObject (DerivedCategory (ModuleCat.{v} E)))

instance : HasShift ((cohomology k E).formalism.sheaves.obj X) ℤ :=
  inferInstanceAs (HasShift (DerivedCategory (ModuleCat.{v} E)) ℤ)

instance (n : ℤ) : (shiftFunctor ((cohomology k E).formalism.sheaves.obj X) n).Additive :=
  inferInstanceAs (shiftFunctor (DerivedCategory (ModuleCat.{v} E)) n).Additive

instance : Pretriangulated ((cohomology k E).formalism.sheaves.obj X) :=
  inferInstanceAs (Pretriangulated (DerivedCategory (ModuleCat.{v} E)))

instance : IsTriangulated ((cohomology k E).formalism.sheaves.obj X) :=
  inferInstanceAs (IsTriangulated (DerivedCategory (ModuleCat.{v} E)))

/-- The t-structure of `D(X)` whose heart lies in degree `-d`. For a smooth scheme of dimension `d`
it is the perverse one. -/
def perverse : Triangulated.TStructure ((cohomology k E).formalism.sheaves.obj X) := t E d

variable (S : Scheme.{u})

/-- In the constant formalism every nonzero object has support all of `S`. -/
theorem support_eq_univ (B : (cohomology k E).formalism.sheaves.obj ⟨op S⟩) (hB : ¬ IsZero B) :
    (cohomology k E).formalism.sheaves.support B = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  simp only [Pseudofunctor.support, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro U hU _
  exact hB hU

variable {k S d} in
/-- A simple object of the heart is nonzero. -/
theorem not_isZero_obj_of_simple (B : (perverse E d k ⟨op S⟩).heart.FullSubcategory) [Simple B] :
    ¬ IsZero B.obj := fun h => Simple.not_isZero B
  (IsZero.of_full_of_faithful_of_isZero (perverse E d k ⟨op S⟩).heart.ι B h)

/-- The constant sheaf on `S`, placed in degree `c`. -/
def constant : (cohomology k E).formalism.sheaves.obj ⟨op S⟩ := line E c

theorem simple_homology_constant :
    Simple (((perverse E d k ⟨op S⟩).homology (c + d)).obj (constant E c k S)) :=
  simple_homology_line E d c

theorem isZero_homology_constant {n : ℤ} (hn : n ≠ c + d) :
    IsZero (((perverse E d k ⟨op S⟩).homology n).obj (constant E c k S)) :=
  isZero_homology_obj (t E d) (line E c) (c + d) hn

/-- The decomposition by support of the constant sheaf. -/
def decomposition : (cohomology k E).formalism.sheaves.SupportDecomposition
    (perverse E d k ⟨op S⟩) (constant E c k S) where
  ι := Unit
  supp _ := Set.univ
  supp_injective _ _ _ := rfl
  mem_range_supp_iff Z := by
    constructor
    · rintro ⟨_, rfl⟩
      have := simple_homology_constant E d c k S
      exact ⟨c + d, ((perverse E d k ⟨op S⟩).homology (c + d)).obj (constant E c k S), 𝟙 _, this,
        inferInstance, support_eq_univ E k S _ (not_isZero_obj_of_simple E _)⟩
    · rintro ⟨n, B, i, hB, _, hs⟩
      exact ⟨(), by rw [← hs, support_eq_univ E k S _ (not_isZero_obj_of_simple E B)]⟩
  piece _ n := ((perverse E d k ⟨op S⟩).homology n).obj (constant E c k S)
  bicone n := (limitBiconeOfUnique fun _ : Unit =>
    ((perverse E d k ⟨op S⟩).homology n).obj (constant E c k S)).bicone
  isBilimit n := (limitBiconeOfUnique fun _ : Unit =>
    ((perverse E d k ⟨op S⟩).homology n).obj (constant E c k S)).isBilimit
  ptIso _ := Iso.refl _
  support_eq _ _ B _ hB _ := support_eq_univ E k S _ (not_isZero_obj_of_simple E B)
  lo := c + d
  hi := c + d
  isZero_piece _ n hn := isZero_homology_constant E d c k S (by simpa using hn)
  exists_not_isZero _ :=
    have := simple_homology_constant E d c k S
    ⟨c + d, Simple.not_isZero _⟩

end Support

end ComplementaryLemmas.DerivedCoefficients
