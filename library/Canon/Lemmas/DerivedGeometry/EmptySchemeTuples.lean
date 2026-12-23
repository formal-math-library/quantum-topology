import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.DerivedGeometry.DModuleExamples

/-!
# Tuples of complexes on schemes without points

On schemes without points all sections vanish: the categories of operators of complexes are
equivalent to pairs of a scheme and a pointed finite set, and their quasi-isomorphisms are their
isomorphisms.

## Main definitions and results

* `DerivedGeometry.EmptySchemeTuples.dModuleSection`, `DerivedGeometry.EmptySchemeTuples.kFlatSection`
* `DerivedGeometry.EmptySchemeTuples.kFlatQuasiIso_iff`
-/

noncomputable section

universe u

open CategoryTheory Opposite InfinityCat AlgebraicGeometry
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)

namespace DerivedGeometry.EmptySchemeTuples

variable {k : Type u} [CommRing k]

/-- The schemes over `k` without points. -/
abbrev emptySchemes (k : Type u) [CommRing k] :
    ObjectProperty (Over (Spec (CommRingCat.of k))) :=
  fun X => IsEmpty X.left

/-- On a scheme without points every section of every sheaf of modules is zero. -/
theorem subsingleton_sections {X : Scheme.{u}} [IsEmpty X] (M : X.Modules) (U : X.Opens) :
    Subsingleton Γ(M, U) := by
  have : Subsingleton Γ(X, U) := by
    rw [show U = ⊥ from TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)]
    infer_instance
  exact Module.subsingleton Γ(X, U) Γ(M, U)

/-- The zero multilinear map into a complex on a scheme without points. -/
def zeroMultilinear {X Y : Scheme.{u}} [IsEmpty Y] (f : Y ⟶ X) {ι : Type} [Fintype ι]
    [LinearOrder ι] (K : ι → CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ) :
    ComplexMultilinearMap f K L where
  app _ _ _ := 0
  app_eq_zero _ _ _ _ := rfl
  map_add U x a m v w n := (subsingleton_sections (L.X n) _).elim _ _
  map_smul U x a m r v n := (subsingleton_sections (L.X n) _).elim _ _
  naturality i x n := (subsingleton_sections (L.X n) _).elim _ _
  leibniz U x n := (subsingleton_sections (L.X (n + 1)) _).elim _ _

/-- `O` in degree zero, as an entry of a tuple. -/
abbrev structureEntry (X : Over (Spec (CommRingCat.of k))) :
    (isKFlatDModuleComplex X).FullSubcategory :=
  ⟨DModuleExamples.structureComplex X 0, Scheme.isKFlatQuasicoherent_of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (forgetAction X) (ComplexShape.up ℤ) 0).app
        (structureModule X) ≪≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso
        (forgetActionStructureModuleIso X)).symm
    (Scheme.isKFlatQuasicoherent_single_unit X.left)⟩

/-- Between tuples on schemes without points a map of schemes and a map of pointed sets give
exactly one map. -/
theorem proj_full_faithful :
    (DModuleTuple.proj (P := emptySchemes k)).Full ∧
      (DModuleTuple.proj (P := emptySchemes k)).Faithful := by
  refine ⟨⟨fun {A B} g => ?_⟩, ⟨fun {A B} F G h => ?_⟩⟩
  · have := B.base.property
    let α : Fin A.arity → Option (Fin B.arity) := g.2
    exact ⟨⟨{
        base := g.1.unop.hom
        index := α
        map := fun j => zeroMultilinear _ (fun i : {i // α i = some j} =>
          (A.toKFlatTuple.complex i.1).obj) _ },
      fun j U x n r c m hx U' h v hv => (subsingleton_sections
        (((forgetActionComplex B.base.obj).obj (B.complex j).obj).X n) U').elim _ _⟩, rfl⟩
  · have := B.base.property
    refine Subtype.ext (KFlatTuple.Hom.ext' ?_ ?_ fun j U x n => ?_)
    · exact congrArg (fun t => t.1.unop.hom) h
    · exact congrArg Prod.snd h
    · have hb : F.1.base = G.1.base := congrArg (fun t => t.1.unop.hom) h
      exact Subsingleton.helim (h₁ := subsingleton_sections _ _)
        (by rw [hb]) _ _

/-- On schemes without points the tuples are the pairs of a scheme and a number, up to
equivalence. -/
theorem proj_essSurj : (DModuleTuple.proj (P := emptySchemes k)).EssSurj :=
  ⟨fun b => ⟨⟨b.1.unop, b.2.card, fun _ => structureEntry b.1.unop.obj⟩, ⟨Iso.refl _⟩⟩⟩

/-- The same for tuples of complexes of quasi-coherent sheaves. -/
theorem kFlatProj_full_faithful :
    (KFlatTuple.proj (P := emptySchemes k)).Full ∧
      (KFlatTuple.proj (P := emptySchemes k)).Faithful := by
  refine ⟨⟨fun {A B} g => ?_⟩, ⟨fun {A B} F G h => ?_⟩⟩
  · have := B.base.property
    let α : Fin A.arity → Option (Fin B.arity) := g.2
    exact ⟨{ base := g.1.unop.hom
             index := α
             map := fun j => zeroMultilinear _ (fun i : {i // α i = some j} =>
               (A.complex i.1).obj) _ }, rfl⟩
  · have := B.base.property
    refine KFlatTuple.Hom.ext' ?_ ?_ fun j U x n => ?_
    · exact congrArg (fun t => t.1.unop.hom) h
    · exact congrArg Prod.snd h
    · have hb : F.base = G.base := congrArg (fun t => t.1.unop.hom) h
      exact Subsingleton.helim (h₁ := subsingleton_sections _ _) (by rw [hb]) _ _

/-- Zero maps between tuples of copies of `O`. -/
def structureMap {X Y : (emptySchemes k).FullSubcategory} (f : Y ⟶ X) {m n : ℕ}
    (α : Fin m → Option (Fin n)) :
    (⟨X, m, fun _ => structureEntry X.obj⟩ : DModuleTuple (emptySchemes k)) ⟶
      ⟨Y, n, fun _ => structureEntry Y.obj⟩ :=
  have := Y.property
  ⟨{ base := f.hom
     index := α
     map := fun j => zeroMultilinear _ (fun _ : {i // α i = some j} =>
       ((underlyingKFlat X.obj).obj (structureEntry X.obj)).obj) _ },
    fun _ U _ n _ _ _ _ U' _ _ _ => (subsingleton_sections
      (((forgetActionComplex Y.obj).obj (structureEntry Y.obj).obj).X n) U').elim _ _⟩

/-- Tuples of copies of `O` as a section of the projection. -/
def dModuleSection :
    (emptySchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ DModuleTuple (emptySchemes k) where
  obj b := ⟨b.1.unop, b.2.card, fun _ => structureEntry b.1.unop.obj⟩
  map g := structureMap g.1.unop g.2
  map_id _ := (proj_full_faithful (k := k)).2.map_injective rfl
  map_comp _ _ := (proj_full_faithful (k := k)).2.map_injective rfl

/-- Tuples of copies of `O` without action, as a section of the projection. -/
def kFlatSection :
    (emptySchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ KFlatTuple (emptySchemes k) :=
  dModuleSection ⋙ DModuleTuple.forget

theorem dModuleSection_proj :
    dModuleSection ⋙ DModuleTuple.proj (P := emptySchemes k) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

theorem kFlatSection_proj :
    kFlatSection ⋙ KFlatTuple.proj (P := emptySchemes k) = 𝟭 _ :=
  dModuleSection_proj

/-- A map of tuples over the identity whose entries are identities is the identity. -/
theorem ofHoms_id {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (A : KFlatTuple P) :
    KFlatTuple.ofHoms (X := A.base) (fun i => 𝟙 (A.complex i)) = 𝟙 A :=
  KFlatTuple.Hom.ext' rfl rfl fun _ _ _ _ => heq_of_eq rfl

/-- The quasi-isomorphisms of tuples on schemes without points are the isomorphisms. -/
theorem kFlatQuasiIso_iff {A B : KFlatTuple (emptySchemes k)} (f : A ⟶ B) :
    KFlatTuple.quasiIso _ f ↔ IsIso f := by
  constructor
  · rintro ⟨X, n, K, L, φ, -, ⟨e⟩⟩
    have := (kFlatProj_full_faithful (k := k)).1
    have := (kFlatProj_full_faithful (k := k)).2
    have : IsIso ((KFlatTuple.proj (P := emptySchemes k)).map (KFlatTuple.ofHoms φ)) :=
      inferInstanceAs (IsIso (𝟙 ((op X, FinPtd.of.{u + 1} n) :
        (emptySchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
    have : IsIso (KFlatTuple.ofHoms φ) := isIso_of_reflects_iso _ KFlatTuple.proj
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).2 this
  · intro hf
    refine ⟨B.base, B.arity, B.complex, B.complex, fun i => 𝟙 _, fun i => ?_,
      ⟨Arrow.isoMk (asIso f) (Iso.refl _) ?_⟩⟩
    · exact inferInstanceAs (QuasiIso (𝟙 (B.complex i).obj))
    · rw [ofHoms_id]
      rfl

/-- The same with actions. -/
theorem dModuleQuasiIso_iff {A B : DModuleTuple (emptySchemes k)} (f : A ⟶ B) :
    DModuleTuple.quasiIso _ f ↔ IsIso f := by
  refine (kFlatQuasiIso_iff (DModuleTuple.forget.map f)).trans ⟨fun h => ?_, fun h => inferInstance⟩
  have := (proj_full_faithful (k := k)).1
  have := (proj_full_faithful (k := k)).2
  have : IsIso ((DModuleTuple.proj (P := emptySchemes k)).map f) :=
    Functor.map_isIso KFlatTuple.proj (DModuleTuple.forget.map f)
  exact isIso_of_reflects_iso _ DModuleTuple.proj

end DerivedGeometry.EmptySchemeTuples

end
