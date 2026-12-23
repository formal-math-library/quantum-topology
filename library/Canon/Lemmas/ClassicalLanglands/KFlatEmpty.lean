import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.RetractionLocalization

/-!
# Tuples of complexes on empty schemes

Tuples of zero complexes form a section of the projection of tuples of K-flat complexes to their
schemes and lengths.  On empty schemes this section makes the projection a localisation.

## Main results

* `AlgebraicGeometry.Scheme.KFlatEmpty.isLocalizationAt_proj`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat HomologicalComplex
open scoped ZeroObject

noncomputable section

namespace AlgebraicGeometry.Scheme.KFlatEmpty

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- A sheaf of modules that is zero has no non-zero section. -/
theorem eq_zero_of_isZero {Z : Scheme.{u}} {M : Z.Modules} (h : IsZero M) {U : Z.Opens}
    (t : Γ(M, U)) : t = 0 :=
  congrArg (fun φ : M ⟶ M => Modules.Hom.app φ U t) (h.eq_of_src (𝟙 M) 0)

section

variable (X : P.FullSubcategory)

/-- The zero complex. -/
def zeroFlat : (isKFlatQuasicoherent X.obj.left).FullSubcategory :=
  ⟨(0 : CochainComplex X.obj.left.Modules ℤ),
    isKFlatQuasicoherent_of_isZero _ (Limits.isZero_zero _)⟩

end

/-- The morphism to a tuple of zero complexes over a morphism of schemes and of pointed sets. -/
def zeroHom {A : KFlatTuple P} {Y : P.FullSubcategory} {m : ℕ} (f : Y.obj ⟶ A.base.obj)
    (α : Fin A.arity → Option (Fin m)) : A ⟶ ⟨Y, m, fun _ => zeroFlat Y⟩ where
  base := f
  index := α
  map j :=
    { app := fun _ _ _ => 0
      app_eq_zero := fun _ _ _ _ => rfl
      map_add := fun _ _ _ _ _ _ _ => (add_zero 0).symm
      map_smul := fun _ _ _ _ _ _ _ => (smul_zero _).symm
      naturality := fun _ _ _ => map_zero _
      leibniz := fun _ _ _ => (map_zero _).trans
        (Finset.sum_eq_zero fun _ _ => smul_zero _).symm }

/-- Morphisms to zero complexes agree when their schemes and pointed maps agree. -/
theorem hom_ext_zero {A : KFlatTuple P} {Y : P.FullSubcategory} {m : ℕ}
    {f g : A ⟶ ⟨Y, m, fun _ => zeroFlat Y⟩} (hb : f.base = g.base) (hi : f.index = g.index) :
    f = g := by
  obtain ⟨b, α, φ⟩ := f
  obtain ⟨b', α', φ'⟩ := g
  subst hb hi
  congr
  funext j
  ext V x n
  exact (eq_zero_of_isZero
    ((eval _ _ n).map_isZero (Limits.isZero_zero (CochainComplex Y.obj.left.Modules ℤ))) _).trans
    (eq_zero_of_isZero
      ((eval _ _ n).map_isZero (Limits.isZero_zero (CochainComplex Y.obj.left.Modules ℤ))) _).symm

/-- Over an empty scheme every section of a module vanishes. -/
theorem eq_zero_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (M : Z.Modules) {U : Z.Opens}
    (t : Γ(M, U)) : t = 0 := by
  obtain rfl : U = ⊥ := by
    ext z
    exact isEmptyElim z
  have := Module.subsingleton Γ(Z, ⊥) Γ(M, ⊥)
  exact Subsingleton.elim _ _

variable (P) in
/-- The tuples of zero complexes, as a functor from the base. -/
def zeroSection : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ KFlatTuple P where
  obj b := ⟨b.1.unop, b.2.card, fun _ => zeroFlat b.1.unop⟩
  map g := zeroHom g.1.unop.hom g.2
  map_id b := hom_ext_zero rfl rfl
  map_comp g h := hom_ext_zero rfl rfl

/-- The map from the zero complexes to a tuple over the identity. -/
def fromZero (A : KFlatTuple P) :
    (⟨A.base, A.arity, fun _ => zeroFlat A.base⟩ : KFlatTuple P) ⟶ A where
  base := 𝟙 A.base.obj
  index := some
  map j :=
    { app := fun _ _ _ => 0
      app_eq_zero := fun _ _ _ _ => rfl
      map_add := fun _ _ _ _ _ _ _ => (add_zero 0).symm
      map_smul := fun _ _ _ _ _ _ _ => (smul_zero _).symm
      naturality := fun _ _ _ => map_zero _
      leibniz := fun _ _ _ => (map_zero _).trans
        (Finset.sum_eq_zero fun _ _ => smul_zero _).symm }

/-- The map from a tuple of zero complexes, natural on empty schemes. -/
def zeroTransformation (hP : ∀ Y, P Y → IsEmpty Y.left) :
    KFlatTuple.proj.{u} (P := P) ⋙ zeroSection P ⟶ 𝟭 _ where
  app A := fromZero A
  naturality A B f := by
    have := hP B.base.obj B.base.property
    refine KFlatTuple.Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
      fun j V x n => ?_
    · funext i
      exact (Option.bind_fun_some _).trans rfl
    · have h₁ : ∀ (U U' : B.base.obj.left.Opens), U = U' := fun U U' => by
        ext z
        exact isEmptyElim z
      have key : ∀ (U U' : B.base.obj.left.Opens) (t : Γ((B.complex j).obj.X n, U))
          (t' : Γ((B.complex j).obj.X n, U')), HEq t t' := fun U U' t t' => by
        obtain rfl := h₁ U U'
        exact heq_of_eq ((eq_zero_of_isEmpty _ t).trans (eq_zero_of_isEmpty _ t').symm)
      exact key _ _ _ _

/-- The map that forgets the second of two zero complexes. -/
def forgetSecond (Y : P.FullSubcategory) :
    (⟨Y, 2, fun _ => zeroFlat Y⟩ : KFlatTuple P) ⟶ ⟨Y, 1, fun _ => zeroFlat Y⟩ :=
  zeroHom (𝟙 Y.obj) ![some 0, none]

/-- The nerve of the projection sends the edge of a morphism to the edge of its image. -/
theorem nerveMap_proj_mk₁ {A B : KFlatTuple P} (f : A ⟶ B) :
    (nerveMap (KFlatTuple.proj.{u} (P := P))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (KFlatTuple.proj.{u}.map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- On empty schemes the projection of tuples is a localisation at every class of morphisms that
lies over isomorphisms and contains the maps from zero complexes. -/
theorem isLocalizationAt_proj (hP : ∀ Y, P Y → IsEmpty Y.left)
    (W : MorphismProperty (KFlatTuple P))
    (hW : ∀ {A B : KFlatTuple P} (f : A ⟶ B), W f → IsIso (KFlatTuple.proj.{u}.map f))
    (hW₀ : ∀ A, W (fromZero A)) :
    SSet.IsLocalizationAt (fun e => W (e : ComposableArrows _ 1).hom)
      (nerveMap (KFlatTuple.proj.{u} (P := P))) := by
  refine SSet.isLocalizationAt_of_retraction _ (nerveMap (zeroSection P)) ?_ (fun e he => ?_)
    (nerveHomotopy (zeroTransformation hP)) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) fun a => ?_
  · rfl
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso (KFlatTuple.proj.{u}.map f) := hW f he
    exact nerveMap_proj_mk₁ f ▸ SSet.isInvertibleEdge_nerve_mk₁ (KFlatTuple.proj.{u}.map f)
  · obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective a
    rw [component_nerveHomotopy]
    exact hW₀ A

/-- The flip of every pointed finite set, which reverses the order of its points, as a functor. -/
def flipPoints : FinPtd.{u + 1} ⥤ FinPtd.{u + 1} where
  obj n := n
  map f := fun i => (f i.rev).map Fin.rev
  map_id n := funext fun i => congrArg some (Fin.rev_rev i)
  map_comp f g := funext fun i => by
    show ((f i.rev).bind g).map Fin.rev =
      ((f i.rev).map Fin.rev).bind fun k => (g k.rev).map Fin.rev
    cases f i.rev with
    | none => simp
    | some k => simp [Fin.rev_rev]

/-- The flip of the points is an involution. -/
theorem flipPoints_flipPoints : flipPoints.{u} ⋙ flipPoints.{u} = 𝟭 FinPtd.{u + 1} :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun m n f => funext fun i => by
    show ((f i.rev.rev).map Fin.rev).map Fin.rev = _
    rw [Fin.rev_rev, Option.map_map]
    simp only [Function.comp_def, Fin.rev_rev, Option.map_id']
    exact (congrFun ((Category.id_comp (f ≫ 𝟙 n)).trans (Category.comp_id f)) i).symm

end AlgebraicGeometry.Scheme.KFlatEmpty
