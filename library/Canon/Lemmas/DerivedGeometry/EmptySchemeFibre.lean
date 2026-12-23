import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.InfinityCat.TrivialFibrationLocalization
import Canon.Lemmas.DerivedGeometry.PointDModuleLocalization
import Canon.Lemmas.FurtherNotions.NerveFibre

/-!
# Tuples of complexes over one scheme without points

On a scheme without points all sections vanish, so that a tuple of complexes on it is its length and
a map of tuples its map of pointed finite sets: the tuples over such a scheme are pointed finite sets
up to equivalence.

## Main results

* `DerivedGeometry.trivialFibrations_operatorFibre`: a criterion for a category of operators.
* `DerivedGeometry.EmptySchemeTuples.trivialFibrations_dModuleFibre`,
  `DerivedGeometry.EmptySchemeTuples.trivialFibrations_kFlatFibre`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry
open AlgebraicGeometry.Scheme (KFlatTuple)

noncomputable section

namespace DerivedGeometry

section Criterion

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C)

/-- If maps to the tuples over `c` are their images in `Cᵒᵖ × Fin_*`, and there is a tuple of each
length over `c`, then the tuples over `c` are pointed finite sets. -/
theorem trivialFibrations_operatorFibre
    (h : ∀ A B : T, (pr.obj B).1 = op c → Function.Bijective (pr.map : (A ⟶ B) → _))
    (hs : ∀ n, ∃ A, pr.obj A = (op c, n)) :
    trivialFibrations ((operatorFibre pr c).ι ≫ operatorToNFin pr) := by
  let p := pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}
  let G : Functor.Fiber p (op c) ⥤ ULiftHom.{u} FinPtd.{u + 1} :=
    Functor.Fiber.fiberInclusion ⋙ pr ⋙ CategoryTheory.Prod.snd _ _ ⋙ ULiftHom.up
  have hfull : G.Full := ⟨fun {a b} α => by
    obtain ⟨f, hf⟩ := (h a.1 b.1 b.2).2 (eqToHom (a.2.trans b.2.symm), α.down)
    have : p.IsHomLift (𝟙 (op c)) f := IsHomLift.of_fac' p _ f a.2 b.2
      ((congrArg Prod.fst hf).trans (by simp))
    exact ⟨⟨f, this⟩, congrArg (fun t => ULift.up t.2) hf⟩⟩
  have hfaith : G.Faithful := ⟨fun {a b} f g hfg => by
    have hf := f.2
    have hg := g.2
    exact Functor.Fiber.hom_ext ((h a.1 b.1 b.2).1 (Prod.ext
      ((IsHomLift.fac' p (𝟙 (op c)) f.1).trans (IsHomLift.fac' p (𝟙 (op c)) g.1).symm)
      (congrArg ULift.down hfg)))⟩
  have hsurj : Function.Surjective G.obj := fun n => by
    obtain ⟨A, hA⟩ := hs n
    exact ⟨⟨A, congrArg Prod.fst hA⟩, congrArg Prod.snd hA⟩
  let D : nerve (ULiftHom.{u} FinPtd.{u + 1}) ≅ NFin.{u + 1} :=
    { hom := { app := fun _ => ↾fun x => (x ⋙ ULiftHom.down : ComposableArrows FinPtd.{u + 1} _) }
      inv := { app := fun _ => ↾fun x =>
        ((x : ComposableArrows FinPtd.{u + 1} _) ⋙ ULiftHom.up :
          ComposableArrows (ULiftHom.{u} FinPtd.{u + 1}) _) } }
  obtain ⟨e, he⟩ := FurtherNotions.NerveFibre.exists_iso_fibre p (op c)
  have hG : e.inv ≫ nerveMap G ≫ D.hom = (operatorFibre pr c).ι ≫ operatorToNFin pr := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he]
    rfl
  have : IsIso D.hom := D.isIso_hom
  exact hG ▸ trivialFibrations_comp (trivialFibrations_of_isIso e.inv)
    (trivialFibrations_comp (trivialFibrations_nerveMap G hsurj) (trivialFibrations_of_isIso D.hom))

variable {pr} in
/-- A map of tuples over an isomorphism lies over an invertible map of pointed finite sets. -/
theorem isInvertibleEdge_operatorToNFin {e : (nerve T) _⦋1⦌}
    (h : IsIso (pr.map (e : ComposableArrows T 1).hom)) :
    NFin.{u + 1}.IsInvertibleEdge ((operatorToNFin pr).app _ e) := by
  let x : ComposableArrows FinPtd.{u + 1} 1 :=
    (e : ComposableArrows T 1) ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}
  have : IsIso x.hom := inferInstanceAs (IsIso ((CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}).map
    (pr.map (e : ComposableArrows T 1).hom)))
  have h' := isInvertibleEdge_nerve_mk₁ x.hom
  rw [ComposableArrows.mk₁_hom] at h'
  exact h'

end Criterion

namespace EmptySchemeTuples

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- The scheme without points is smooth, separated and of finite type. -/
theorem exists_isEmpty (k : Type u) [CommRing k] :
    ∃ X : (smoothSeparatedFiniteType k).FullSubcategory, IsEmpty X.obj.left := by
  have h : smoothSeparatedFiniteType k (Over.mk (Limits.initial.to (Spec (CommRingCat.of k)))) := by
    refine ⟨?_, ?_, ?_⟩
    all_goals dsimp; infer_instance
  exact ⟨⟨_, h⟩, inferInstanceAs (IsEmpty (⊥_ Scheme.{u}))⟩

/-- A map of tuples to a scheme without points is a map of schemes and a map of pointed sets. -/
theorem bijective_kFlatProj_map (A B : KFlatTuple P) [IsEmpty B.base.obj.left] :
    Function.Bijective ((KFlatTuple.proj (P := P)).map : (A ⟶ B) → _) := by
  refine ⟨fun F G h => KFlatTuple.Hom.ext' (congrArg (fun t => t.1.unop.hom) h)
    (congrArg Prod.snd h) fun j U x n => ?_, fun g => ?_⟩
  · have hb : F.base = G.base := congrArg (fun t => t.1.unop.hom) h
    exact Subsingleton.helim (h₁ := subsingleton_sections _ _) (by rw [hb]) _ _
  · let α : Fin A.arity → Option (Fin B.arity) := g.2
    exact ⟨{ base := g.1.unop.hom
             index := α
             map := fun j => zeroMultilinear _ (fun i : {i // α i = some j} =>
               (A.complex i.1).obj) _ }, rfl⟩

/-- The same for complexes of D-modules. -/
theorem bijective_dModuleProj_map (A B : DModuleTuple P) [IsEmpty B.base.obj.left] :
    Function.Bijective ((DModuleTuple.proj (P := P)).map : (A ⟶ B) → _) := by
  have : IsEmpty B.toKFlatTuple.base.obj.left := inferInstanceAs (IsEmpty B.base.obj.left)
  have h := bijective_kFlatProj_map A.toKFlatTuple B.toKFlatTuple
  refine ⟨fun F G hFG => Subtype.ext (h.1 hFG), fun g => ?_⟩
  obtain ⟨f, hf⟩ := h.2 g
  exact ⟨⟨f, fun j U x n r c m hx U' h v hv => (subsingleton_sections
    (((forgetActionComplex B.base.obj).obj (B.complex j).obj).X n) U').elim _ _⟩, hf⟩

/-- A quasi-isomorphism of tuples lies over an isomorphism of schemes and a bijection. -/
theorem isIso_kFlatProj_map {A B : KFlatTuple P} {f : A ⟶ B} (hf : KFlatTuple.quasiIso P f) :
    IsIso ((KFlatTuple.proj (P := P)).map f) := by
  obtain ⟨X, n, K, L, φ, -, ⟨e⟩⟩ := hf
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((KFlatTuple.proj (P := P)).mapArrow.mapIso e)).2
      (inferInstanceAs (IsIso (𝟙 ((op X, FinPtd.of.{u + 1} n) :
        P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}))))

/-- The tuples of complexes of quasi-coherent sheaves on a scheme without points are pointed finite
sets. -/
theorem trivialFibrations_kFlatFibre (X : P.FullSubcategory) [IsEmpty X.obj.left] :
    trivialFibrations ((operatorFibre (KFlatTuple.proj (P := P)) X).ι ≫
      operatorToNFin (KFlatTuple.proj (P := P))) :=
  trivialFibrations_operatorFibre _ X (fun A B h =>
    have : IsEmpty B.base.obj.left := by rwa [show B.base = X from congrArg unop h]
    bijective_kFlatProj_map A B)
    fun n => ⟨(⟨X, n.card, fun _ => structureEntry X.obj⟩ : DModuleTuple P).toKFlatTuple, rfl⟩

/-- The tuples of complexes of D-modules on a scheme without points are pointed finite sets. -/
theorem trivialFibrations_dModuleFibre (X : P.FullSubcategory) [IsEmpty X.obj.left] :
    trivialFibrations ((operatorFibre (DModuleTuple.proj (P := P)) X).ι ≫
      operatorToNFin (DModuleTuple.proj (P := P))) :=
  trivialFibrations_operatorFibre _ X (fun A B h =>
    have : IsEmpty B.base.obj.left := by rwa [show B.base = X from congrArg unop h]
    bijective_dModuleProj_map A B)
    fun n => ⟨⟨X, n.card, fun _ => structureEntry X.obj⟩, rfl⟩

/-- On a scheme without points functors over pointed finite sets to a category that is equivalent
to these are localisations at the quasi-isomorphisms of complexes of quasi-coherent sheaves. -/
theorem isLocalization_kFlat (X : P.FullSubcategory) [IsEmpty X.obj.left] {Z : SSet.{u + 1}}
    {q : Z ⟶ NFin.{u + 1}} (hq : trivialFibrations q)
    {Λ : (operatorFibre (KFlatTuple.proj (P := P)) X : SSet.{u + 1}) ⟶ Z}
    (h : Λ ≫ q = (operatorFibre _ X).ι ≫ operatorToNFin (KFlatTuple.proj (P := P))) :
    IsLocalization Λ
      {e | KFlatTuple.quasiIso P (show ComposableArrows (KFlatTuple P) 1 from e.1).hom} :=
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  isLocalization_of_trivialFibrations (trivialFibrations_kFlatFibre X) hq h fun _ he =>
    isInvertibleEdge_operatorToNFin (isIso_kFlatProj_map he)

/-- The same for complexes of D-modules. -/
theorem isLocalization_dModule (X : P.FullSubcategory) [IsEmpty X.obj.left] {Z : SSet.{u + 1}}
    {q : Z ⟶ NFin.{u + 1}} (hq : trivialFibrations q)
    {Λ : (operatorFibre (DModuleTuple.proj (P := P)) X : SSet.{u + 1}) ⟶ Z}
    (h : Λ ≫ q = (operatorFibre _ X).ι ≫ operatorToNFin (DModuleTuple.proj (P := P))) :
    IsLocalization Λ
      {e | DModuleTuple.quasiIso P (show ComposableArrows (DModuleTuple P) 1 from e.1).hom} :=
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  isLocalization_of_trivialFibrations (trivialFibrations_dModuleFibre X) hq h fun _ he =>
    isInvertibleEdge_operatorToNFin (isIso_kFlatProj_map he)

/-- The complexes of D-modules on a scheme without points form a contractible category. -/
theorem trivialFibrations_toUnit_complexes (X : Over (Spec (CommRingCat.of k))) [IsEmpty X.left] :
    trivialFibrations (toUnit (nerve (CochainComplex (DModule X) ℤ))) := by
  have : Nonempty (CochainComplex (DModule X) ℤ) := ⟨PointDModules.zeroComplex X⟩
  have hs (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) : Subsingleton (M ⟶ N) :=
    ⟨fun f g => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun z =>
        (subsingleton_sections ((forgetAction X).obj N) U.unop).elim _ _))⟩
  refine trivialFibrations_toUnit_nerve fun K L => ?_
  have : Subsingleton (K ⟶ L) := ⟨fun f g =>
    HomologicalComplex.hom_ext _ _ fun n => ObjectProperty.hom_ext _ ((hs _ _).elim _ _)⟩
  exact ⟨⟨⟨{ f := fun _ => ObjectProperty.homMk 0
             comm' := fun _ _ _ => ObjectProperty.hom_ext _ ((hs _ _).elim _ _) }⟩,
    fun _ => Subsingleton.elim _ _⟩⟩

end EmptySchemeTuples

end DerivedGeometry

end
