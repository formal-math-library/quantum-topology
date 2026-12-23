import Canon.InfinityCat.CorrespondenceFibre
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.LocalSystemPoints
import Canon.Lemmas.InfinityCat.MappingFibrationEmpty

/-!
# Spectral spaces over the scalars and over the module without labels

Over an operation with scalar output a point of the spectral spaces is its algebra alone, and over
the identity of the module without labels it is a map to `W` from the whole de Rham stack, that is,
a point of the prestack of local systems.

## Main definitions

* `LanglandsStatement.scalarToLocalSystemPoints`: the points over scalar outputs.
* `LanglandsStatement.identityPointsToLocalSystems`, `identityPointsToDgPoints`: the points over
  the identity of the module without labels as local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k]

/-- Two maps to chains of elements over the same chains agree when the elements over these are
unique. -/
theorem nerveElements_hom_ext {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Type (u + 1)}
    {K : SSet.{u + 1}} {f g : K ⟶ nerve F.Elements}
    (h : f ≫ nerveMap (CategoryOfElements.π F) = g ≫ nerveMap (CategoryOfElements.π F))
    (hu : ∀ (d : SimplexCategoryᵒᵖ) (s : K.obj d) (i : Fin (d.unop.len + 1)),
      Subsingleton (F.obj (((f.app d s).obj i).1))) : f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  have e : f.app d s ⋙ CategoryOfElements.π F = g.app d s ⋙ CategoryOfElements.π F :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h d) s
  have ho : ∀ i, (f.app d s).obj i = (g.app d s).obj i := fun i => by
    have key : ∀ (a b : F.Elements), Subsingleton (F.obj a.1) → a.1 = b.1 → a = b := by
      rintro ⟨a, x⟩ ⟨_, y⟩ hx rfl
      exact congrArg (Sigma.mk a) (Subsingleton.elim x y)
    exact key _ _ (hu d s i) (Functor.congr_obj e i)
  refine CategoryTheory.Functor.hext ho fun i j φ => ?_
  have key : ∀ {a b a' b' : F.Elements} (_ : a = a') (_ : b = b') (x : a ⟶ b) (y : a' ⟶ b'),
      HEq x.val y.val → HEq x y := by
    rintro a b _ _ rfl rfl x y h
    exact heq_of_eq (CategoryOfElements.ext _ _ _ (eq_of_heq h))
  exact key (ho i) (ho j) _ _ (Functor.hcongr_hom e φ)

variable (X : Over (Spec (CommRingCat.of k)))

/-! ### Scalar outputs -/

/-- An operation with a scalar output, as an operation of Hecke actions with no labels. -/
theorem outputSlot_scalar (κ : ScalarOperation.{u + 1}) :
    outputSlot ((KeptOperation.toWhole scalarEmbedding).obj κ) = .scalar κ.root :=
  (slot_natAdd _).trans (Fin.lastCases_castSucc _)

/-- There is one tuple over an operation with scalar output. -/
def scalarTuple (p : ScalarOperation.{u + 1} × CommAlgCat.{u} k) :
    HeckeTuple X ((KeptOperation.toWhole scalarEmbedding).obj p.1, p.2) :=
  ⟨fun i => (Fin.cast (congrArg Slot.labels (outputSlot_scalar p.1)) i).elim0,
    fun i => (Fin.cast (congrArg Slot.labels (outputSlot_scalar p.1)) i).elim0⟩

/-- The operations with scalar output and the algebras, as elements of the tuples. -/
def scalarTupleFunctor :
    ScalarOperation.{u + 1} × CommAlgCat.{u} k ⥤ (heckeTupleFunctor X).Elements where
  obj p := ⟨((KeptOperation.toWhole scalarEmbedding).obj p.1, p.2), ⟨scalarTuple X p⟩⟩
  map {p q} f := ⟨((KeptOperation.toWhole scalarEmbedding).map f.1, f.2),
    congrArg ULift.up (Subtype.ext (funext fun i =>
      (Fin.cast (congrArg Slot.labels (outputSlot_scalar q.1)) i).elim0))⟩

/-- The chains of operations with scalar output with chains of algebras. -/
def scalarOperationChains : nerve ScalarOperation.{u + 1} ⊗ nerve (CommAlgCat.{u} k) ⟶
    nerve (ScalarOperation.{u + 1} × CommAlgCat.{u} k) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The tuples over the operations with scalar output. -/
def scalarTuples : (nerve ScalarOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k ⟶
    (heckeTuples X).left :=
  pullback.lift (nerveMap (KeptOperation.toWhole scalarEmbedding) ▷ animatedAlgebras k)
    ((nerve ScalarOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) ≫ scalarOperationChains ≫
      nerveMap (scalarTupleFunctor X))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- The operation and the algebra of these tuples. -/
theorem scalarTuples_hom :
    scalarTuples X ≫ (heckeTuples X).hom =
      nerveMap (KeptOperation.toWhole scalarEmbedding) ▷ animatedAlgebras k :=
  pullback.lift_fst _ _ _

/-- A part of an operation with scalar output has scalar output. -/
theorem outputSlot_scalar_of_hom {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ')
    {b : Fin ρ.tgt.scalars.card} (hb : outputSlot ρ = .scalar b) :
    ∃ a, outputSlot ρ' = .scalar a := by
  have h := (slotMap_outputSlot f).trans (congrArg some hb)
  revert h
  generalize outputSlot ρ' = s
  intro h
  rcases s with a | a | _
  · simp only [slotMap] at h
    split at h
    · cases h
    · rcases hc : f.post.points.index a with _ | c <;> rw [hc] at h <;> cases h
  · exact ⟨a, rfl⟩
  · cases h

/-- A point with a scalar output has no support. -/
theorem no_support_of_scalar (e : (heckeTuples X).left _⦋1⦌)
    (t : ((nerve ScalarOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (z : (heckeSupport X).left _⦋0⦌) (h₀ : vertexOf e (0 : Fin 2) = (scalarTuples X).app _ t)
    (h₁ : vertexOf e (1 : Fin 2) = (heckeSupport X).hom.app _ z) : False := by
  let q : (heckeTuples X).left ⟶ nerve HeckeOperation.{u} := (heckeTuples X).hom ≫ fst _ _
  let y : ComposableArrows HeckeOperation.{u} 1 := q.app _ e
  let op₀ : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ →
      HeckeOperation.{u} := fun v =>
    ((fst (nerve HeckeOperation.{u}) (animatedAlgebras k)).app _ v :
      ComposableArrows HeckeOperation.{u} 0).obj 0
  have hy₀ : y.obj 0 = (KeptOperation.toWhole scalarEmbedding).obj (t.1.obj 0) := by
    have h := congrArg (fun v : (nerve HeckeOperation.{u} : SSet.{u + 1}) _⦋0⦌ =>
      (v : ComposableArrows HeckeOperation.{u} 0).obj 0)
      ((vertexOf_app q e (0 : Fin 2)).trans (congrArg (q.app _) h₀))
    exact h.trans (congrArg op₀
      (ConcreteCategory.congr_hom (NatTrans.congr_app (scalarTuples_hom X) _) t))
  let c : ComposableArrows (heckeSupportProperty X).FullSubcategory 0 :=
    (pullback.snd (reducedHeckeChains (k := k)) (nerveMap ((heckeSupportProperty X).ι ⋙
      CategoryOfElements.π (heckePairFunctor X)))).app _ z
  have hy₁ : y.obj 1 = (c.obj 0).obj.1.1 := by
    have h := congrArg (fun v : (nerve HeckeOperation.{u} : SSet.{u + 1}) _⦋0⦌ =>
      (v : ComposableArrows HeckeOperation.{u} 0).obj 0)
      ((vertexOf_app q e (1 : Fin 2)).trans (congrArg (q.app _) h₁))
    refine h.trans ?_
    refine (congrArg op₀
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ _ : (heckeSupport X).hom ≫ (heckeTuples X).hom = _) _) z)).trans ?_
    exact congrArg (fun v : ComposableArrows (HeckeOperationWithAlgebra k) 0 => (v.obj 0).1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedHeckeChains (k := k))
          (g := nerveMap ((heckeSupportProperty X).ι ⋙
            CategoryOfElements.π (heckePairFunctor X)))) _) z)
  obtain ⟨a, ha⟩ := outputSlot_scalar_of_hom (eqToHom hy₀.symm ≫ y.hom ≫ eqToHom hy₁)
    (outputSlot_scalar _)
  have := (c.obj 0).property
  change slotSupports X _ _ _ at this
  revert this
  generalize (c.obj 0).obj.2.down.1.1 = x
  revert x
  rw [ha]
  exact fun _ h => h

variable (W : Prestack k)

/-- The points over operations with scalar output: nothing but the algebra. -/
def scalarToLocalSystemPoints :
    (nerve ScalarOperation.{u + 1} : SSet.{u + 1}) ⊗ animatedAlgebras k ⟶
      (localSystemPoints X W).left :=
  (mappingFibration.ofNoSupport (scalarTuples X) (no_support_of_scalar X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)).left

/-- It lies over the tuples. -/
theorem scalarToLocalSystemPoints_hom :
    scalarToLocalSystemPoints X W ≫ (localSystemPoints X W).hom = scalarTuples X :=
  Over.w (mappingFibration.ofNoSupport (scalarTuples X) (no_support_of_scalar X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj))

/-! ### The module without labels -/

/-- The position of the module in the object without labels. -/
abbrev moduleRoot :
    Fin (HeckeActionOperad.toFinPtd.obj (moduleObject.{u + 1} 0)).card :=
  (Fin.natAdd _ (Fin.last _) : Fin (moduleObject.{u + 1} 0).positions)

/-- It is the only position. -/
theorem eq_moduleRoot
    (s : Fin (HeckeActionOperad.toFinPtd.obj (moduleObject.{u + 1} 0)).card) : s = moduleRoot.{u} :=
  Subsingleton.elim (α := Fin 1) s moduleRoot

/-- The identity operation of the module without labels. -/
abbrev moduleIdentity : HeckeOperation.{u} :=
  Operation.identity (moduleObject.{u + 1} 0) moduleRoot.{u}

/-- Its output is the module. -/
theorem outputSlot_moduleIdentity : outputSlot moduleIdentity.{u} = .module :=
  (slot_natAdd _).trans Fin.lastCases_last

/-- It has one tuple, the empty one. -/
def moduleTuple (R : CommAlgCat.{u} k) : HeckeTuple X (moduleIdentity, R) :=
  ⟨fun i => (Fin.cast (congrArg Slot.labels outputSlot_moduleIdentity) i).elim0,
    fun i => (Fin.cast (congrArg Slot.labels outputSlot_moduleIdentity) i).elim0⟩

/-- The algebras, as elements of the tuples over the module without labels. -/
def moduleTupleFunctor : CommAlgCat.{u} k ⥤ (heckeTupleFunctor X).Elements where
  obj R := ⟨(moduleIdentity, R), ⟨moduleTuple X R⟩⟩
  map f := ⟨(𝟙 _, f), congrArg ULift.up (Subtype.ext (funext fun i =>
    (Fin.cast (congrArg Slot.labels outputSlot_moduleIdentity) i).elim0))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- The tuples over the identity of the module without labels. -/
def moduleTuples : animatedAlgebras k ⟶ (heckeTuples X).left :=
  pullback.lift (lift (SSet.const (nerveEquiv.symm moduleIdentity)) (𝟙 _))
    (animatedAlgebras.reducedPiZero k ≫ nerveMap (moduleTupleFunctor X))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- These tuples have the given algebra. -/
theorem moduleTuples_toAlgebras : moduleTuples X ≫ heckeTuples.toAlgebras X = 𝟙 _ :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- A point of `X`, as a pair over the module without labels. -/
def modulePairFunctor :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⥤ (heckePairFunctor X).Elements where
  obj e := ⟨(moduleIdentity, e.1), ⟨(moduleTuple X e.1, e.2)⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Prod.ext
    (Subtype.ext (funext fun i =>
      (Fin.cast (congrArg Slot.labels outputSlot_moduleIdentity) i).elim0)) f.2)⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- Every point counts over the module. -/
theorem slotSupports_module {R : CommAlgCat.{u} k} {Y : HeckeActionOperad.{u + 1}} (s : Slot Y)
    (hs : s = .module) (x : Fin s.labels → (testScheme R ⟶ X)) (z : testScheme R ⟶ X) :
    slotSupports X s x z := by
  subst hs
  trivial

/-- A point of `X`, as one that counts over the module without labels. -/
def moduleSupportFunctor :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⥤
      (heckeSupportProperty X).FullSubcategory :=
  (heckeSupportProperty X).lift (modulePairFunctor X)
    fun _ => slotSupports_module X _ outputSlot_moduleIdentity _ _

/-- The points of the de Rham stack of `X` are supports over the module without labels. -/
def schemeDeRhamToSupport :
    (Over.map (moduleTuples X)).obj (schemeDeRham X).obj ⟶ heckeSupport X :=
  Over.homMk
    (pullback.lift (lift (SSet.const (nerveEquiv.symm moduleIdentity)) (schemeDeRham X).proj)
      ((fibreProduct _ _).ι ≫ fst _ _ ≫ nerveMap (moduleSupportFunctor X))
      (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
        congrArg (fun c => Functor.prod' _ c) z.2.symm)))
    (by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine (pullback.lift_fst _ _ _).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
        exact (comp_lift _ _ _).trans (congrArg₂ lift (SSet.comp_const _ _) (Category.comp_id _))
          |>.symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
        exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
          congrArg (fun c => c ⋙ moduleTupleFunctor X) z.2))

/-- Over the identity of the module without labels tuples are unique. -/
theorem subsingleton_moduleTuple {p : HeckeOperationWithAlgebra k} (h : p.1 = moduleIdentity) :
    Subsingleton ((heckeTupleFunctor X).obj p) := by
  obtain ⟨ρ, R⟩ := p
  subst h
  exact ⟨fun _ _ => congrArg ULift.up (Subtype.ext (funext fun j =>
    (Fin.cast (congrArg Slot.labels outputSlot_moduleIdentity) j).elim0))⟩

/-- The points over the identity of the module without labels. -/
abbrev identityPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm moduleIdentity) : Δ[0] ⟶ nerve HeckeOperation.{u})
    (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W)

/-- Such a point as a point of the spectral spaces. -/
abbrev identityPoints.toPoints : identityPoints X W ⟶ (localSystemPoints X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- Its tuple is the empty one over its algebra. -/
theorem identityPoints.toPoints_hom :
    identityPoints.toPoints X W ≫ (localSystemPoints X W).hom =
      (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W) ≫ moduleTuples X := by
  have hop : identityPoints.toPoints X W ≫ localSystemPoints.toOperation X W =
      SSet.const (nerveEquiv.symm moduleIdentity) :=
    (Category.assoc _ _ _).trans (pullback.condition.symm.trans (SSet.comp_const _ _))
  have h₁ : (identityPoints.toPoints X W ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom =
      lift (SSet.const (nerveEquiv.symm moduleIdentity))
        (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (hop.trans (lift_fst _ _).symm)))
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (lift_snd _ _).symm))
  have h₂ : ((identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W) ≫ moduleTuples X) ≫
      (heckeTuples X).hom = lift (SSet.const (nerveEquiv.symm moduleIdentity))
        (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((comp_lift _ _ _).trans (congrArg₂ lift (SSet.comp_const _ _) (Category.comp_id _))))
  refine pullback.hom_ext (h₁.trans h₂.symm) (nerveElements_hom_ext ?_ fun d s i => ?_)
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ reducedHeckeChains)
        (h₁.trans h₂.symm))))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)).symm
  · refine subsingleton_moduleTuple X ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ reducedHeckeChains) h₁))) :
        ((identityPoints.toPoints X W ≫ (localSystemPoints X W).hom) ≫ pullback.snd _ _) ≫
          nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) = _) d) s
    exact congrArg
      (fun c : ComposableArrows (HeckeOperationWithAlgebra k) d.unop.len => (c.obj i).1) e

/-- **Spectral points on the whole curve, as local systems.**  Over the identity of the module
without labels a point of the spectral spaces of Hecke actions is a map to `W` from the whole de
Rham stack of `X`, and it becomes the point of the prestack of local systems with the same map.
`X` is any scheme over any field `k`; in the source it is a smooth and complete curve over an
algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.34
Convention: auxiliary, the identity on the maps S × X_dr → Y that are the S-points of Maps(X_dr, Y), for Y = W any prestack; the library has these maps twice, in `localSystems` and over the identity of the module without labels among the operations of Hecke actions, and this map takes the one form to the other. -/
def identityPointsToLocalSystems : identityPoints X W ⟶ (localSystems X W).points :=
  pullback.lift (identityPoints.toPoints X W)
      (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W)
      (identityPoints.toPoints_hom X W) ≫
    (mappingFibration.comap (moduleTuples X) (schemeDeRhamToSupport X)
      ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)).left ≫
    (mappingFibration.postcomp (schemeDeRham X).obj
      (Over.homMk (pullback.fst _ _ ≫ pullback.fst _ _) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (moduleTuples_toAlgebras X)).trans
          (Category.comp_id _))))).left

/-- It keeps the algebra. -/
theorem identityPointsToLocalSystems_proj :
    identityPointsToLocalSystems X W ≫ (localSystems X W).proj =
      identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun f => _ ≫ _ ≫ f) (Over.w (mappingFibration.postcomp _ _))).trans ?_
  refine (congrArg (_ ≫ ·) (Over.w (mappingFibration.comap _ _ _))).trans ?_
  exact pullback.lift_snd _ _ _

/-- The dg algebra of a point over the identity. -/
abbrev identityPoints.toDGAlgebra : identityPoints X W ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The dg algebra of a point over the identity presents its algebra. -/
theorem identityPoints.toPoints_toAlgebras :
    identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W =
      identityPoints.toDGAlgebra X W ≫ toAnimated k :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.condition
    (f := localSystemPoints.toAlgebras X W) (g := toAnimated k))).trans (Category.assoc _ _ _).symm)

/-- The points of the prestack of local systems with their dg algebras are dg points. -/
theorem range_identityPoints_le :
    SSet.Subcomplex.range (lift (identityPointsToLocalSystems X W)
      (identityPoints.toDGAlgebra X W)) ≤ Prestack.dgPoints (localSystems X W) := by
  rintro d _ ⟨x, rfl⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((identityPointsToLocalSystems_proj X W).trans (identityPoints.toPoints_toAlgebras X W)) d) x
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
  change (localSystems X W).proj.app d ((identityPointsToLocalSystems X W).app d x) =
    (toAnimated k).app d ((identityPoints.toDGAlgebra X W).app d x)
  exact e

/-- Such a point as a dg point of the prestack of local systems. -/
def identityPointsToDgPoints : identityPoints X W ⟶ Prestack.dgPoints (localSystems X W) :=
  SSet.Subcomplex.lift (lift (identityPointsToLocalSystems X W) (identityPoints.toDGAlgebra X W))
    (range_identityPoints_le X W)

/-- It keeps the dg algebra. -/
theorem identityPointsToDgPoints_algebra :
    identityPointsToDgPoints X W ≫ Prestack.dgPoints.algebra (localSystems X W) =
      identityPoints.toDGAlgebra X W :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

end LanglandsStatement

end
