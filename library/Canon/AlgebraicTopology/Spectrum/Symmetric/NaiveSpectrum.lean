import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov
import Canon.AlgebraicTopology.Spectrum.GammaSpace


open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Topology OnePoint
open FinBasedSet

noncomputable section

universe w v v' u u'

structure TopSpectrum where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  cg : ∀ n, CompactlyGeneratedSpace (X n)
  wh : ∀ n, WeakHausdorffSpace.{u} (X n)
  base : ∀ n, X n
  σ : ∀ n, sphere 1 → X n → X (n + 1)
  kcont_σ : ∀ n, KContinuous.{u} fun p : sphere 1 × X n => σ n p.1 p.2
  σ_infty : ∀ n x, σ n ∞ x = base (n + 1)
  σ_base : ∀ n t, σ n t (base n) = base (n + 1)

namespace TopSpectrum

attribute [instance] top

@[ext]
structure Hom (X Y : TopSpectrum.{u}) where
  app : ∀ n, C(X.X n, Y.X n)
  base : ∀ n, app n (X.base n) = Y.base n
  σ : ∀ n t x, app (n + 1) (X.σ n t x) = Y.σ n t (app n x)

instance instCategory : Category TopSpectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨fun n => (g.app n).comp (f.app n),
    fun n => (congrArg (g.app n) (f.base n)).trans (g.base n),
    fun n t x => (congrArg (g.app (n + 1)) (f.σ n t x)).trans (g.σ n t _)⟩

def homotopyLevels (X : TopSpectrum.{u}) (k : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  SymmetricSpectrum.naiveLevelsOf X.base (fun n x t => X.σ n t x)
    (fun n _ f => X.kcont_σ n ((ContinuousMap.prodSwap).comp f)) X.σ_base X.σ_infty k

def homotopyGroup (X : TopSpectrum.{u}) (k : ℤ) : AddCommGrpCat.{u} :=
  colimit (X.homotopyLevels k)

variable {X Y : TopSpectrum.{u}}

def levelHomotopyMap (f : X ⟶ Y) (d n : ℕ) :
    HomotopyGroup (Fin d) (X.X n) (X.base n) → HomotopyGroup (Fin d) (Y.X n) (Y.base n) :=
  Quotient.map (fun p => ⟨(Hom.app f n).comp p.1,
      fun t ht => (congrArg (Hom.app f n) (p.2 t ht)).trans (Hom.base f n)⟩)
    fun _ _ h => h.map fun H => H.compContinuousMap (Hom.app f n)

def levelHomotopyHom (f : X ⟶ Y) (d n : ℕ) : HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n) →*
    HomotopyGroup (Fin (d + 2)) (Y.X n) (Y.base n) where
  toFun := levelHomotopyMap f (d + 2) n
  map_one' := congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => Hom.base f n)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q => (congrArg (levelHomotopyMap f _ n)
    (HomotopyGroup.mul_spec (i := 0))).trans <| (congrArg (Quotient.mk _) (GenLoop.ext _ _
      fun y => by
        simp only [GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        split_ifs <;> rfl)).trans (HomotopyGroup.mul_spec (i := 0)).symm

def homotopyLevelsMap (f : X ⟶ Y) (k : ℤ) : X.homotopyLevels k ⟶ Y.homotopyLevels k :=
  NatTrans.ofSequence (fun j => AddCommGrpCat.ofHom
      (levelHomotopyHom f (k.toNat + j) ((-k).toNat + j + 2)).toAdditive)
    fun j => by
      ext x
      induction x using Quotient.inductionOn with
      | h p =>
        simp only [homotopyLevels, SymmetricSpectrum.naiveLevelsOf,
          Functor.ofSequence_map_homOfLE_succ]
        exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => Hom.σ f _ _ _)

def homotopyGroupFunctor (k : ℤ) : TopSpectrum.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.homotopyGroup k
  map f := colimMap (homotopyLevelsMap f k)
  map_id X := by
    change colimMap _ = 𝟙 (colimit _)
    refine colimit.hom_ext fun j => ?_
    rw [ι_colimMap, Category.comp_id]
    convert Category.id_comp _
    ext x
    induction x using Quotient.inductionOn with
    | h p => rfl
  map_comp f g := by
    change colimMap _ = colimMap _ ≫ colimMap _
    refine colimit.hom_ext fun j => ?_
    rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap, ← Category.assoc]
    congr 1
    ext x
    induction x using Quotient.inductionOn with
    | h p => rfl

end TopSpectrum

structure SSet.Spectrum.Realization (Y : SSet.Spectrum.{u}) where
  spectrum : TopSpectrum.{u}
  levelHomeo (n : ℕ) : |Y.X n| ≃ₜ spectrum.X n
  levelHomeo_base (n : ℕ) :
    levelHomeo n ((SSet.toTop.map (toUnit Δ[0] ≫ Y.base n)).hom default) = spectrum.base n
  levelHomeo_σ (n : ℕ) (p : |Y.X n ⊗ Δ[1]|) :
    levelHomeo (n + 1) ((SSet.toTop.map (Y.σ n)).hom p) =
      spectrum.σ n (OnePoint.circleToSphere
          (SimplexCategory.toTopHomeo (SimplexCategory.mk 1) ((SSet.toTop.map (snd _ _)).hom p)))
        (levelHomeo n ((SSet.toTop.map (fst _ _)).hom p))

def SSet.Spectrum.Realization.homotopyGroup {Y : SSet.Spectrum.{u}} (R : Y.Realization) (k : ℤ) :
    AddCommGrpCat.{u} :=
  R.spectrum.homotopyGroup k

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (π : ℤ → C ⥤ AddCommGrpCat.{w})

def IsConnectiveCover (n : ℤ) {X' X : C} (q : X' ⟶ X) : Prop :=
  (∀ k < n, IsZero ((π k).obj X')) ∧
    ∀ Y : C, (∀ k < n, IsZero ((π k).obj Y)) → Function.Bijective fun g : Y ⟶ X' => g ≫ q

end CategoryTheory

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {D : Type u'} [Category.{v'} D]
  (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

abbrev IsConnectiveCover (n : ℤ) {X' X : D} (q : X' ⟶ X) : Prop :=
  CategoryTheory.IsConnectiveCover (fun k => S.trueHomotopyLift L k) n q

end SymmetricSpectrum.HomotopySetting

abbrev ReducedGammaObject (V : Type u') [Category.{v} V] :=
  ObjectProperty.FullSubcategory fun X : FinBasedSet ⥤ V => Nonempty (IsTerminal (X.obj (plus 0)))

abbrev SSet.GammaSpace := ReducedGammaObject SSet.{u}

abbrev CGWHTop.GammaSpace := ReducedGammaObject CGWHTop.{u, u}
