import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.InfinityCat.RelativeLocalization.Opfibration
import Canon.Lemmas.InfinityCat.RelativeLocalization.TransportsAlong
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Semifree modules over varying algebras form an opfibration

The pairs of a semifree algebra and a semifree module lie over the semifree algebras, and the maps
to the base changes are cocartesian.  Base change keeps quasi-isomorphisms of semifree modules, and
the pairs over one algebra are its semifree modules.

## Main definitions and results

* `DerivedGeometry.SemifreePair.toAlgebra k`, with `isStronglyCocartesian_toBaseChange`;
* `DerivedGeometry.SemifreePair.verticalQuasiIso k`, with `isStableVertical_verticalQuasiIso`;
* `DerivedGeometry.SemifreePair.toFiber R`: the modules over an algebra as a fibre.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.RelativeLocalization

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

variable (k) in
/-- The semifree algebra of a pair. -/
noncomputable abbrev toAlgebra : SemifreePair k ⥤ SemifreeAlgebraMaps k :=
  toTuples k ⋙ SemifreeTuples.toAlgebra k

variable {X Y Z : SemifreePair k} {R S : SemifreeAlgebraMaps k}

/-- A map over a map of algebras has it as its map of algebras. -/
theorem algHom_eq_of_isHomLift {φ : (toAlgebra k).obj X ⟶ (toAlgebra k).obj Y} {f : X ⟶ Y}
    (h : (toAlgebra k).IsHomLift φ f) : DGModuleOver.Hom.algHom f = φ.hom.hom :=
  congrArg (fun m => m.hom.hom) (IsHomLift.eq_of_isHomLift (toAlgebra k) φ f).symm

/-- The maps to base changes are strongly cocartesian. -/
theorem isStronglyCocartesian_toBaseChange (φ : R ⟶ S) (M : SemifreeModule R.1.obj) :
    (toAlgebra k).IsStronglyCocartesian φ (toBaseChange φ.hom M) where
  toIsHomLift := IsHomLift.map (toAlgebra k) (toBaseChange φ.hom M)
  universal_property' {Z} g f hf := by
    have hfa : DGModuleOver.Hom.algHom f = φ.hom.hom ≫ g.hom.hom :=
      algHom_eq_of_isHomLift hf
    obtain ⟨χ, m⟩ := f
    obtain rfl : χ = φ.hom.hom ≫ g.hom.hom := hfa
    let m' : M.toDGModule ⟶ (Z.module.toDGModule.restrictScalars g.hom.hom).restrictScalars
      φ.hom.hom := m
    let l : (⟨S, M.baseChange φ.hom.hom⟩ : SemifreePair k) ⟶ Z :=
      ⟨g.hom.hom, DGModule.baseChangeLift φ.hom.hom m'⟩
    refine ⟨l, ⟨IsHomLift.map (toAlgebra k) l, ?_⟩, fun l' h => ?_⟩
    · exact DGModuleOver.hom_ext rfl fun x => congrArg (fun e => e.toLinearMap x)
        (DGModule.toBaseChangeHom_baseChangeLift φ.hom.hom m')
    · have hla : DGModuleOver.Hom.algHom l' = g.hom.hom := algHom_eq_of_isHomLift h.1
      obtain ⟨χ, m₁⟩ := l'
      obtain rfl : χ = g.hom.hom := hla
      have e : m₁ = DGModule.baseChangeLift φ.hom.hom m' :=
        (M.baseChange φ.hom.hom).hom_ext fun i =>
          ((congrArg m₁.toLinearMap (M.toBaseChange_gen φ.hom.hom i).symm).trans
            (congrArg (fun e : (⟨R, M⟩ : SemifreePair k) ⟶ Z =>
              DGModuleOver.Hom.apply e (M.gen i).val) h.2)).trans
                (DGModule.baseChangeLift_gen φ.hom.hom m' i).symm
      exact DGModuleOver.hom_ext rfl fun x => congrArg (fun n => n.toLinearMap x) e

/-- Every map of algebras has a strongly cocartesian lift. -/
theorem exists_isStronglyCocartesian (X : SemifreePair k) (φ : (toAlgebra k).obj X ⟶ S) :
    ∃ (Y : SemifreePair k) (f : X ⟶ Y), (toAlgebra k).IsStronglyCocartesian φ f :=
  ⟨_, _, isStronglyCocartesian_toBaseChange φ X.module⟩

/-- A map over the identity of an algebra is one of modules. -/
theorem exists_ofHom_eq {M N : SemifreeModule R.1.obj} {f : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, N⟩}
    (hf : (toAlgebra k).IsHomLift (𝟙 R) f) :
    ∃ g : M.toDGModule ⟶ N.toDGModule, ofHom g = f := by
  have h : DGModuleOver.Hom.algHom f = 𝟙 R.1.obj := algHom_eq_of_isHomLift hf
  obtain ⟨χ, m⟩ := f
  obtain rfl : χ = 𝟙 R.1.obj := h
  exact ⟨{ toLinearMap := { toFun := m.toLinearMap
                            map_add' := m.toLinearMap.map_add
                            map_smul' := m.toLinearMap.map_smul }
           map_mem := m.map_mem
           map_d := m.map_d }, rfl⟩

variable (k) in
/-- The quasi-isomorphisms of modules over one algebra. -/
def verticalQuasiIso : MorphismProperty (SemifreePair k) := fun X _ f =>
  (toAlgebra k).IsHomLift (𝟙 ((toAlgebra k).obj X)) f ∧
    DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)

theorem verticalQuasiIso_of_isIso (f : X ⟶ Y) [IsIso f]
    (h : (toAlgebra k).IsHomLift (𝟙 ((toAlgebra k).obj X)) f) : verticalQuasiIso k f := by
  have h₁ : ∀ x, DGModuleOver.Hom.apply (inv f) (DGModuleOver.Hom.apply f x) = x := fun x =>
    congrArg (fun g : X ⟶ X => DGModuleOver.Hom.apply g x) (IsIso.hom_inv_id f)
  have h₂ : ∀ y, DGModuleOver.Hom.apply f (DGModuleOver.Hom.apply (inv f) y) = y := fun y =>
    congrArg (fun g : Y ⟶ Y => DGModuleOver.Hom.apply g y) (IsIso.inv_hom_id f)
  exact ⟨h, DGModule.quasiIsomorphisms_of_bijective
    ⟨fun x y e => (h₁ x).symm.trans ((congrArg (DGModuleOver.Hom.apply (inv f)) e).trans (h₁ y)),
      fun y => ⟨_, h₂ y⟩⟩
    fun n y hy => ⟨_, DGModuleOver.Hom.apply_mem (inv f) hy, h₂ y⟩⟩

theorem verticalQuasiIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : verticalQuasiIso k f)
    (hg : verticalQuasiIso k g) : verticalQuasiIso k (f ≫ g) := by
  have h := hf.1
  have e : (toAlgebra k).obj Y = (toAlgebra k).obj X := IsHomLift.codomain_eq _ (𝟙 _) f
  have : (toAlgebra k).IsHomLift (𝟙 ((toAlgebra k).obj X)) g := e ▸ hg.1
  exact ⟨inferInstance, (DGModule.quasiIsomorphisms X.alg.1.obj).comp_mem
    (DGModuleOver.Hom.map f) (DGModule.restrictHom _ (DGModuleOver.Hom.map g)) hf.2 hg.2⟩

variable (k) in
/-- **Base change keeps the quasi-isomorphisms of semifree modules.** -/
theorem isStableVertical_verticalQuasiIso :
    IsStableVertical (toAlgebra k) (verticalQuasiIso k) where
  vertical _ _ _ h := h.1
  iso _ _ f _ h := verticalQuasiIso_of_isIso f h
  comp _ _ _ f g hf hg := verticalQuasiIso_comp f g hf hg
  transport := by
    intro a a' b b' R S φ ψ ψ' w w' hψ hψ' hw' e hw
    refine transportsAlong_of_lifts (fun _ _ _ h => h.1) (fun _ _ f _ h =>
      verticalQuasiIso_of_isIso f h) (fun _ _ _ f g hf hg => verticalQuasiIso_comp f g hf hg)
      (fun X Y f => DGModule.quasiIsomorphisms Y.alg.1.obj
        (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
      (fun a h => ?_) ?_ ψ ψ' w w' hψ hψ' hw' e hw
    · subst h
      refine ⟨_, _, ?_, isStronglyCocartesian_toBaseChange φ a.module⟩
      have h : DGModule.baseChangeLift φ.hom.hom (DGModule.toBaseChangeHom φ.hom.hom a.module) =
          𝟙 (a.module.baseChange φ.hom.hom).toDGModule :=
        (a.module.baseChange φ.hom.hom).hom_ext fun i =>
          (DGModule.baseChangeLift_gen φ.hom.hom _ i).trans (a.module.toBaseChange_gen φ.hom.hom i)
      exact cast (congrArg (fun f => DGModule.quasiIsomorphisms S.1.obj f) h.symm)
        (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id
          fun _ y hy => ⟨y, hy, rfl⟩)
    · clear * -
      rintro ⟨R₀, M⟩ ⟨S₀, M'⟩ ⟨R₁, N⟩ ⟨S₁, N'⟩ ψ ψ' w w' h h' hψ hψ' hw' e hw
      obtain rfl : R₀ = R := IsHomLift.domain_eq (toAlgebra k) φ ψ
      obtain rfl : R₁ = R₀ := IsHomLift.domain_eq (toAlgebra k) φ ψ'
      obtain rfl : S₀ = S := IsHomLift.codomain_eq (toAlgebra k) φ ψ
      obtain rfl : S₁ = S₀ := IsHomLift.codomain_eq (toAlgebra k) φ ψ'
      obtain ⟨g, rfl⟩ := exists_ofHom_eq hw.1
      obtain ⟨g', rfl⟩ := exists_ofHom_eq hw'
      have h₁ : DGModuleOver.Hom.algHom ψ = φ.hom.hom := algHom_eq_of_isHomLift hψ.toIsHomLift
      have h₂ : DGModuleOver.Hom.algHom ψ' = φ.hom.hom := algHom_eq_of_isHomLift hψ'.toIsHomLift
      obtain ⟨χ, m⟩ := ψ
      obtain ⟨χ', m'⟩ := ψ'
      obtain rfl : χ = φ.hom.hom := h₁
      obtain rfl : χ' = φ.hom.hom := h₂
      refine ⟨hw', (DGModule.quasiIsomorphisms S₁.1.obj).of_precomp
        (DGModule.baseChangeLift φ.hom.hom m) g' h ?_⟩
      rw [← DGModule.baseChangeLift_naturality φ.hom.hom g g' m m' (DGModule.hom_ext fun x =>
        (congrArg (fun q : (⟨R₁, M⟩ : SemifreePair k) ⟶ ⟨S₁, N'⟩ => DGModuleOver.Hom.apply q x)
          e).symm)]
      exact (DGModule.quasiIsomorphisms S₁.1.obj).comp_mem _ _
        (SemifreeModule.quasiIsomorphisms_baseChangeHom g φ.hom.hom hw.2) h'

/-- Semifree modules over an algebra, as the pairs over it. -/
noncomputable def toFiber (R : SemifreeAlgebraMaps k) :
    SemifreeModuleCat R.1.obj ⥤ (toAlgebra k).Fiber R where
  obj M := ⟨⟨R, M⟩, rfl⟩
  map {M N} g := ⟨ofHom (R := R) (M := M) (N := N) g.hom, IsHomLift.map (toAlgebra k) (ofHom _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : SemifreeAlgebraMaps k) : (toFiber R).IsEquivalence where
  faithful := ⟨fun {M N f g} h => InducedCategory.hom_ext (DGModule.hom_ext fun x =>
    congrArg (fun h : (toFiber R).obj M ⟶ (toFiber R).obj N => DGModuleOver.Hom.apply h.1 x) h)⟩
  full := ⟨fun {M N} f => by
    obtain ⟨g, hg⟩ := exists_ofHom_eq f.2
    exact ⟨InducedCategory.homMk g, Subtype.ext hg⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨_, M⟩, rfl⟩
    exact ⟨M, ⟨Iso.refl _⟩⟩⟩

end DerivedGeometry.SemifreePair
