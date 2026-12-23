import Canon.Lemmas.Algebra.Homology.ExtNaturality
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.InterFunctor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseFlatComplexes
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientFree
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Free modules on one open

The module with one free generator on the open `u` is projective.  Inside `u` it is a twisted
structure sheaf, so that its direct image `U ↦ M (U ∩ u)` is quasi-coherent.

## Main definitions and results

* `FurtherTheory.corepDesc`: maps from the free module on one generator.
* `FurtherTheory.isFreeOn`: finite sums of such modules for one open.
* `FurtherTheory.ext_eq_zero_of_isIso_map`: a criterion for extensions to vanish.
-/

universe w v u

open CategoryTheory Limits Abelian AlgebraicGeometry GradedRingDiagram Linear.RightModule ZeroObject

noncomputable section

namespace FurtherTheory

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Composing with an isomorphism does not kill an extension. -/
theorem ext_eq_zero_of_comp_isIso {L N N' : C} {n : ℕ} (e : Ext L N n) (f : N ⟶ N') [IsIso f]
    (h : e.comp (Ext.mk₀ f) (add_zero n) = 0) : e = 0 := by
  have := congrArg (fun z => z.comp (Ext.mk₀ (inv f)) (add_zero n)) h
  simpa using this

/-- The same on the other side. -/
theorem ext_eq_zero_of_isIso_comp {L L' N : C} {n : ℕ} (e : Ext L N n) (f : L' ⟶ L) [IsIso f]
    (h : (Ext.mk₀ f).comp e (zero_add n) = 0) : e = 0 := by
  have := congrArg (fun z => (Ext.mk₀ (inv f)).comp z (zero_add n)) h
  simpa using this

variable [EnoughProjectives C] (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] (η : 𝟭 C ⟶ T)

include η in
/-- Let `T` be an exact functor with a map from the identity.  Extensions of positive degree vanish
if `T` does not change the second object and makes a projective object of the first. -/
theorem ext_eq_zero_of_isIso_map {Q L N : C} [Projective Q] (γ : Q ⟶ L) [IsIso (T.map γ)]
    [IsIso (η.app N)] {n : ℕ} (e : Ext L N (n + 1)) : e = 0 := by
  have h1 : e.mapExactFunctor T = 0 := ext_eq_zero_of_isIso_comp _ (T.map γ) <| by
    rw [← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp,
      ((Ext.mk₀ γ).comp e (zero_add (n + 1))).eq_zero_of_projective, Ext.mapExactFunctor_zero]
  refine ext_eq_zero_of_comp_isIso e (η.app N) ?_
  have h2 := Ext.mapExactFunctor_natTrans η e
  rw [h1, Ext.comp_zero, Ext.mapExactFunctor_id] at h2
  exact h2

end General

section Corep

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

/-- The map from the free module on one generator that sends the generator to `x`. -/
def corepDesc (M : Linear.RightModule k C) {A : C} (x : M.obj.obj A) : corep k A ⟶ M :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (actLin M A B ∘ₗ TensorProduct.mk k (M.obj.obj A) (A ⟶ B) x)
      naturality := fun B _ f => ModuleCat.hom_ext <| LinearMap.ext fun (h : A ⟶ B) =>
        ConcreteCategory.congr_hom (M.obj.map_comp h f) x }

theorem corepDesc_app (M : Linear.RightModule k C) {A : C} (x : M.obj.obj A) {B : C} (h : A ⟶ B) :
    (corepDesc M x).hom.app B h = M.obj.map h x := rfl

instance (A : C) : Projective (corep k A) where
  factors {E F} f e he := by
    have hsurj : Function.Surjective (e.hom.app A) := by
      have h : Epi ((Linear.IsLinearCopresheaf k C).ι.map e) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 h A)
    obtain ⟨y, hy⟩ := hsurj (f.hom.app A (𝟙 A))
    refine ⟨corepDesc E y, ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
      ModuleCat.hom_ext <| LinearMap.ext fun (h : A ⟶ B) => ?_⟩
    refine (ConcreteCategory.congr_hom (e.hom.naturality h) y).trans
      ((congrArg (F.obj.map h) hy).trans ?_)
    refine (ConcreteCategory.congr_hom (f.hom.naturality h) (𝟙 A)).symm.trans ?_
    exact congrArg (f.hom.app B) (Category.id_comp h)

end Corep

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

theorem corepDesc_one (M : X.Modules) {A : X.Site} (x : M.obj.obj A) :
    (corepDesc M x).hom.app A (𝟙 A) = x :=
  ConcreteCategory.congr_hom (M.obj.map_id A) x

/-- Maps from the free module on one generator are sections. -/
theorem corepDesc_section {M : X.Modules} {A : X.Site} (f : corep ℂ A ⟶ M) :
    corepDesc M (f.hom.app A (𝟙 A)) = f :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun (h : A ⟶ B) =>
      (ConcreteCategory.congr_hom (f.hom.naturality h) (𝟙 A)).symm.trans
        (congrArg (f.hom.app B) (Category.id_comp h))

/-- **Twisted structure sheaves** are coherent and free on one generator of any weight. -/
theorem exists_isCoherent_generator [IsNoetherianFlat X] (u : P) (d : ℤ) :
    ∃ (C : X.Modules) (x : C.obj.obj (⟨u, d⟩ : X.Site)), IsCoherent C ∧ ∀ A : X.Site, u ≤ A.pos →
      Function.Bijective fun f : (⟨u, d⟩ : X.Site) ⟶ A => C.obj.map f x := by
  let S : X.Subquotient PUnit := (fun _ => d, (Subquotient.unit X).2)
  have h1 (U : P) : (1 : X.ring U) ∈ X.piece U (d - d) := by
    rw [sub_self]
    exact one_mem_piece U
  have hS : S.IsFreeOn u d 1 1 :=
    ⟨Submodule.mem_top, fun _ => h1 u, fun _ => h1 u, by simp [dotProduct], fun V h =>
      ⟨fun y _ => (Submodule.mem_bot _).2 (funext fun p => by simp [dotProduct]), fun y hy => by
        rw [(Submodule.mem_bot _).1 hy, dotProduct_zero]⟩⟩
  have hS' : S.IsQuasicoherent :=
    { num := fun {U V} h v _ => by
        rw [show v = v PUnit.unit • (X.res h ∘ fun _ : PUnit => (1 : X.ring U)) from
          funext fun i => by simp]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, ⟨Submodule.mem_top, d, fun _ => h1 U⟩, rfl⟩)
      den := fun {U V} h v hv => by
        rw [show v = 0 from (Submodule.mem_bot _).1 hv]
        exact zero_mem _ }
  obtain ⟨x, hx⟩ := hS.exists_generator
  exact ⟨S.toModule, x, Subquotient.isCoherent_toModule hS', hx⟩

variable [HasIntersections P]

/-- The direct image of the free module on one generator is that of a twisted structure sheaf. -/
theorem isIso_map_corepDesc {C : X.Modules} {u : P} {d : ℤ} (x : C.obj.obj (⟨u, d⟩ : X.Site))
    (hx : ∀ A : X.Site, u ≤ A.pos →
      Function.Bijective fun f : (⟨u, d⟩ : X.Site) ⟶ A => C.obj.map f x) :
    IsIso ((interFunctor X u).map (corepDesc C x)) :=
  isIso_of_isIso_app _ fun A =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hx _ (le_inter_right A.pos u))

variable (X) in
/-- Projective modules with a quasi-coherent direct image from `u`, finite on `u`. -/
def isFreeOn (u : P) : ObjectProperty X.Modules := fun B =>
  Projective B ∧ isQuasiCoherent X ((interFunctor X u).obj B) ∧
    Module.Finite (X.ring u) ((totFunctor u).obj ((interFunctor X u).obj B))

theorem isFreeOn_corep [IsNoetherianFlat X] (u : P) (d : ℤ) :
    isFreeOn X u (corep ℂ (⟨u, d⟩ : X.Site)) := by
  obtain ⟨C, x, hC, hx⟩ := exists_isCoherent_generator (X := X) u d
  have := isIso_map_corepDesc x hx
  let e := asIso ((interFunctor X u).map (corepDesc C x))
  refine ⟨inferInstance, (isQuasiCoherent X).prop_of_iso e.symm
    (isQuasiCoherent_interFunctor (isQuasiCoherent_of_isCoherent hC) u), ?_⟩
  have : Module.Finite (X.ring u) (Tot ((𝟭 X.Modules).obj C) u) := hC.finite_tot u
  have : Module.Finite (X.ring u) ((totFunctor u).obj ((interFunctor X u).obj C)) :=
    Module.Finite.of_surjective (totMap u ((interUnit X u).app C))
      (bijective_totMap_interUnit C le_rfl).2
  exact Module.Finite.equiv ((totFunctor u).mapIso e.symm).toLinearEquiv

instance (u : P) : (isFreeOn X u).ContainsZero :=
  ⟨0, isZero_zero _, inferInstance, (isQuasiCoherent X).prop_of_isZero
    ((interFunctor X u).map_isZero (isZero_zero _)), by
      have := ModuleCat.subsingleton_of_isZero
        ((totFunctor u).map_isZero ((interFunctor X u).map_isZero (isZero_zero X.Modules)))
      infer_instance⟩

instance (u : P) : (isFreeOn X u).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨h₁, h₂, h₃⟩ => ⟨Projective.of_iso e h₁,
    (isQuasiCoherent X).prop_of_iso ((interFunctor X u).mapIso e) h₂, have := h₃
    Module.Finite.equiv ((totFunctor u).mapIso ((interFunctor X u).mapIso e)).toLinearEquiv⟩⟩

instance (u : P) : (isFreeOn X u).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_biprod _ fun B B' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩ => by
    have : PreservesBinaryBiproduct B B' (interFunctor X u) :=
      preservesBinaryBiproduct_of_preservesBiproduct _ _ _
    have : PreservesBinaryBiproduct ((interFunctor X u).obj B) ((interFunctor X u).obj B')
        (totFunctor u) := preservesBinaryBiproduct_of_preservesBiproduct _ _ _
    let e := (interFunctor X u).mapBiprod B B'
    refine ⟨inferInstance, (isQuasiCoherent X).prop_of_iso e.symm
      ((isQuasiCoherent X).prop_biprod h₂ h₂'), ?_⟩
    have := Module.Finite.prod (R := X.ring u) (M := (totFunctor u).obj ((interFunctor X u).obj B))
      (N := (totFunctor u).obj ((interFunctor X u).obj B'))
    exact Module.Finite.equiv ((totFunctor u).mapIso e ≪≫ (totFunctor u).mapBiprod _ _ ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

/-- **Finitely many sections on an open** are the images of sections of a free module. -/
theorem exists_isFreeOn [IsNoetherianFlat X] {F : X.Modules} {u : P} {J : Type} [Finite J]
    (d : J → ℤ) (y : ∀ j, F.obj.obj (⟨u, d j⟩ : X.Site)) :
    ∃ (B : X.Modules) (π : B ⟶ F) (b : ∀ j, B.obj.obj (⟨u, d j⟩ : X.Site)), isFreeOn X u B ∧
      ∀ j, π.hom.app _ (b j) = y j := by
  have := Abelian.hasFiniteBiproducts (C := X.Modules)
  let C (j : J) : X.Modules := corep ℂ (⟨u, d j⟩ : X.Site)
  let π : biproduct C ⟶ F := biproduct.desc fun j => corepDesc F (y j)
  refine ⟨biproduct C, π, fun j => (biproduct.ι C j).hom.app _ (𝟙 (⟨u, d j⟩ : X.Site)),
    (isFreeOn X u).prop_of_isLimit_fan (biproduct.isLimit C) fun j => isFreeOn_corep u (d j),
    fun j => ?_⟩
  have h : biproduct.ι C j ≫ π = corepDesc F (y j) := biproduct.ι_desc _ j
  exact (congrArg (fun φ : C j ⟶ F => φ.hom.app _ (𝟙 (⟨u, d j⟩ : X.Site))) h).trans
    (ConcreteCategory.congr_hom (F.obj.map_id _) (y j))

end FurtherTheory

end
