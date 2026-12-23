import Canon.AlgebraicTopology.Quasicategory.Recollement
import Canon.AlgebraicTopology.FactorizationHomology.OpenCover
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.UpperLowerSetTopology


universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Topology

noncomputable section

namespace SSet

abbrev correspondenceFiber {M : SSet.{u}} (p : M ⟶ Δ[1]) (i : Fin 2) : SSet.{u} :=
  (fullSubcomplex M fun x => stdSimplex.obj₀Equiv (p.app _ x) = i : M.Subcomplex)

structure LeftExactCorrespondence {M : SSet.{u}} [M.Quasicategory] (p : M ⟶ Δ[1]) where
  hasFiniteLimits₀ : HasFiniteColimits (correspondenceFiber p 0).op
  hasFiniteLimits₁ : HasFiniteColimits (correspondenceFiber p 1).op
  isCartesianFibration (e : Δ[1] _⦋1⦌) (y : M _⦋0⦌) : p.app _ y = Δ[1].δ 0 e →
    ∃ f : M _⦋1⦌, p.app _ f = e ∧ M.δ 0 f = y ∧ IsCartesianEdge p f
  functor : correspondenceFiber p 1 ⟶ correspondenceFiber p 0
  transport : correspondenceFiber p 1 ⊗ Δ[1] ⟶ M
  transport_zero : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport =
    functor ≫ Subcomplex.ι _
  transport_one : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport = Subcomplex.ι _
  transport_over : transport ≫ p = snd _ _
  isCartesianEdge_transport (y : (correspondenceFiber p 1) _⦋0⦌) :
    IsCartesianEdge p (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ transport))
  isLeftExact : IsLeftExact functor

end SSet

namespace TopologicalSpace

variable (X : Type u) [TopologicalSpace X]

abbrev OpenFσ.weightSubcomplex (R : Set (OpenFσ X)) (V : OpenFσ X) :
    (nerve (OpenFσ X)).Subcomplex :=
  SSet.fullSubcomplex _ fun w => nerveEquiv w ∈ R ∧ V ≤ nerveEquiv w

def OpenFσ.sieveWeight (R : Set (OpenFσ X)) : (OpenFσ X)ᵒᵖ ⥤ SSet.{u} where
  obj V := weightSubcomplex X R V.unop
  map {V W} h := SSet.Subcomplex.homOfLE (S₁ := weightSubcomplex X R V.unop)
    (S₂ := weightSubcomplex X R W.unop)
    fun _ _ hσ g => ⟨(hσ g).1, (leOfHom h.unop).trans (hσ g).2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X} in
def OpenFσ.descentMap (F : (OpenFσ X)ᵒᵖ ⥤ SSet.{u}) {R R' : Set (OpenFσ X)} (h : R ⊆ R') :
    Enriched.FunctorCategory.enrichedHom SSet.{u} (sieveWeight X R') F ⟶
      Enriched.FunctorCategory.enrichedHom SSet.{u} (sieveWeight X R) F :=
  (λ_ _).inv ≫ (Enriched.FunctorCategory.homEquiv SSet.{u}
    { app V := SSet.Subcomplex.homOfLE (S₁ := weightSubcomplex X R V.unop)
        (S₂ := weightSubcomplex X R' V.unop) fun _ _ hσ g => ⟨h (hσ g).1, (hσ g).2⟩ } ▷ _) ≫
    Enriched.FunctorCategory.enrichedComp SSet.{u} _ _ F

def OpenFσ.IsSheaf (F : (OpenFσ X)ᵒᵖ ⥤ SSet.{u}) : Prop :=
  (∀ U, SSet.KanComplex (F.obj U)) ∧ ∀ (U : OpenFσ X) (R : Set (OpenFσ X))
    (hR : R ⊆ Set.Iic U), IsLowerSet R → ⋃ V ∈ R, (V.1 : Set X) = U.1 →
      SSet.IsWeakEquivalence (descentMap F hR)

abbrev OpenFσ.Sheaf : Type (u + 1) := ObjectProperty.FullSubcategory (OpenFσ.IsSheaf X)

end TopologicalSpace

namespace SSet

open TopologicalSpace

variable {A : Type*} [PartialOrder A] {X : Type u} [TopologicalSpace X] (s : C(X, WithUpperSet A))

def IsExitSimplex {n : ℕ} (σ : C(_root_.stdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  ∃ a : Fin (n + 1) →o WithUpperSet A,
    ∀ t i, t.1 i ≠ 0 → (∀ j, i < j → t.1 j = 0) → s (σ t) = a i

def exitPath : SSet.{u} where
  obj n := {σ : C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)), X) // IsExitSimplex s σ}
  map f := ↾fun σ =>
    ⟨σ.1.comp ⟨_root_.stdSimplex.map f.unop.toOrderHom,
      _root_.stdSimplex.continuous_map _⟩, by
    obtain ⟨a, ha⟩ := σ.2
    refine ⟨a.comp f.unop.toOrderHom, fun t i hi hj => ha _ _ ?_ fun j hij => ?_⟩
    · show FunOnFinite.linearMap ℝ ℝ f.unop.toOrderHom t.1 (f.unop.toOrderHom i) ≠ 0
      rw [FunOnFinite.linearMap_apply_apply]
      exact (Finset.sum_pos' (fun k _ => t.2.1 k) ⟨i, by simp only [Finset.mem_filter,
        Finset.mem_univ, and_self], lt_of_le_of_ne (t.2.1 i) (Ne.symm hi)⟩).ne'
    · show FunOnFinite.linearMap ℝ ℝ f.unop.toOrderHom t.1 j = 0
      rw [FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun k hk => hj k (lt_of_not_ge fun hki => ?_)
      rw [← (Finset.mem_filter.1 hk).2] at hij
      exact absurd (f.unop.toOrderHom.monotone hki) (not_le.2 hij)⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext <| by
    ext t
    simp only [unop_id, SimplexCategory.id_toOrderHom, OrderHom.id_coe, TypeCat.ofHom_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, _root_.stdSimplex.map_id_apply, id_apply]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext <| by
    ext t
    simp only [unop_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, TypeCat.ofHom_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, ContinuousMap.comp_assoc, _root_.stdSimplex.map_comp_apply]

def exitPathSubcomplex (U : Set X) : (exitPath s).Subcomplex where
  obj _ := {σ | Set.range σ.1 ⊆ U}
  map _ σ hσ := by rintro _ ⟨t, rfl⟩; exact hσ ⟨_, rfl⟩

abbrev ExitPathSlice : Type (u + 1) := Over (exitPath s)

def exitPathCylinder : OpenFσ X ⥤ SimplexCategory ⥤ ExitPathSlice s where
  obj U :=
    { obj n := Over.mk (fst _ (SSet.stdSimplex.obj n) ≫ (exitPathSubcomplex s U.1).ι)
      map g := Over.homMk (_ ◁ SSet.stdSimplex.map g)
      map_id _ := by
        ext : 1
        simp only [Over.mk_left, Over.homMk_left, Over.id_left]
        exact (congrArg (_ ◁ ·) (SSet.stdSimplex.map_id _)).trans (whiskerLeft_id _ _)
      map_comp _ _ := by
        ext : 1
        simp only [Over.mk_left, Over.homMk_left, Over.comp_left]
        exact (congrArg (_ ◁ ·) (SSet.stdSimplex.map_comp _ _)).trans (whiskerLeft_comp _ _ _) }
  map {U V} h :=
    { app n := Over.homMk (Subcomplex.homOfLE (S₁ := exitPathSubcomplex s U.1)
        (S₂ := exitPathSubcomplex s V.1) (fun _ σ hσ x hx => h.le (hσ hx)) ▷ _)
      naturality _ _ _ := by
        ext
        simp only [Over.mk_left, Monoidal.tensorObj_obj, Over.comp_left, Over.homMk_left,
          whisker_exchange, NatTrans.comp_app, Monoidal.whiskerRight_app,
          Monoidal.whiskerLeft_app] }
  map_comp _ _ := by
    ext
    simp only [Over.mk_left, Monoidal.tensorObj_obj, Over.homMk_left, Monoidal.whiskerRight_app,
      NatTrans.comp_app, Over.comp_left, ← comp_whiskerRight]
    rfl

def exodromyComparison : ExitPathSlice s ⥤ (OpenFσ X)ᵒᵖ ⥤ SSet.{u} :=
  yoneda ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ (Type u)) ⋙
    (Functor.whiskeringLeft _ _ _).obj ((exitPathCylinder s).op ⋙ Functor.opHom _ _)

def exodromyComparisonLFib : LFib (exitPath s) ⥤ (OpenFσ X)ᵒᵖ ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ exodromyComparison s

variable {s} {X' : Type u} [TopologicalSpace X'] (f : C(X', X))

def exitPathMap : exitPath (s.comp f) ⟶ exitPath s where
  app _ := ↾fun σ => ⟨f.comp σ.1, σ.2⟩

def exitPathCylinderMap : (OpenFσ.comap f).monotone.functor ⋙ exitPathCylinder (s.comp f) ⋙
    (Functor.whiskeringRight _ _ _).obj (Over.map (exitPathMap f)) ⟶ exitPathCylinder s where
  app U :=
    { app n := Over.homMk (Subcomplex.lift (B := exitPathSubcomplex s U.1)
        (Subcomplex.ι (exitPathSubcomplex (s.comp f) (OpenFσ.comap f U).1) ≫ exitPathMap f)
        (by rintro _ _ ⟨σ, rfl⟩ _ ⟨t, rfl⟩; exact σ.2 ⟨t, rfl⟩) ▷ _)
      naturality _ _ _ := by ext; rfl }
  naturality _ _ _ := by ext; rfl

def exodromyComparisonMap : exodromyComparison s ⟶ Over.pullback (exitPathMap f) ⋙
    exodromyComparison (s.comp f) ⋙ (Functor.whiskeringLeft _ _ _).obj
      (OpenFσ.comap f).monotone.functor.op :=
  Functor.whiskerLeft yoneda (Functor.whiskerLeft (Functor.whiskeringRight _ _ _)
    ((Functor.whiskeringLeft _ _ _).map
      (Functor.whiskerRight (NatTrans.op (exitPathCylinderMap f)) (Functor.opHom _ _)))) ≫
  (Functor.isoWhiskerRight (Over.mapPullbackAdj (exitPathMap f)).compYonedaIso.symm
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ (Type u) ⋙ (Functor.whiskeringLeft _ _ _).obj
      ((exitPathCylinder (s.comp f)).op ⋙ Functor.opHom _ _) ⋙
        (Functor.whiskeringLeft _ _ _).obj (OpenFσ.comap f).monotone.functor.op)).hom

def exodromyComparisonMapLFib : exodromyComparisonLFib s ⟶ ObjectProperty.ι _ ⋙
    Over.pullback (exitPathMap f) ⋙ exodromyComparison (s.comp f) ⋙
      (Functor.whiskeringLeft _ _ _).obj (OpenFσ.comap f).monotone.functor.op :=
  Functor.whiskerLeft (ObjectProperty.ι _) (exodromyComparisonMap f)

end SSet
