import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Vertical morphisms of tuples of K-flat complexes

A morphism of tuples over the identity of a scheme and of a pointed set is a tuple of maps of
complexes.  The tuples of quasi-isomorphisms form a class of vertical morphisms, and inverting it
is inverting all the quasi-isomorphisms in the fibres of the category of operators.

## Main definitions and results

* `AlgebraicGeometry.Scheme.KFlatTuple.verticalQuasiIso`: tuples of quasi-isomorphisms.
* `AlgebraicGeometry.Scheme.KFlatTuple.exists_ofHoms_eq_of_isHomLift`: vertical morphisms.
* `AlgebraicGeometry.Scheme.KFlatTuple.verticalQuasiIso_of_isIso`: vertical isomorphisms.
* `AlgebraicGeometry.Scheme.KFlatTuple.isLocalizationAt_verticalQuasiIso_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme.KFlatTuple

set_option backward.isDefEq.respectTransparency false

open Modules ComplexMultilinearMap

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory} {n : ℕ}
  {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}

/-- A tuple of identities is the identity. -/
theorem ofHoms_id : ofHoms (fun i => 𝟙 (K i)) = 𝟙 (⟨X, n, K⟩ : KFlatTuple P) :=
  Hom.ext' rfl rfl fun _ _ _ _ => heq_of_eq rfl

theorem update_uniqueElim {ι : Type} [Unique ι] [DecidableEq ι] {β : ι → Type*}
    (v w : β default) : Function.update (uniqueElim v) default w = uniqueElim w :=
  funext fun a => by
    obtain rfl := Unique.eq_default a
    simp

/-- The value of a tuple of maps of complexes on a section. -/
theorem ofHoms_map_app (φ : ∀ i, K i ⟶ L i) (j : Fin n) (U : X.obj.left.Opens) (m : ℤ)
    (v : Γ((K j).obj.X m, U)) :
    ((ofHoms φ).map j).app U
        (@uniqueElim _ (fun a : {i : Fin n // some i = some j} => GradedSection (K a.1).obj U)
          (uniqueFiber j) ⟨m, v⟩) m = ((φ j).hom.f m).app U v :=
  congrArg (((φ j).hom.f m).app U) (GradedSection.component_self ⟨m, v⟩)

/-- A tuple of maps of complexes is determined by the morphism of tuples. -/
theorem ofHoms_injective :
    Function.Injective (ofHoms : (∀ i, K i ⟶ L i) → _) := fun φ ψ h => by
  funext j
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun m =>
    Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun v => ?_)
  have h' := congrFun (eq_of_heq (Hom.mk.inj h).2.2) j
  refine (ofHoms_map_app φ j U m v).symm.trans (Eq.trans ?_ (ofHoms_map_app ψ j U m v))
  exact congrArg (fun Φ : ComplexMultilinearMap (Over.Hom.left (𝟙 X.obj))
    (fun i : {i : Fin n // some i = some j} => (K i.1).obj) (L j).obj => Φ.app U _ m) h'

/-- A morphism of tuples over identities is a tuple of maps of complexes. -/
theorem exists_ofHoms_eq (f : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, n, L⟩)
    (hb : f.base = 𝟙 X.obj) (hi : f.index = some) : ∃ φ, ofHoms φ = f := by
  obtain ⟨b, α, Φ⟩ := f
  subst hb hi
  let val (j : Fin n) (U : X.obj.left.Opens) (m : ℤ) (v : Γ((K j).obj.X m, U)) :
      Γ((L j).obj.X m, U) :=
    (Φ j).app U (@uniqueElim _
      (fun a : {i : Fin n // some i = some j} => GradedSection (K a.1).obj U)
      (uniqueFiber j) ⟨m, v⟩) m
  have hadd : ∀ j U m v w, val j U m (v + w) = val j U m v + val j U m w := fun j U m v w => by
    let : Unique {i : Fin n // some i = some j} := uniqueFiber j
    have h := (Φ j).map_add U (uniqueElim (⟨m, v⟩ : GradedSection (K j).obj U)) default m v w m
    simp only [update_uniqueElim] at h
    exact h
  have hsmul : ∀ j U m (r : Γ(X.obj.left, U)) v, val j U m (r • v) = r • val j U m v :=
    fun j U m r v => by
      let : Unique {i : Fin n // some i = some j} := uniqueFiber j
      have h := (Φ j).map_smul U (uniqueElim (⟨m, v⟩ : GradedSection (K j).obj U)) default m r v m
      simp only [update_uniqueElim] at h
      exact h.trans (congrArg (fun c : Γ(X.obj.left, U) => c • val j U m v)
        (ConcreteCategory.congr_hom (Scheme.Hom.id_app U) r))
  let g (j : Fin n) (m : ℤ) : (K j).obj.X m ⟶ (L j).obj.X m :=
    homOfSections (fun U => AddMonoidHom.mk' (val j U m) (hadd j U m))
      (fun {W V} h v => by
        let : Unique {i : Fin n // some i = some j} := uniqueFiber j
        refine Eq.trans ?_ ((Φ j).naturality (homOfLE h)
          (uniqueElim (⟨m, v⟩ : GradedSection (K j).obj W)) m).symm
        refine congrArg (fun x => (Φ j).app V x m) (funext fun a => ?_)
        obtain rfl := Unique.eq_default a
        rw [uniqueElim_default, uniqueElim_default]
        rfl)
      (fun W r v => hsmul j W m r v)
  let φ (j : Fin n) : K j ⟶ L j := ObjectProperty.homMk
    { f := g j
      comm' := fun m m' (hm : m + 1 = m') => by
        subst hm
        let : Unique {i : Fin n // some i = some j} := uniqueFiber j
        refine Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun v => ?_
        refine ((Φ j).leibniz U (uniqueElim (⟨m, v⟩ : GradedSection (K j).obj U)) m).trans ?_
        rw [Fintype.sum_unique, Finset.filter_false_of_mem
          (fun b _ => by simp [Unique.eq_default b]), Finset.sum_empty, Int.negOnePow_zero,
          one_smul, uniqueElim_default, update_uniqueElim]
        rfl }
  refine ⟨φ, Hom.ext' rfl rfl fun j U x m => heq_of_eq ?_⟩
  let : Unique {i : Fin n // some i = some j} := uniqueFiber j
  change ((g j m).app U) ((x j).component m) = _
  by_cases hx : (x j).1 = m
  · subst hx
    rw [GradedSection.component_self]
    refine congrArg (fun y => (Φ j).app U y (x j).1) (funext fun a => ?_)
    obtain rfl := Unique.eq_default a
    rfl
  · rw [GradedSection.component_of_ne _ hx, map_zero]
    exact ((Φ j).app_eq_zero U _ m (by rw [Fintype.sum_unique]; exact hx)).symm

/-- Tuples of maps of complexes lie over identities. -/
instance isHomLift_ofHoms (φ : ∀ i, K i ⟶ L i) :
    (proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj ⟨X, n, K⟩)) (ofHoms φ) :=
  IsHomLift.map (proj.{u} (P := P)) (ofHoms φ)

/-- A morphism over identities is a tuple of maps of complexes. -/
theorem exists_ofHoms_eq_of_isHomLift {A B : KFlatTuple P} (f : A ⟶ B)
    [(proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj A)) f] :
    ∃ (L : Fin A.arity → (isKFlatQuasicoherent A.base.obj.left).FullSubcategory)
      (φ : ∀ i, A.complex i ⟶ L i) (h : B = ⟨A.base, A.arity, L⟩),
      f ≫ eqToHom h = ofHoms φ := by
  obtain ⟨X, n, K⟩ := A
  obtain ⟨X', n', L⟩ := B
  have h := IsHomLift.codomain_eq (proj.{u} (P := P))
    (𝟙 ((proj.{u} (P := P)).obj (⟨X, n, K⟩ : KFlatTuple P))) f
  obtain rfl : X' = X := congrArg (fun t : _ × _ => t.1.unop) h
  obtain rfl : n' = n := congrArg (fun t : _ × FinPtd.{u + 1} => t.2.card) h
  have hf : (proj.{u} (P := P)).map f = 𝟙 _ :=
    (IsHomLift.fac' (proj.{u} (P := P))
      (𝟙 ((proj.{u} (P := P)).obj (⟨X', n', K⟩ : KFlatTuple P))) f).trans (by simp)
  obtain ⟨φ, rfl⟩ := exists_ofHoms_eq f (congrArg (fun t : _ × _ => t.1.unop.hom) hf)
    (congrArg Prod.snd hf)
  exact ⟨L, φ, rfl, Category.comp_id _⟩

/-- The tuples of quasi-isomorphisms of complexes on one scheme. -/
inductive verticalQuasiIso (P : ObjectProperty (Over S)) : MorphismProperty (KFlatTuple P) where
  | of_quasiIso : ∀ (X : P.FullSubcategory) (n : ℕ)
      (K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) (φ : ∀ i, K i ⟶ L i),
      (∀ i, QuasiIso (φ i).hom) → verticalQuasiIso P (ofHoms φ)

/-- Tuples of quasi-isomorphisms lie over identities. -/
theorem isHomLift_of_verticalQuasiIso {A B : KFlatTuple P} {f : A ⟶ B}
    (hf : verticalQuasiIso P f) :
    (proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj A)) f := by
  obtain ⟨X, n, K, L, φ, -⟩ := hf
  infer_instance

/-- Tuples of quasi-isomorphisms compose. -/
theorem verticalQuasiIso_comp {A B C : KFlatTuple P} {f : A ⟶ B} {g : B ⟶ C}
    (hf : verticalQuasiIso P f) (hg : verticalQuasiIso P g) : verticalQuasiIso P (f ≫ g) := by
  obtain ⟨X, n, K, L, φ, hφ⟩ := hf
  cases hg with
  | of_quasiIso X n L M ψ hψ =>
    rw [← ofHoms_comp]
    exact .of_quasiIso _ _ _ _ _ fun i =>
      have := hφ i
      have := hψ i
      inferInstanceAs (QuasiIso ((φ i).hom ≫ (ψ i).hom))

/-- A tuple of maps of complexes is an isomorphism of tuples only if each map is one. -/
theorem isIso_of_isIso_ofHoms (φ : ∀ i, K i ⟶ L i) [IsIso (ofHoms φ)] (i : Fin n) :
    IsIso (φ i) := by
  have h : (proj.{u} (P := P)).map (inv (ofHoms φ)) = 𝟙 _ := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (Category.id_comp _)
  obtain ⟨ψ, hψ⟩ := exists_ofHoms_eq (inv (ofHoms φ))
    (congrArg (fun t : _ × _ => t.1.unop.hom) h) (congrArg Prod.snd h)
  have h₁ : (fun i => φ i ≫ ψ i) = fun i => 𝟙 (K i) := ofHoms_injective
    (by rw [ofHoms_comp, hψ, IsIso.hom_inv_id, ofHoms_id])
  have h₂ : (fun i => ψ i ≫ φ i) = fun i => 𝟙 (L i) := ofHoms_injective
    (by rw [ofHoms_comp, hψ, IsIso.inv_hom_id, ofHoms_id])
  exact ⟨ψ i, congrFun h₁ i, congrFun h₂ i⟩

/-- Vertical isomorphisms are tuples of quasi-isomorphisms. -/
theorem verticalQuasiIso_of_isIso {A B : KFlatTuple P} (f : A ⟶ B) [IsIso f]
    [(proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj A)) f] :
    verticalQuasiIso P f := by
  obtain ⟨L, φ, rfl, hφ⟩ := exists_ofHoms_eq_of_isHomLift f
  rw [eqToHom_refl, Category.comp_id] at hφ
  subst hφ
  exact .of_quasiIso _ _ _ _ _ fun i =>
    have := isIso_of_isIso_ofHoms φ i
    have : IsIso (φ i).hom := (isKFlatQuasicoherent _).ι.map_isIso (φ i)
    inferInstance

/-- Tuples of quasi-isomorphisms are quasi-isomorphisms in the fibres. -/
theorem quasiIso_of_verticalQuasiIso {A B : KFlatTuple P} {f : A ⟶ B}
    (hf : verticalQuasiIso P f) : quasiIso P f := by
  obtain ⟨X, n, K, L, φ, hφ⟩ := hf
  exact ⟨X, n, K, L, φ, hφ, ⟨Iso.refl _⟩⟩

variable (P) in
/-- A map out of the nerve that inverts the tuples of quasi-isomorphisms inverts the
quasi-isomorphisms in the fibres. -/
theorem isInvertibleEdge_of_quasiIso {E : SSet.{u + 1}} [Quasicategory E]
    (G : nerve (KFlatTuple P) ⟶ E)
    (hG : ∀ e, nerveEdges (verticalQuasiIso P) e → E.IsInvertibleEdge (G.app _ e))
    (e : (nerve (KFlatTuple P)) _⦋1⦌) (he : quasiIso P (e : ComposableArrows _ 1).hom) :
    E.IsInvertibleEdge (G.app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨X, n, K, L, φ, hφ, ⟨i⟩⟩ := he
  have hf : f = i.hom.left ≫ ofHoms φ ≫ i.inv.right := by
    have h := Arrow.w i.hom
    simp only [Arrow.mk_hom] at h
    rw [← Category.assoc, h, Category.assoc]
    exact ((congrArg (f ≫ ·) (Arrow.hom_inv_id_right i)).trans (Category.comp_id f)).symm
  have hiso {c d : KFlatTuple P} (g : c ⟶ d) [IsIso g] :
      E.IsInvertibleEdge (G.app _ (ComposableArrows.mk₁ g)) :=
    LocalizationExistence.isInvertibleEdge_app G (isInvertibleEdge_nerve_mk₁ g)
  rw [hf]
  exact isInvertibleEdge_app_comp G (hiso _)
    (isInvertibleEdge_app_comp G (hG _ (verticalQuasiIso.of_quasiIso X n K L φ hφ)) (hiso _))

variable (P) in
/-- Localising at the tuples of quasi-isomorphisms is localising at the quasi-isomorphisms in the
fibres. -/
theorem isLocalizationAt_verticalQuasiIso_iff {E : SSet.{u + 1}} [Quasicategory E]
    (loc : nerve (KFlatTuple P) ⟶ E) :
    IsLocalizationAt (nerveEdges (verticalQuasiIso P)) loc ↔
      IsLocalization loc {e | quasiIso P (e : ComposableArrows _ 1).hom} := by
  refine ⟨fun h => isLocalization_of_isLocalizationAt_mem ?_, fun h => ?_⟩
  · exact isLocalizationAt_of_generated h (fun _ he => quasiIso_of_verticalQuasiIso he)
      fun E' _ G hG e he => isInvertibleEdge_of_quasiIso P G hG e he
  · have hT := isLocalizationAt_mem_of_isLocalization h
    refine ⟨fun e he => hT.1 e (quasiIso_of_verticalQuasiIso he), fun E' hE' =>
      ⟨(hT.2 E' hE').1, (hT.2 E' hE').2.1, fun G => ((hT.2 E' hE').2.2 G).trans ?_⟩⟩
    exact ⟨fun hG e he => hG e (quasiIso_of_verticalQuasiIso he),
      fun hG e he => isInvertibleEdge_of_quasiIso P (homOfVertex G) hG e he⟩

end AlgebraicGeometry.Scheme.KFlatTuple

end
