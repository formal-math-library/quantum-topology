import Canon.CategoryTheory.Presentable.DGCategory.LurieTensor
import Canon.InfinityCat.CartesianOperad.Sanity
import Canon.InfinityCat.EdgeSubcomplex.Sanity
import Canon.InfinityCat.PresentableTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedSetting
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories
import Canon.Lemmas.FurtherNotions.StableExample.Accessible
import Canon.Lemmas.FurtherNotions.StableExample.Nonzero

/-!
# Tests for the Lurie tensor product of stable infinity-categories

The target of a functor that exhibits a Lurie tensor product has an object.  The objects of the
suboperad of stable infinity-categories are the families of stable ones with small colimits.  Its
morphisms of one variable are the functors that preserve small colimits, those of two variables
preserve them in each.  The tensor product of complexes is one; a constant functor at a complex
with homology is none, and the truth values are no object.
-/

namespace SSet.LurieTensorSanity

universe w u

open CategoryTheory Limits Simplicial

/-- Characterisation (§6.1.3: `⊗ᵢ Cᵢ` is a stable cocomplete category): a functor that exhibits
`T` as the Lurie tensor product has a target with an object (in the proof, the image of a zero
object of `⊗ᵢ Cᵢ`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §6.1.3,
unnumbered (pdf p. 94, printed p. 57).
Catalogue: ht-con-lurie-tensor-product-of-stable-categories. -/
theorem IsLurieTensorFunctor.nonempty_target {I : Type u} {C : I → SSet.{u}} {T : SSet.{u}}
    {G : ∏ᶜ C ⟶ T} (h : IsLurieTensorFunctor.{w} C G) : Nonempty (T _⦋0⦌) := by
  obtain ⟨P, f, -, -⟩ := h
  obtain ⟨z, -⟩ := P.isStable.2.1
  exact ⟨f.app _ z⟩

/-- Non-example: for the one-factor family `(∅)` (the empty subcomplex of `Δ[0]`), the projection
`∏ (∅) ⟶ ∅` does not exhibit `∅` as the Lurie tensor product: `∅` is not stable. Only a reading
of `⊗` with no stability clause fails here. The family `(∅)` lies outside the source's domain
(stable cocomplete factors): `⊗` is not separated from `×` at stable factors, and the universal
property is not tested.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §6.1.3 and
§6.1.4, unnumbered (pdf p. 94, printed p. 57).
Catalogue: ht-con-lurie-tensor-product-of-stable-categories. -/
theorem not_isLurieTensorFunctor_empty :
    ¬ IsLurieTensorFunctor.{w}
      (fun _ : PUnit.{u + 1} => (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet)
      (Pi.π (fun _ : PUnit.{u + 1} => (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet) PUnit.unit) :=
  fun h => by
    have hx := (IsLurieTensorFunctor.nonempty_target h).some.2
    simp at hx

end SSet.LurieTensorSanity

namespace ComplementaryLemmas.LurieTensorSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat DerivedGeometry FurtherTheory.DerivedInfinityCategory
open CartesianOperadSanity (vertex edge single pair ofMap ofBinary δ_edge edge_injective)
open EdgeSubcomplexSanity (mem_zero_iff mem_one_iff)

/-- The degenerate edge of a family is the one of its identity. -/
theorem degenerate_edge (X : CatFamily.{u}) :
    CatInftyTimes.{u}.σ 0 (vertex X) = edge (𝟙 X) := by
  refine (SSet.σ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) 0 _).symm.trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl ?_))
  rfl

/-- Characterisation: the objects are the families of stable infinity-categories with small
colimits. -/
theorem vertex_mem_iff (X : CatFamily.{u}) :
    vertex X ∈ stableOperad.{w}.obj (op ⦋0⦌) ↔
      ∀ i, IsStableCategory (X.member i) ∧ HasSmallColimits.{w} (X.member i) := by
  refine (mem_zero_iff _).trans ?_
  rw [degenerate_edge]
  refine ⟨?_, fun hX => ⟨X, X, 𝟙 X, hX, hX, PresentableFamily.isMultilinear_id X, rfl⟩⟩
  rintro ⟨X', Y', f', hX, hY, hf, h⟩
  have h' := CoherentNerve.ofNerve_app_injective _ _ h
  obtain rfl : X' = X := congrArg (fun z : ComposableArrows CatFamily.{u} 1 => z.obj 0) h'
  exact hX

/-- Characterisation: the morphisms are the families of functors, between such families, that
preserve small colimits separately in each variable. -/
theorem edge_mem_iff {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    edge f ∈ stableOperad.{w}.obj (op ⦋1⦌) ↔
      (∀ i, IsStableCategory (X.member i) ∧ HasSmallColimits.{w} (X.member i)) ∧
      (∀ j, IsStableCategory (Y.member j) ∧ HasSmallColimits.{w} (Y.member j)) ∧
      ∀ j, PreservesColimitsSeparately.{w} (CatFamily.operation f j) := by
  refine (mem_one_iff _).trans ⟨?_, fun ⟨hX, hY, hf⟩ => ⟨⟨X, Y, f, hX, hY, hf, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨⟨X', Y', f', hX, hY, hf, h⟩, -, -⟩
    have h' := CoherentNerve.ofNerve_app_injective _ _ h
    obtain rfl : X' = X := congrArg (fun z : ComposableArrows CatFamily.{u} 1 => z.obj 0) h'
    obtain rfl : Y' = Y := congrArg (fun z : ComposableArrows CatFamily.{u} 1 => z.obj 1) h'
    obtain rfl := edge_injective _ _ h
    exact ⟨hX, hY, hf⟩
  · rw [(δ_edge f).1, degenerate_edge]
    exact ⟨X, X, 𝟙 X, hX, hX, PresentableFamily.isMultilinear_id X, rfl⟩
  · rw [(δ_edge f).2, degenerate_edge]
    exact ⟨Y, Y, 𝟙 Y, hY, hY, PresentableFamily.isMultilinear_id Y, rfl⟩

/-- The structure map keeps the number of members of a family. -/
theorem lurieStructure_vertex {X : CatFamily.{u}} (h : vertex X ∈ stableOperad.{w}.obj (op ⦋0⦌)) :
    lurieStructure.app (op ⦋0⦌) ⟨vertex X, h⟩ = NFin.pt.{u + 1} X.card :=
  CartesianOperadSanity.proj_vertex X

/-- In one variable a functor is a morphism exactly when it runs between stable infinity-categories
with small colimits and preserves these. -/
theorem ofMap_mem_iff {C D : CatObj.{u}} (f : C.carrier ⟶ D.carrier) :
    edge (ofMap f) ∈ stableOperad.{w}.obj (op ⦋1⦌) ↔
      (IsStableCategory C.carrier ∧ HasSmallColimits.{w} C.carrier) ∧
      (IsStableCategory D.carrier ∧ HasSmallColimits.{w} D.carrier) ∧
      SSet.PreservesSmallColimits.{w} f := by
  refine (edge_mem_iff _).trans (and_congr ⟨fun h => h 0, fun h _ => h⟩
    (and_congr ⟨fun h => h 0, fun h _ => h⟩ ?_))
  have key : ∀ (j : Fin 1) (i : {i : Fin 1 // some i = some j})
      (x : ∀ i' : {i : Fin 1 // some i = some j}, i' ≠ i → C.carrier _⦋0⦌),
      piSSetInsert (X := fun _ : {i : Fin 1 // some i = some j} => C.carrier) i x ≫
        CatFamily.operation (ofMap f) j = f := fun j i x => by
    obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
    refine (congrArg (_ ≫ ·) (CatFamily.operation_homMk (X := single C) (Y := single D) _ _
      j)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f)
        (piSSetInsert_proj_self (X := fun _ : {i : Fin 1 // some i = some j} => C.carrier)
          ⟨j, rfl⟩ x)).trans (Category.id_comp f)))
  refine ⟨fun h => ?_, fun h j i x => (congrArg SSet.PreservesSmallColimits.{w} (key j i x)).mpr h⟩
  exact (congrArg SSet.PreservesSmallColimits.{w} (key 0 ⟨0, rfl⟩ fun i hi =>
    absurd (Subtype.ext (Subsingleton.elim _ _)) hi)).mp (h 0 ⟨0, rfl⟩ _)

/-- A functor out of a family of two preserves colimits separately exactly when it preserves them
in each of the two variables. -/
theorem separately_pair_iff {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}} {T : SSet.{u}}
    {a b : ι} (hab : a ≠ b) (hc : ∀ i, i = a ∨ i = b) (P : X a ⊗ X b ⟶ T) :
    PreservesColimitsSeparately.{w} (lift (piSSetProj (X := X) a) (piSSetProj (X := X) b) ≫ P) ↔
      PreservesColimitsInEachVariable.{w} P := by
  refine ⟨fun h => ⟨fun y => ?_, fun x => ?_⟩, preservesColimitsSeparately_lift_pair a b hab hc P⟩
  · have h' := h a fun i hi => ((hc i).resolve_left hi).symm ▸ y
    rw [← Category.assoc, comp_lift, piSSetInsert_proj_self,
      piSSetInsert_proj_of_ne _ _ hab.symm] at h'
    exact h'
  · have h' := h b fun i hi => ((hc i).resolve_right hi).symm ▸ x
    rw [← Category.assoc, comp_lift, piSSetInsert_proj_self, piSSetInsert_proj_of_ne _ _ hab] at h'
    exact h'

/-- In two variables a functor is a morphism exactly when it runs between stable
infinity-categories with small colimits and preserves these in each variable. -/
theorem ofBinary_mem_iff {C D E : CatObj.{u}} (g : C.carrier ⊗ D.carrier ⟶ E.carrier) :
    edge (ofBinary g) ∈ stableOperad.{w}.obj (op ⦋1⦌) ↔
      ((IsStableCategory C.carrier ∧ HasSmallColimits.{w} C.carrier) ∧
        (IsStableCategory D.carrier ∧ HasSmallColimits.{w} D.carrier)) ∧
      (IsStableCategory E.carrier ∧ HasSmallColimits.{w} E.carrier) ∧
      PreservesColimitsInEachVariable.{w} g := by
  refine (edge_mem_iff _).trans (and_congr ⟨fun h => ⟨h (0 : Fin 2), h (1 : Fin 2)⟩, fun h i => ?_⟩
    (and_congr ⟨fun h => h 0, fun h _ => h⟩ ?_))
  · obtain ⟨i, hi⟩ := i
    rcases i with _ | _ | i
    · exact h.1
    · exact h.2
    · exact absurd (show i + 1 + 1 < 2 from hi) (Nat.not_lt.2 (Nat.le_add_left 2 i))
  let X : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} → SSet.{u} := fun i =>
    (pair C D).member i.1
  let a : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} := ⟨0, rfl⟩
  let b : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} := ⟨1, rfl⟩
  have hab : a ≠ b := fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one
  have hc : ∀ i, i = a ∨ i = b := fun i => by
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hop : CatFamily.operation (ofBinary g) 0 =
      lift (piSSetProj (X := X) a) (piSSetProj (X := X) b) ≫ g :=
    CatFamily.operation_homMk (X := pair C D) (Y := single E) _ _ 0
  have key := separately_pair_iff.{w} (X := X) hab hc g
  refine ⟨fun h => key.1 ((congrArg PreservesColimitsSeparately.{w} hop).mp (h 0)), fun h j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact (congrArg PreservesColimitsSeparately.{w} hop).mpr (key.2 h)

/-- The infinity-category of modules over a semifree algebra. -/
noncomputable def moduleObj {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : CatObj.{u + 1} :=
  ⟨underlying (modTensorCategory R).proj,
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R).quasicategory⟩

/-- Example: the tensor product of modules over a differential graded algebra, complexes over a
ring for one, is a morphism of two variables. -/
theorem exists_tensorProduct_mem {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ T : (moduleObj R).carrier ⊗ (moduleObj R).carrier ⟶ (moduleObj R).carrier,
      (modTensorCategory R).IsTensorProduct T ∧
        edge (ofBinary (C := moduleObj R) (D := moduleObj R) (E := moduleObj R) T) ∈
          stableOperad.{u}.obj (op ⦋1⦌) := by
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (modTensorCategory R)
  have h : IsStableCategory (moduleObj R).carrier ∧ HasSmallColimits.{u} (moduleObj R).carrier :=
    ⟨FurtherNotions.PerfectModules.isStableCategory_moduleCategory R,
      FurtherNotions.PerfectModules.isCocomplete_moduleCategory R⟩
  exact ⟨T, hT, (ofBinary_mem_iff (C := moduleObj R) (D := moduleObj R) (E := moduleObj R) T).2
    ⟨⟨h, h⟩, h, (FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory R).2 T
      hT⟩⟩

/-- Non-example: the truth values have small colimits, but they are not stable, so they are no
object. -/
theorem truthValues_not_mem :
    (CoherentNerve.ofNerve CatFamily.{0}).app (op ⦋0⦌) (nerveEquiv.symm
      (show CatFamily.{0} from ⟨1, fun _ => (⟨nerve Bool, inferInstance⟩ : SSet.QCat.{0})⟩)) ∉
        stableOperad.{w}.obj (op ⦋0⦌) := fun h => by
  obtain ⟨z, hz⟩ := (((vertex_mem_iff _).1 h) (0 : Fin 1)).1.exists_zero
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have := (isZeroVertex_nerve_iff_isZero x).1 hz
  exact absurd (leOfHom (this.from_ true ≫ this.to_ false)) (by decide)

/-- Non-example: the constant functor at a complex with homology, between derived
infinity-categories, is no morphism: it does not preserve the initial object. -/
theorem exists_const_not_mem (R : Type u) [Ring R] [Nontrivial R]
    (hq : Quasicategory (derivedInfinityCategory (ModuleCat.{u} R))) :
    ∃ x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌,
      (CoherentNerve.ofNerve CatFamily.{u + 1}).app (op ⦋1⦌) (ComposableArrows.mk₁
        (CatFamily.homMk ⟨1, fun _ => (⟨_, hq⟩ : SSet.QCat.{u + 1})⟩
          ⟨1, fun _ => (⟨_, hq⟩ : SSet.QCat.{u + 1})⟩ (fun i => some i) fun _ => SSet.const x)) ∉
            stableOperad.{u}.obj (op ⦋1⦌) := by
  obtain ⟨x, hx⟩ := FurtherNotions.StableExample.exists_not_isHomInitial_derived R
  refine ⟨x, fun h => hx ?_⟩
  let D : CatObj.{u + 1} := (⟨_, hq⟩ : SSet.QCat.{u + 1})
  have hc : edge (ofMap (C := D) (D := D) (SSet.const x)) ∈ stableOperad.{u}.obj (op ⦋1⦌) := by
    have e : ofMap (C := D) (D := D) (SSet.const x) =
        CatFamily.homMk ⟨1, fun _ => D⟩ ⟨1, fun _ => D⟩ (fun i => some i) fun _ => SSet.const x :=
      congrArg (CatFamily.homMk (single D) (single D) fun i => some i)
        (funext fun _ => SSet.comp_const _ _)
    rw [e]
    exact h
  obtain ⟨⟨hs, -⟩, -, hp⟩ := (ofMap_mem_iff _).1 hc
  obtain ⟨z, hz⟩ := hs.exists_zero
  exact (congrArg (IsHomInitial _) (SSet.const_app_vertex x z)).mp
    (isHomInitial_app_of_preservesSmallColimits hp hz.1)

end ComplementaryLemmas.LurieTensorSanity
