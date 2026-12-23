import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.CompactGenerator
import Canon.InfinityCat.CompactGenerators
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleDegree
import Canon.Lemmas.InfinityCat.TelescopePoint
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.FurtherNotions.StableExample.Accessible
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Tests for compact generators

* In a stable category a compact generator is a compact object that generates in the sense of the
  source: an object without maps from it and its loops is zero.  Its shifts are compact generators
  too, and a stable subcategory closed under colimits that contains it is everything.
* The free module of rank one is a compact generator of the derived category of a ring.  Closure
  under colimits alone does not reach the complexes with homology in negative degrees.
* Over a product of two rings the first factor is compact but does not generate.
* The one point is a compact generator of the category of types, `ℕ` generates but is not compact,
  and the false one is compact in the truth values but generates only itself.
* One compact generator is the same as a one-element set of them.
-/

namespace InfinityCat.CompactGeneratorSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SSet.FoundationsSanity DerivedHo FurtherNotions.Generation
  FurtherTheory.DerivedInfinityCategory
open scoped Cardinal

section Stable

variable {C : SSet.{u}} (hC : IsStableCategory C)
include hC

/-- **The source's definition.**  An object `x` of a cocomplete stable category with small mapping
spaces is a compact generator exactly when it is compact and every object without maps from `x` and
its loops is zero. -/
theorem isCompactGenerator_iff_forall_isZeroVertex (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f) (x : C _⦋0⦌) :
    IsCompactGenerator.{w} x ↔ SSet.IsCardinalCompact.{w} ℵ₀ x ∧
      ∀ c : C _⦋0⦌, (∀ (i : ℕ) (y : C _⦋0⦌), IsShift C (-i) x y →
        trivialFibrations (toUnit (homSpace C y c))) → IsZeroVertex C c := by
  simp [isCompactGenerator_iff hC hco hloc, Generates]

/-- An object is a compact generator exactly when its shifts are. -/
theorem isCompactGenerator_iff_of_isShift {n : ℤ} {x y : C _⦋0⦌} (h : IsShift C n x y) :
    IsCompactGenerator.{w} x ↔ IsCompactGenerator.{w} y := by
  have := hC.quasicategory
  refine and_congr (isCardinalCompact_iff_of_isShift hC ℵ₀ h) (forall_congr' fun P => ?_)
  refine ⟨fun hP hy hcol hfib => hP ?_ hcol hfib, fun hP hx hcol hfib => hP ?_ hcol hfib⟩
  all_goals
    have hPst : IsStableSubcategory C P := isStableSubcategory_of_colimits hC P
      (fun K hK p c hc hv => hcol K hK p c hv hc)
      fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp ha hb => hfib _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp ha hb
    have hmem := FurtherTheory.mem_iff_of_isShift hC hPst
      (fun _ _ ⟨i⟩ ha => FurtherTheory.prop_of_iso_of_colimits hcol i ha) h
  exacts [hmem.2 hy, hmem.1 hx]

omit hC in
/-- The only stable subcategory that is closed under small colimits and contains a compact generator
is the whole category. -/
theorem eq_univ_of_isStableSubcategory {x : C _⦋0⦌} (h : IsCompactGenerator.{w} x)
    (D : C _⦋0⦌ → Prop) (hD : SSet.IsStableSubcategory C D)
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
      (c : (SSet.coconeSpace p) _⦋0⦌), (∀ v : K _⦋0⦌, D (p.app _ v)) →
        SSet.IsColimitCocone c → D (SSet.coconeApex c))
    (hx : D x) (y : C _⦋0⦌) : D y :=
  h.2 D hx hcol (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp hb hy => hD.fiber_mem τ₁ τ₂ hz hp hb hy) y

end Stable

/-- **The free module of rank one is a compact generator of the derived category of a ring.**  It
is a complex without homology in negative degrees; these complexes are closed under colimits and are
not all complexes, so that without fibres it would not generate. -/
theorem exists_isCompactGenerator_derived (R : Type u) [Ring R] [Nontrivial R] :
    ∃ x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌, IsCompactGenerator.{u} x ∧
      Nonempty ((derivedUnderlying _ x).homology 0 ≅ ModuleCat.of R R) ∧
      x ∈ derivedGE (ModuleCat.{u} R) 0 ∧
      IsClosedUnderSmallColimits.{u} (derivedInfinityCategory (ModuleCat.{u} R))
        (derivedGE (ModuleCat.{u} R) 0) ∧ derivedGE (ModuleCat.{u} R) 0 ≠ Set.univ := by
  obtain ⟨x, ⟨hx, -⟩, e, h⟩ := FurtherNotions.StableExample.exists_isCompactGenerator R
  refine ⟨x, h, e, hx, FurtherNotions.StableExample.isClosedUnderSmallColimits_connective
    (FurtherNotions.StableExample.isTStructure_derived R), fun hu => ?_⟩
  obtain ⟨y, hy⟩ := exists_isZero_homology_iff R (-1)
  exact (hy (-1)).1 (Set.eq_univ_iff_forall.1 hu y (-1) (by decide)) rfl

attribute [local instance] HasDerivedCategory.standard in
/-- Over a product of two rings the first factor is a compact object of the derived category, but no
compact generator: it has no maps to the second factor and its shifts. -/
theorem exists_not_isCompactGenerator_derived (R S : Type u) [CommRing R] [CommRing S]
    [Nontrivial S] : ∃ x : (derivedInfinityCategory (ModuleCat.{u} (R × S))) _⦋0⦌,
      Nonempty ((derivedUnderlying _ x).homology 0 ≅
        ModuleCat.of (R × S) (Ideal.prod ⊤ ⊥ : Ideal (R × S))) ∧
      SSet.IsCardinalCompact.{u} ℵ₀ x ∧ ¬ IsCompactGenerator.{u} x := by
  let A := ModuleCat.{u} (R × S)
  let I : Ideal (R × S) := Ideal.prod ⊤ ⊥
  let J : Ideal (R × S) := Ideal.prod ⊥ ⊤
  have hI (m : I) : ((1, 0) : R × S) • m = m := Subtype.ext (Prod.ext (one_mul _)
    ((zero_mul _).trans ((Ideal.mem_prod _ _).1 m.2).2.symm))
  have hJ (m : J) : ((1, 0) : R × S) • m = 0 := Subtype.ext (Prod.ext
    ((one_mul _).trans ((Ideal.mem_prod _ _).1 m.2).1) (zero_mul _))
  let hC := isStableCategory_derivedInfinityCategory A
  have := hC.quasicategory
  let F : hoFunctor.obj (derivedInfinityCategory A) ⥤ DerivedCategory A := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  let G : A ⥤ DerivedCategory A := DerivedCategory.singleFunctor A 0
  have key (M : A) : ∃ (x : (derivedInfinityCategory A) _⦋0⦌)
      (i : (CochainComplex.singleFunctor A 0).obj M ⟶ complexOf x), QuasiIso i ∧
        Nonempty (F.obj (hoObj x) ≅ G.obj M) := by
    obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u} ((CochainComplex.singleFunctor A 0).obj M)
    exact ⟨x, i, hi, ⟨toDerivedObjIso x ≪≫ (asIso (DerivedCategory.Q.map i)).symm⟩⟩
  obtain ⟨x, i, hi, ⟨ex⟩⟩ := key (ModuleCat.of _ I)
  obtain ⟨c, j, hj, ⟨ec⟩⟩ := key (ModuleCat.of _ J)
  obtain ⟨z, k, hk, ⟨ez⟩⟩ := key (ModuleCat.of _ (R × S))
  refine ⟨x, ⟨?_⟩, ?_, fun h => ?_⟩
  · exact (homologyReindexIso _ 0 0 rfl).symm ≪≫
      (asIso (HomologicalComplex.homologyMap i 0)).symm ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
  · let p : ModuleCat.of (R × S) (R × S) ⟶ ModuleCat.of (R × S) I :=
      ModuleCat.ofHom (LinearMap.codRestrict I (((1, 0) : R × S) • LinearMap.id) fun m =>
        (Ideal.mem_prod _ _).2 ⟨trivial, Ideal.mem_bot.2 (zero_mul _)⟩)
    let r : Retract (ModuleCat.of (R × S) I) (ModuleCat.of (R × S) (R × S)) :=
      ⟨ModuleCat.ofHom I.subtype, p, ModuleCat.hom_ext (LinearMap.ext hI)⟩
    let r' : Retract (F.obj (hoObj x)) (F.obj (hoObj z)) :=
      (Retract.ofIso ex).trans ((r.map G).trans (Retract.ofIso ez.symm))
    exact isCardinalCompact_of_retract ⟨F.preimage r'.i, F.preimage r'.r, F.map_injective
      ((F.map_comp _ _).trans (((congrArg₂ (· ≫ ·) (F.map_preimage _) (F.map_preimage _)).trans
        r'.retract).trans (F.map_id _).symm))⟩
      (FurtherNotions.StableExample.isCompactGenerator_free k).1
  · have hG : GeneratesByClosure.{u} {x} := fun P hP => h.2 P (hP x rfl)
    have hc : IsZeroVertex _ c := (GeneratesByClosure.generates hC hG).isZeroVertex hC <| by
      rintro x rfl n y hy
      obtain ⟨y', l, hl⟩ := exists_vertex_replacement.{u} ((complexOf x)⟦n⟧)
      let el : DerivedCategory.Q.obj (complexOf y') ≅ (DerivedCategory.Q.obj (complexOf x))⟦n⟧ :=
        (asIso (DerivedCategory.Q.map l)).symm ≪≫ (DerivedCategory.Q.commShiftIso n).app _
      obtain ⟨y₀, hy₀⟩ := SatakeTheory.DerivedFoundations.exists_isShift hC n x
      obtain ⟨a⟩ := (hy₀ _).1 hy
      obtain ⟨b⟩ := (hy₀ _).1 (isShift_of_derived_iso el)
      let ey : F.obj (hoObj y) ≅ (G.obj (ModuleCat.of _ I))⟦n⟧ := F.mapIso (a.symm ≪≫ b) ≪≫
        toDerivedObjIso y' ≪≫ el ≪≫ (shiftFunctor _ n).mapIso ((toDerivedObjIso x).symm ≪≫ ex)
      have h₁ : ((1, 0) : R × S) • 𝟙 ((G.obj (ModuleCat.of _ I))⟦n⟧) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, ← Functor.map_smul,
          ← Functor.map_smul]
        exact congrArg (fun f => (shiftFunctor _ n).map (G.map f))
          (ModuleCat.hom_ext (LinearMap.ext hI))
      have h₂ : ((1, 0) : R × S) • 𝟙 (G.obj (ModuleCat.of _ J)) = 0 := by
        rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul]
        exact (congrArg G.map (ModuleCat.hom_ext (LinearMap.ext hJ))).trans (G.map_zero _ _)
      have h₃ (f : (G.obj (ModuleCat.of _ I))⟦n⟧ ⟶ G.obj (ModuleCat.of _ J)) : f = 0 := by
        rw [← Category.id_comp f, ← h₁, Linear.smul_comp, Category.id_comp, ← Category.comp_id f,
          ← Linear.comp_smul, h₂, comp_zero]
      refine ⟨fun f g => F.map_injective ?_⟩
      rw [← cancel_epi ey.inv, ← cancel_mono ec.hom]
      exact (h₃ _).trans (h₃ _).symm
    have h0 : IsZero (ModuleCat.of (R × S) J) :=
      ((exactAt_of_isZeroVertex hc 0).isZero_homology.of_iso
        (asIso (HomologicalComplex.homologyMap j 0))).of_iso
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm
    have h1 : (⟨(0, 1), (Ideal.mem_prod _ _).2 ⟨rfl, trivial⟩⟩ : J) = 0 :=
      (ModuleCat.subsingleton_of_isZero h0).elim _ _
    exact one_ne_zero (congrArg (fun m : J => m.1.2) h1)

/-- The one point is a compact generator of the category of types: every type is a colimit of
points. -/
theorem isCompactGenerator_punit :
    IsCompactGenerator.{0} (C := nerve Type) (nerveEquiv.symm PUnit.{1}) := by
  refine ⟨isCardinalCompact_aleph0_nerve_type PUnit, fun P hP hcol _ y => ?_⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨K, hK, p, c, hp, hc, hX⟩ := exists_isColimitCocone_points X
  rw [← hX]
  exact hcol K hK p c (fun v => (hp v).symm ▸ hP) hc

/-- `ℕ` generates the category of types but is not compact, so it is no compact generator. -/
theorem not_isCompactGenerator_nat :
    ¬ IsCompactGenerator.{0} (C := nerve Type) (nerveEquiv.symm ℕ) :=
  fun h => not_finite_iff_infinite.2 inferInstance
    ((isCardinalCompact_aleph0_nerve_type_iff ℕ).1 h.1)

/-- The false one is compact in the truth values and generates only itself: a disjunction of
false ones is false. -/
theorem not_isCompactGenerator_false :
    ¬ IsCompactGenerator.{0} (C := nerve (PropFam.Fibre.{0} 1))
      (nerveEquiv.symm ⟨fun _ => False⟩) := by
  intro h
  refine absurd trivial (Eq.mp (congrArg (fun t : PropFam.Fibre.{0} 1 => ¬ t.mem 0)
    (Equiv.apply_symm_apply nerveEquiv ⟨fun _ => True⟩)) ?_)
  refine h.2 (fun x => ¬ (nerveEquiv x).mem 0)
    (by rw [Equiv.apply_symm_apply]; exact id) (fun K _ p c hk hc hm => ?_)
    (fun a b z y _ _ g'' _ _ _ _ _ _ hb _ ha => hb ((nerve.homEquiv g'').down 0 ha)) _
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone.{0, 0} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hc' := (isColimitCocone_nerve_iff_infinityCat.{0, 0} c).1 hc
  rw [ha] at hc' hm
  obtain ⟨f, -, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 0} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc'
      ⟨fun _ => False⟩ (fun k => ⟨fun i hi => hk k (Subsingleton.elim (α := Fin 1) i 0 ▸ hi)⟩)
      fun _ => Subsingleton.elim _ _
  rw [Equiv.apply_symm_apply] at hm
  exact f.down 0 hm

/-- One compact generator of a presentable stable category is the same as a one-element set of
compact generators. -/
theorem isCompactlyGeneratedBy_singleton_iff {C : SSet.{u}} [C.Quasicategory]
    (hs : IsStableCategory C) (hC : InfinityCat.IsPresentable.{w} C) {x : C _⦋0⦌} :
    IsCompactlyGeneratedBy.{w} C {x} ↔ IsCompactGenerator.{w} x := by
  constructor
  · rintro ⟨-, -, -, hc, hg⟩
    exact ⟨hc x rfl, fun P hx hcol hfib => hg P (fun y hy => hy ▸ hx)
      (fun K hK p c hcc hk => hcol K hK p c hk hcc)
      (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp => hfib _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp)⟩
  · rintro ⟨hc, hg⟩
    exact ⟨hs, ⟨inferInstance, hC⟩, inferInstance, fun y hy => hy ▸ hc, fun P hG hcol hfib =>
      hg P (hG x rfl) (fun K hK p c hk hcc => hcol K hK p c hcc hk)
        (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp => hfib τ₁ τ₂ hz hp)⟩

end InfinityCat.CompactGeneratorSanity
