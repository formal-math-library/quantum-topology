/-
The category of triply graded complexes is that of families of cochain complexes.
-/
import Canon.Lemmas.FurtherTheory.DirectSumGrading
import Canon.Soergel.TrigradedComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.GradedObject

/-!
# The category of triply graded complexes

The morphisms of triply graded complexes are the linear maps of tridegree zero that commute with the
differentials.  The category is equivalent to that of the families, indexed by the first two
degrees, of cochain complexes of modules.

## Main results

* `Checks.Hochschild.Trigraded.isEquivalence_cochains`.
-/

open CategoryTheory DirectSum Soergel

noncomputable section

namespace Checks.Hochschild

/-- The triply graded complexes as the objects of a category. -/
structure Trigraded (k : Type) [CommRing k] where
  /-- The complex. -/
  complex : TrigradedComplex k

namespace Trigraded

variable {k : Type} [CommRing k]

/-- A linear map of tridegree zero that commutes with the differentials. -/
@[ext]
structure Hom (C D : Trigraded k) where
  /-- The linear map. -/
  map : C.complex →ₗ[k] D.complex
  map_mem : ∀ a j b : ℤ, ∀ z ∈ C.complex.piece a j b, map z ∈ D.complex.piece a j b
  map_d : ∀ z, map (C.complex.d z) = D.complex.d (map z)

instance : Category (Trigraded k) where
  Hom := Hom
  id C := ⟨LinearMap.id, fun _ _ _ _ hz => hz, fun _ => rfl⟩
  comp f g := ⟨g.map ∘ₗ f.map, fun a j b z hz => g.map_mem a j b _ (f.map_mem a j b z hz),
    fun z => (congrArg g.map (f.map_d z)).trans (g.map_d _)⟩

/-- The cochain complex of the parts with given first two degrees. -/
def cochainComplex (C : Trigraded k) (p : ℤ × ℤ) : CochainComplex (ModuleCat.{0} k) ℤ :=
  CochainComplex.of (fun b => ModuleCat.of k (C.complex.piece p.1 p.2 b))
    (fun b => ModuleCat.ofHom (C.complex.d.restrict (C.complex.d_mem p.1 p.2 b)))
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun z =>
      Subtype.ext (LinearMap.congr_fun C.complex.d_mul_d z.1))

/-- The inclusion of a term of the cochain complex. -/
def termIncl (C : Trigraded k) (p : ℤ × ℤ) (b : ℤ) : (cochainComplex C p).X b →ₗ[k] C.complex :=
  (C.complex.piece p.1 p.2 b).subtype

/-- The terms of the cochain complexes of a triply graded complex are submodules of it. -/
theorem termIncl_injective (C : Trigraded k) (p : ℤ × ℤ) (b : ℤ) :
    Function.Injective (termIncl C p b) :=
  Subtype.val_injective

/-- On these submodules the differential of the cochain complex is that of the triply graded
complex. -/
theorem termIncl_d (C : Trigraded k) (p : ℤ × ℤ) (b : ℤ) (z : (cochainComplex C p).X b) :
    termIncl C p (b + 1) ((cochainComplex C p).d b (b + 1) z) = C.complex.d (termIncl C p b z) :=
  congrArg (fun f : (cochainComplex C p).X b ⟶ (cochainComplex C p).X (b + 1) =>
    termIncl C p (b + 1) (f z)) (CochainComplex.of_d
      (fun b => ModuleCat.of k (C.complex.piece p.1 p.2 b))
      (fun b => ModuleCat.ofHom (C.complex.d.restrict (C.complex.d_mem p.1 p.2 b))) b)

/-- A morphism as a map of the terms of the cochain complexes. -/
def mapTerm {C D : Trigraded k} (f : C ⟶ D) (p : ℤ × ℤ) (b : ℤ) :
    (cochainComplex C p).X b ⟶ (cochainComplex D p).X b :=
  ModuleCat.ofHom (f.map.restrict (f.map_mem p.1 p.2 b))

/-- The functor to the families of cochain complexes. -/
def cochains : Trigraded k ⥤ GradedObject (ℤ × ℤ) (CochainComplex (ModuleCat.{0} k) ℤ) where
  obj C p := cochainComplex C p
  map {C D} f p := CochainComplex.ofHom (mapTerm f p) fun b =>
    ModuleCat.hom_ext (LinearMap.ext fun z => termIncl_injective D p (b + 1)
      ((termIncl_d D p b _).trans ((f.map_d _).symm.trans
        (congrArg f.map (termIncl_d C p b z).symm))))

instance faithful_cochains : (cochains (k := k)).Faithful where
  map_injective {C D f g} h := by
    refine Hom.ext (Internal.ext_of_isInternal _ C.complex.isInternal fun t z hz => ?_)
    have h' : mapTerm f (t.1, t.2.1) t.2.2 = mapTerm g (t.1, t.2.1) t.2.2 :=
      congrArg (fun u : cochainComplex C (t.1, t.2.1) ⟶ cochainComplex D (t.1, t.2.1) => u.f t.2.2)
        (congrFun h (t.1, t.2.1))
    exact congrArg (fun u => termIncl D (t.1, t.2.1) t.2.2
      (ModuleCat.Hom.hom u (⟨z, hz⟩ : C.complex.piece t.1 t.2.1 t.2.2))) h'

/-- The sum of the parts of a complex is the complex. -/
def partsEquiv (C : Trigraded k) :
    (⨁ t : ℤ × ℤ × ℤ, (cochainComplex C (t.1, t.2.1)).X t.2.2) ≃ₗ[k] C.complex :=
  LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun t : ℤ × ℤ × ℤ => C.complex.piece t.1 t.2.1 t.2.2)
    C.complex.isInternal

/-- An element of one part, in the sum of the parts, stands for itself in the complex. -/
theorem partsEquiv_lof (C : Trigraded k) (t : ℤ × ℤ × ℤ)
    (z : (cochainComplex C (t.1, t.2.1)).X t.2.2) :
    partsEquiv C
        (DirectSum.lof k _ (fun t : ℤ × ℤ × ℤ => (cochainComplex C (t.1, t.2.1)).X t.2.2) t z) =
      termIncl C (t.1, t.2.1) t.2.2 z :=
  DirectSum.coeLinearMap_of (fun t : ℤ × ℤ × ℤ => C.complex.piece t.1 t.2.1 t.2.2) t z

/-- The linear map that belongs to a family of chain maps. -/
def ofCochains {C D : Trigraded k}
    (f : ∀ p : ℤ × ℤ, cochainComplex C p ⟶ cochainComplex D p) : C.complex →ₗ[k] D.complex :=
  DirectSum.toModule k (ℤ × ℤ × ℤ) D.complex
      (fun t => termIncl D (t.1, t.2.1) t.2.2 ∘ₗ ((f (t.1, t.2.1)).f t.2.2).hom) ∘ₗ
    (partsEquiv C).symm.toLinearMap

/-- The linear map of a family of chain maps agrees with the chain maps on each part. -/
theorem ofCochains_termIncl {C D : Trigraded k}
    (f : ∀ p : ℤ × ℤ, cochainComplex C p ⟶ cochainComplex D p) (p : ℤ × ℤ) (b : ℤ)
    (z : (cochainComplex C p).X b) :
    ofCochains f (termIncl C p b z) = termIncl D p b ((f p).f b z) := by
  have h : (partsEquiv C).symm (termIncl C p b z) = DirectSum.lof k _
      (fun t : ℤ × ℤ × ℤ => (cochainComplex C (t.1, t.2.1)).X t.2.2) (p.1, p.2, b) z :=
    (LinearEquiv.symm_apply_eq _).mpr (partsEquiv_lof C (p.1, p.2, b) z).symm
  refine (congrArg (DirectSum.toModule k (ℤ × ℤ × ℤ) D.complex
    fun t => termIncl D (t.1, t.2.1) t.2.2 ∘ₗ ((f (t.1, t.2.1)).f t.2.2).hom) h).trans ?_
  exact DirectSum.toModule_lof k (φ := fun t : ℤ × ℤ × ℤ =>
    termIncl D (t.1, t.2.1) t.2.2 ∘ₗ ((f (t.1, t.2.1)).f t.2.2).hom) (p.1, p.2, b) z

/-- A family of chain maps as a morphism. -/
def homOfCochains {C D : Trigraded k}
    (f : ∀ p : ℤ × ℤ, cochainComplex C p ⟶ cochainComplex D p) : C ⟶ D where
  map := ofCochains f
  map_mem a j b z hz := by
    have h := ofCochains_termIncl f (a, j) b ⟨z, hz⟩
    exact Eq.mpr (congrArg (· ∈ D.complex.piece a j b) h)
      (Subtype.property (p := (· ∈ D.complex.piece a j b)) _)
  map_d := LinearMap.congr_fun (Internal.ext_of_isInternal _ C.complex.isInternal
    (f := ofCochains f ∘ₗ C.complex.d) (g := D.complex.d ∘ₗ ofCochains f) fun t z hz => by
      let p : ℤ × ℤ := (t.1, t.2.1)
      let x : (cochainComplex C p).X t.2.2 := ⟨z, hz⟩
      have hx : (f p).f (t.2.2 + 1) ((cochainComplex C p).d t.2.2 (t.2.2 + 1) x) =
          (cochainComplex D p).d t.2.2 (t.2.2 + 1) ((f p).f t.2.2 x) :=
        (ConcreteCategory.congr_hom ((f p).comm t.2.2 (t.2.2 + 1)) x).symm
      exact (congrArg (ofCochains f) (termIncl_d C p t.2.2 x)).symm.trans
        ((ofCochains_termIncl f p (t.2.2 + 1) _).trans
          ((congrArg (termIncl D p (t.2.2 + 1)) hx).trans ((termIncl_d D p t.2.2 _).trans
            (congrArg D.complex.d (ofCochains_termIncl f p t.2.2 x).symm)))))

instance full_cochains : (cochains (k := k)).Full where
  map_surjective {_ D} f := ⟨homOfCochains f, funext fun p => HomologicalComplex.hom_ext _ _
    fun b => ModuleCat.hom_ext (LinearMap.ext fun z => termIncl_injective D p b
      (ofCochains_termIncl f p b z))⟩

/-! ### Every family of cochain complexes occurs -/

variable (K : GradedObject (ℤ × ℤ) (CochainComplex (ModuleCat.{0} k) ℤ))

/-- The term of a family of cochain complexes with the given three degrees. -/
abbrev FamilyTerm (t : ℤ × ℤ × ℤ) : Type :=
  (K (t.1, t.2.1)).X t.2.2

/-- The differential of a family of cochain complexes on the sum of the terms. -/
def familyDiff : Module.End k (⨁ t, FamilyTerm K t) :=
  DirectSum.toModule k (ℤ × ℤ × ℤ) _ fun t =>
    DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) (t.1, t.2.1, t.2.2 + 1) ∘ₗ
      ((K (t.1, t.2.1)).d t.2.2 (t.2.2 + 1)).hom

/-- The differential on the sum of the terms is, on one term, the differential of its cochain
complex. -/
theorem familyDiff_lof (t : ℤ × ℤ × ℤ) (x : FamilyTerm K t) :
    familyDiff K (DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) t x) =
      DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) (t.1, t.2.1, t.2.2 + 1)
        ((K (t.1, t.2.1)).d t.2.2 (t.2.2 + 1) x) :=
  DirectSum.toModule_lof k t x

/-- The triply graded complex of a family of cochain complexes. -/
def ofFamily : Trigraded k where
  complex :=
    { carrier := ⨁ t, FamilyTerm K t
      piece a j b := LinearMap.range (DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) (a, j, b))
      isInternal := FurtherTheory.isInternal_range_lof (FamilyTerm K)
      d := familyDiff K
      d_mem := by
        rintro a j b _ ⟨x, rfl⟩
        exact ⟨_, (familyDiff_lof K (a, j, b) x).symm⟩
      d_mul_d := DirectSum.linearMap_ext k fun t => LinearMap.ext fun x =>
        (congrArg (familyDiff K) (familyDiff_lof K t x)).trans
          ((familyDiff_lof K (t.1, t.2.1, t.2.2 + 1) _).trans
            ((congrArg (DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) (t.1, t.2.1, t.2.2 + 1 + 1))
              (ConcreteCategory.congr_hom
                ((K (t.1, t.2.1)).d_comp_d t.2.2 (t.2.2 + 1) (t.2.2 + 1 + 1)) x)).trans
              (map_zero _))) }

/-- The term of a family of cochain complexes is that of the triply graded complex. -/
def familyTermIso (p : ℤ × ℤ) (b : ℤ) : (K p).X b ≅ (cochainComplex (ofFamily K) p).X b :=
  (LinearEquiv.ofInjective (DirectSum.lof k (ℤ × ℤ × ℤ) (FamilyTerm K) (p.1, p.2, b))
    (DirectSum.of_injective (β := FamilyTerm K) (p.1, p.2, b))).toModuleIso

/-- The cochain complexes of the triply graded complex of a family are those of the family. -/
def familyIso (p : ℤ × ℤ) : K p ≅ cochainComplex (ofFamily K) p :=
  HomologicalComplex.Hom.isoOfComponents (familyTermIso K p) fun b b' h => by
    obtain rfl : b + 1 = b' := h
    exact ModuleCat.hom_ext (LinearMap.ext fun x => termIncl_injective (ofFamily K) p (b + 1)
      ((termIncl_d (ofFamily K) p b _).trans (familyDiff_lof K (p.1, p.2, b) x)))

instance essSurj_cochains : (cochains (k := k)).EssSurj where
  mem_essImage K := ⟨ofFamily K, ⟨GradedObject.isoMk _ _ fun p => (familyIso K p).symm⟩⟩

/-- The triply graded complexes, with the linear maps of tridegree zero that commute with the
differentials, are the families of cochain complexes indexed by the first two degrees. -/
theorem isEquivalence_cochains : (cochains (k := k)).IsEquivalence where

end Trigraded

end Checks.Hochschild
