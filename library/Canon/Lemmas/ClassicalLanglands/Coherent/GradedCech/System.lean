import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.Laurent
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Čech system of a finitely presented graded module

For a homogeneous map `g` between free graded modules, `GradedCech.system` sends a finite set `S`
of variables to degree `m` of the cokernel localised at `S`. An exact presentation gives a short
exact sequence of the complexes of these systems.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace GradedCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : Type u) [CommRing B] {ι : Type} [Fintype ι] {J J' J'' : Type}

section Subquotient

variable {B} {M : Type u} [AddCommGroup M] [Module B M] {P P' N N' : Submodule B M}

/-- The quotient of `P` by its intersection with `N`. -/
def subquotient (P N : Submodule B M) : ModuleCat.{u} B :=
  ModuleCat.of B (P ⧸ N.submoduleOf P)

/-- The projection onto a subquotient. -/
def subquotientMk (P N : Submodule B M) : ModuleCat.of B P ⟶ subquotient P N :=
  ModuleCat.ofHom (N.submoduleOf P).mkQ

theorem subquotientMk_surjective (P N : Submodule B M) :
    Function.Surjective (subquotientMk P N) :=
  Submodule.mkQ_surjective _

theorem subquotientMk_eq_zero_iff (x : P) : subquotientMk P N x = 0 ↔ (x : M) ∈ N :=
  Submodule.Quotient.mk_eq_zero _

@[ext]
theorem subquotient_hom_ext {X : ModuleCat.{u} B} {f g : subquotient P N ⟶ X}
    (h : ∀ x, f (subquotientMk P N x) = g (subquotientMk P N x)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := subquotientMk_surjective P N y
  exact h x

/-- The map out of a subquotient induced by a map killing `N`. -/
def subquotientDesc {X : ModuleCat.{u} B} (f : ModuleCat.of B P ⟶ X)
    (h : ∀ x : P, (x : M) ∈ N → f x = 0) : subquotient P N ⟶ X :=
  ModuleCat.ofHom ((N.submoduleOf P).liftQ f.hom h)

@[simp]
theorem subquotientDesc_mk {X : ModuleCat.{u} B} (f : ModuleCat.of B P ⟶ X)
    (h : ∀ x : P, (x : M) ∈ N → f x = 0) (x : P) :
    subquotientDesc f h (subquotientMk P N x) = f x :=
  rfl

/-- Subquotients are monotone in both submodules. -/
def subquotientMap (hP : P ≤ P') (hN : N ≤ N') : subquotient P N ⟶ subquotient P' N' :=
  subquotientDesc (ModuleCat.ofHom (Submodule.inclusion hP) ≫ subquotientMk P' N') fun _ hx ↦
    (subquotientMk_eq_zero_iff _).2 (hN hx)

@[simp]
theorem subquotientMap_mk (hP : P ≤ P') (hN : N ≤ N') (x : P) :
    subquotientMap hP hN (subquotientMk P N x) = subquotientMk P' N' (Submodule.inclusion hP x) :=
  rfl

end Subquotient

/-- Degree `m` of the localisations of the cokernel of `g`, as a system on finite subsets. -/
def system (d : J → ℤ) (d' : J' → ℤ) (g : J' → (J × (ι → ℤ)) →₀ B) (m : ℤ) :
    Finset ι ⥤ ModuleCat.{u} B where
  obj S := subquotient (terms B d S m) ((terms B d' S m).map (map g))
  map h := subquotientMap (terms_mono d (leOfHom h) m)
    (Submodule.map_mono (terms_mono d' (leOfHom h) m))
  map_id _ := subquotient_hom_ext fun _ ↦ rfl
  map_comp _ _ := subquotient_hom_ext fun _ ↦ rfl

/-- Degree `m` of the localisations of a free graded module, as a system on finite subsets. -/
def freeSystem (d : J → ℤ) (m : ℤ) : Finset ι ⥤ ModuleCat.{u} B where
  obj S := ModuleCat.of B (terms B d S m)
  map h := ModuleCat.ofHom (Submodule.inclusion (terms_mono d (leOfHom h) m))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The part of the free system on the monomials in `A`. -/
def systemOn (d : J → ℤ) (m : ℤ) (A : Set (J × (ι → ℤ))) : Finset ι ⥤ ModuleCat.{u} B where
  obj S := ModuleCat.of B (Finsupp.supported B B (exponents d S m ∩ A))
  map h := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
    (Set.inter_subset_inter_left A (exponents_mono d (leOfHom h) m))))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The inclusion of the part on the monomials in `A`. -/
def systemOnInclusion (d : J → ℤ) (m : ℤ) (A : Set (J × (ι → ℤ))) :
    systemOn B d m A ⟶ freeSystem B d m where
  app _ := ModuleCat.ofHom (Submodule.inclusion
    (Finsupp.supported_mono Set.inter_subset_left))
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

open scoped Classical in
/-- The projection onto the part on the monomials in `A`. -/
def systemOnProjection (d : J → ℤ) (m : ℤ) (A : Set (J × (ι → ℤ))) :
    freeSystem B d m ⟶ systemOn B d m A where
  app S := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.1.filter (· ∈ A), (Finsupp.mem_supported _ _).2 fun p hp ↦ by
        obtain ⟨hp, hpA⟩ : p ∈ x.1.support ∧ p ∈ A := by simpa using hp
        exact ⟨mem_terms_iff.1 x.2 p hp, hpA⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext Finsupp.filter_add
      map_smul' := fun _ _ ↦ Subtype.ext Finsupp.filter_smul }
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The projection from the free system to the system of a cokernel. -/
def toSystem (d : J → ℤ) (d' : J' → ℤ) (g : J' → (J × (ι → ℤ)) →₀ B) (m : ℤ) :
    freeSystem B d m ⟶ system B d d' g m where
  app S := subquotientMk (terms B d S m) ((terms B d' S m).map (map g))
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- `g` restricted to the terms of degree `m` over `S`. -/
def mapTerms {d : J → ℤ} {d' : J' → ℤ} {g : J' → (J × (ι → ℤ)) →₀ B}
    (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) (S : Finset ι) (m : ℤ) :
    terms B d' S m →ₗ[B] terms B d S m :=
  (map g).restrict fun _ hx ↦ map_mem_terms hg hx

/-- A presentation: `g` after `g'` vanishes, and `g'` covers the kernel of `g` in every degree. -/
structure IsExactPresentation (d : J → ℤ) (d' : J' → ℤ) (d'' : J'' → ℤ)
    (g : J' → (J × (ι → ℤ)) →₀ B) (g' : J'' → (J' × (ι → ℤ)) →₀ B) : Prop where
  /-- The relations have the stated degrees. -/
  mem_terms : ∀ j, g j ∈ terms B d ∅ (d' j)
  /-- The relations between relations have the stated degrees. -/
  mem_terms' : ∀ j, g' j ∈ terms B d' ∅ (d'' j)
  /-- The composite vanishes. -/
  map_map : ∀ x, map g (map g' x) = 0
  /-- Every polynomial relation comes from `g'`. -/
  exact : ∀ m x, x ∈ terms B d' ∅ m → map g x = 0 → x ∈ (terms B d'' ∅ m).map (map g')

variable {B} {d : J → ℤ} {d' : J' → ℤ} {d'' : J'' → ℤ}
  {g : J' → (J × (ι → ℤ)) →₀ B} {g' : J'' → (J' × (ι → ℤ)) →₀ B}

/-- The map from the system of `g'` to the free system induced by `g`. -/
def fromSystem (h : IsExactPresentation B d d' d'' g g') (m : ℤ) :
    system B d' d'' g' m ⟶ freeSystem B d m where
  app S := subquotientDesc (ModuleCat.ofHom (mapTerms B h.mem_terms S m)) <| by
    rintro x ⟨y, -, hy⟩
    refine Subtype.ext ?_
    show map g x.1 = 0
    rw [← hy, h.map_map]
  naturality _ _ _ := subquotient_hom_ext fun _ ↦ rfl

theorem fromSystem_toSystem (h : IsExactPresentation B d d' d'' g g') (m : ℤ) :
    fromSystem h m ≫ toSystem B d d' g m = 0 := by
  refine NatTrans.ext (funext fun S ↦ subquotient_hom_ext fun x ↦ ?_)
  exact (subquotientMk_eq_zero_iff _).2 ⟨x.1, x.2, rfl⟩

theorem fromSystem_app_injective (h : IsExactPresentation B d d' d'' g g') (m : ℤ)
    (S : Finset ι) : Function.Injective ((fromSystem h m).app S) := by
  refine (injective_iff_map_eq_zero ((fromSystem h m).app S).hom).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := subquotientMk_surjective _ _ x
  refine (subquotientMk_eq_zero_iff _).2 (map_exact h.exact x.2 ?_)
  exact congrArg Subtype.val (show mapTerms B h.mem_terms S m x = 0 from hx)

theorem toSystem_app_surjective (d : J → ℤ) (d' : J' → ℤ) (g : J' → (J × (ι → ℤ)) →₀ B) (m : ℤ)
    (S : Finset ι) : Function.Surjective ((toSystem B d d' g m).app S) :=
  subquotientMk_surjective _ _

theorem exists_fromSystem_app_eq (h : IsExactPresentation B d d' d'' g g') (m : ℤ) (S : Finset ι)
    (x : (freeSystem B d m).obj S) (hx : (toSystem B d d' g m).app S x = 0) :
    ∃ y, (fromSystem h m).app S y = x := by
  obtain ⟨y, hy, hyx⟩ := (subquotientMk_eq_zero_iff _).1 hx
  exact ⟨subquotientMk (terms B d' S m) ((terms B d'' S m).map (map g')) ⟨y, hy⟩,
    Subtype.ext hyx⟩

variable [LinearOrder ι]

section Products

variable {G G' : Finset ι ⥤ ModuleCat.{u} B}

omit [LinearOrder ι] in
/-- The elements of a term of the complex are families over the simplices. -/
theorem ext_obj {n : ℕ} {x y : ↑(FinsetComplex.obj G n)}
    (h : ∀ s, Pi.π (fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1) s x =
      Pi.π (fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1) s y) : x = y :=
  Concrete.limit_ext _ x y fun ⟨s⟩ ↦ h s

omit [LinearOrder ι] in
theorem exists_obj {n : ℕ} (x : ∀ s : FinsetComplex.Simplex ι n, G.obj s.1) :
    ∃ y : ↑(FinsetComplex.obj G n), ∀ s,
      Pi.π (fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1) s y = x s :=
  ⟨(ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1).inv x, fun s ↦
    ModuleCat.piIsoPi_inv_kernel_ι_apply (fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1) s x⟩

omit [LinearOrder ι] in
theorem π_mapObj (α : G ⟶ G') {n : ℕ} (x : ↑(FinsetComplex.obj G n))
    (s : FinsetComplex.Simplex ι n) :
    Pi.π (fun s : FinsetComplex.Simplex ι n ↦ G'.obj s.1) s (FinsetComplex.mapObj α n x) =
      α.app s.1 (Pi.π (fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1) s x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Limits.Pi.map_π]

end Products

/-- The complexes of an exact presentation. -/
@[simps]
def presentationSequence (h : IsExactPresentation B d d' d'' g g') (m : ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{u} B) ℕ) :=
  ShortComplex.mk (FinsetComplex.map (fromSystem h m)) (FinsetComplex.map (toSystem B d d' g m)) <|
    HomologicalComplex.hom_ext _ _ fun n ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ext_obj fun s ↦ ?_)
      show Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (system B d d' g m).obj s.1) s
          (FinsetComplex.mapObj (toSystem B d d' g m) n
            (FinsetComplex.mapObj (fromSystem h m) n x)) =
        Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (system B d d' g m).obj s.1) s
          (0 : ↑(FinsetComplex.obj (system B d d' g m) n))
      rw [map_zero, π_mapObj, π_mapObj]
      exact congr($(fromSystem_toSystem h m).app s.1 _)

/-- An exact presentation gives a short exact sequence of complexes. -/
theorem presentationSequence_shortExact (h : IsExactPresentation B d d' d'' g g') (m : ℤ) :
    (presentationSequence h m).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hinj : Function.Injective (FinsetComplex.mapObj (fromSystem h m) n) := fun x y hxy ↦
    ext_obj fun s ↦ fromSystem_app_injective h m s.1 (by rw [← π_mapObj, ← π_mapObj, hxy])
  have hsurj : Function.Surjective (FinsetComplex.mapObj (toSystem B d d' g m) n) := by
    intro y
    choose x hx using fun s : FinsetComplex.Simplex ι n ↦ toSystem_app_surjective d d' g m s.1
      (Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (system B d d' g m).obj s.1) s y)
    obtain ⟨z, hz⟩ := exists_obj x
    exact ⟨z, ext_obj fun s ↦ by rw [π_mapObj, hz, hx]⟩
  have := (ModuleCat.mono_iff_injective _).2 hinj
  have := (ModuleCat.epi_iff_surjective _).2 hsurj
  refine ShortComplex.ShortExact.mk' ?_ ‹Mono _› ‹Epi _›
  rw [ShortComplex.moduleCat_exact_iff]
  intro (x : ↑(FinsetComplex.obj (freeSystem B d m) n))
    (hx : FinsetComplex.mapObj (toSystem B d d' g m) n x = 0)
  choose y hy using fun s : FinsetComplex.Simplex ι n ↦ exists_fromSystem_app_eq h m s.1
    (Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (freeSystem B d m).obj s.1) s x)
    (by rw [← π_mapObj, hx, map_zero])
  obtain ⟨z, hz⟩ := exists_obj y
  refine ⟨z, ext_obj (G := freeSystem B d m) fun s ↦ ?_⟩
  show Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (freeSystem B d m).obj s.1) s
    (FinsetComplex.mapObj (fromSystem h m) n z) = _
  rw [π_mapObj, hz, hy]

end GradedCech
