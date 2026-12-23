import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.DerivedGeometry.CotangentSpace.FieldComplexes
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.RightComplete.Cover
import Canon.Models.FurtherNotions.DerivedReflection.Reflector
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Tests for the derived infinity-category

Fibrant complexes have injective terms, and an injective object in one degree is fibrant while a
non-injective one is not; the objects of the derived infinity-category are the fibrant complexes,
and those concentrated in degree `0` lie in both halves of the homological t-structure.  The halves
are invariant under equivalence and see the homology alone, not the terms.

The map from the nerve of the fibrant complexes keeps complexes and chain maps, inverts the
quasi-isomorphisms and no other chain maps, and is the localisation at them.  The inclusion of the
derived infinity-category in the differential graded nerve of all complexes has a left adjoint.
Through each left adjoint the nerve of the category of all complexes is localised as well, and on
the fibrant ones this is the same map (Lurie, *Higher algebra*, Proposition 1.3.5.15).
-/

namespace InfinityCat

namespace DerivedCategorySanity

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The terms of a fibrant complex are injective. -/
theorem injective_of_isFibrantComplex {M : ChainComplex A ℤ} (h : IsFibrantComplex A M) (n : ℤ) :
    Injective (M.X n) := by
  have h1 : Injective (M.X (- -n)) := ((isFibrantComplex_iff_isKInjective M).1 h).2 (-n)
  rwa [neg_neg] at h1

/-- An injective object in one degree is a fibrant complex. -/
theorem isFibrantComplex_single (I : A) [Injective I] :
    IsFibrantComplex A ((single A (ComplexShape.down ℤ) 0).obj I) := by
  let L := (ChainComplex.cochainComplexEquivalence A).functor.obj
    ((single A (ComplexShape.down ℤ) 0).obj I)
  have hz : ∀ n : ℤ, n ≠ 0 → IsZero (L.X n) := fun n hn =>
    isZero_single_obj_X (ComplexShape.down ℤ) 0 I (-n) (by omega)
  have hI : ∀ n : ℤ, Injective (L.X n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      exact Injective.of_iso (singleObjXSelf (ComplexShape.down ℤ) 0 I).symm inferInstance
    · exact (hz n hn).injective
  have : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => hz n (by omega)
  exact (isFibrantComplex_iff_isKInjective _).2
    ⟨CochainComplex.isKInjective_of_injective L 0, hI⟩

/-- The integers in one degree do not form a fibrant complex of abelian groups. -/
theorem not_isFibrantComplex_int :
    ¬ IsFibrantComplex (ModuleCat.{0} ℤ)
      ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  intro h
  have hinj : Injective (ModuleCat.of ℤ ℤ) :=
    Injective.of_iso (singleObjXSelf (ComplexShape.down ℤ) 0 _) (injective_of_isFibrantComplex h 0)
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have : Mono f := (ModuleCat.mono_iff_injective f).2 fun a b hab =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) hab
  have h1 : (Injective.factorThru (𝟙 _) f).hom ((2 : ℤ) • (1 : ℤ)) = (1 : ℤ) :=
    congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ))
      (Injective.comp_factorThru (𝟙 _) f)
  rw [map_smul] at h1
  generalize (Injective.factorThru (𝟙 _) f).hom (1 : ℤ) = z at h1
  change (2 : ℤ) * (z : ℤ) = 1 at h1
  omega

/-- The rational numbers in degree `0` form a fibrant complex of rational vector spaces. -/
theorem isFibrantComplex_single_rat :
    IsFibrantComplex (ModuleCat.{0} ℚ)
      ((single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℚ ℚ)) :=
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  have := Module.injective_object_of_injective_module ℚ ℚ
  isFibrantComplex_single (ModuleCat.of ℚ ℚ)

variable (A) in
/-- The objects of the derived infinity-category are exactly the fibrant complexes. -/
theorem derivedUnderlying_bijective :
    Function.Injective (derivedUnderlying A) ∧
      ∀ M, (∃ x, derivedUnderlying A x = M) ↔ IsFibrantComplex A M := by
  refine ⟨fun x y h => Subtype.ext ?_, fun M => ⟨?_, fun hM => ?_⟩⟩
  · refine DGNerve.Simplex.ext_of_f (funext fun i => ?_) ?_
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      exact h
    · obtain ⟨⟨X, f, f1, f2, f3, f4⟩, hx⟩ := x
      obtain ⟨⟨X', f', f1', f2', f3', f4'⟩, hy⟩ := y
      obtain rfl : X = X' := funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact h
      refine heq_of_eq ?_
      funext m i j c hc
      obtain rfl : j = i := Subsingleton.elim (α := Fin 1) j i
      cases m with
      | zero => exact (f1 j c hc).trans (f1' j c hc).symm
      | succ m =>
        exact (f2 m j j c hc fun hs => lt_irrefl j hs.lt).trans
          (f2' m j j c hc fun hs => lt_irrefl j hs.lt).symm
  · rintro ⟨x, rfl⟩
    exact x.2 (𝟙 _)
  · exact ⟨(derivedOfFibrant A).app _ (nerveEquiv.symm ⟨M, hM⟩), rfl⟩

/-- The objects without homology below `n` include those without homology below `n + 1`, and
dually above. -/
theorem derived_mono (n : ℤ) :
    derivedGE A (n + 1) ⊆ derivedGE A n ∧ derivedLE A n ⊆ derivedLE A (n + 1) :=
  ⟨fun _ hx i hi => hx i (by omega), fun _ hx i hi => hx i (by omega)⟩

/-- An injective object in degree `0` lies in both halves, and lies in neither strictly unless it
is zero: in degree `0` its homology is itself. -/
theorem single_mem (I : A) [Injective I] (x : (derivedInfinityCategory A) _⦋0⦌)
    (hx : derivedUnderlying A x = (single A (ComplexShape.down ℤ) 0).obj I) :
    x ∈ derivedGE A 0 ∧ x ∈ derivedLE A 0 ∧ (x ∈ derivedGE A 1 ↔ IsZero I) ∧
      (x ∈ derivedLE A (-1) ↔ IsZero I) := by
  have hz : ∀ i : ℤ, i ≠ 0 → IsZero ((derivedUnderlying A x).homology i) := fun i hi => by
    rw [hx]
    exact isZero_single_obj_homology (ComplexShape.down ℤ) 0 I i hi
  have h0 : IsZero ((derivedUnderlying A x).homology 0) ↔ IsZero I := by
    rw [hx]
    exact (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 I).isZero_iff
  refine ⟨fun i hi => hz i hi.ne, fun i hi => hz i hi.ne',
    ⟨fun h => h0.1 (h 0 zero_lt_one), fun h i hi => ?_⟩,
    ⟨fun h => h0.1 (h 0 (by omega)), fun h i hi => ?_⟩⟩ <;>
  · by_cases h' : i = 0
    · subst h'; exact h0.2 h
    · exact hz i h'

/-- The rational numbers in degree `0` give an object of the derived infinity-category of rational
vector spaces lying in both halves for `0`, but neither in the connective half for `1` nor in the
coconnective half for `-1`. -/
theorem exists_mem_heart_rat : ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℚ)) _⦋0⦌,
    x ∈ derivedGE (ModuleCat.{0} ℚ) 0 ∧ x ∈ derivedLE (ModuleCat.{0} ℚ) 0 ∧
      x ∉ derivedGE (ModuleCat.{0} ℚ) 1 ∧ x ∉ derivedLE (ModuleCat.{0} ℚ) (-1) := by
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  have := Module.injective_object_of_injective_module ℚ ℚ
  obtain ⟨x, hx⟩ := ((derivedUnderlying_bijective (ModuleCat.{0} ℚ)).2 _).2
    isFibrantComplex_single_rat
  obtain ⟨h0, h0', h1, h1'⟩ := single_mem (ModuleCat.of ℚ ℚ) x hx
  have hne : ¬ IsZero (ModuleCat.of ℚ ℚ) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton ℚ
  exact ⟨x, h0, h0', mt h1.1 hne, mt h1'.1 hne⟩

/-- The rational numbers placed in degree `m` lie in `derivedGE n` exactly for `n ≤ m`, and in
`derivedLE n` exactly for `m ≤ n`. -/
theorem exists_mem_iff_le (m : ℤ) :
    ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℚ)) _⦋0⦌, ∀ n,
      (x ∈ derivedGE (ModuleCat.{0} ℚ) n ↔ n ≤ m) ∧
        (x ∈ derivedLE (ModuleCat.{0} ℚ) n ↔ m ≤ n) := by
  obtain ⟨x, hx⟩ := ((derivedUnderlying_bijective (ModuleCat.{0} ℚ)).2
    ((single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) m).obj (ModuleCat.of ℚ ℚ))).2
      (DerivedGeometry.isFibrantComplex_of_isField (Field.toIsField ℚ) _)
  have h (i : ℤ) : IsZero ((derivedUnderlying (ModuleCat.{0} ℚ) x).homology i) ↔ i ≠ m := by
    rw [hx]
    refine ⟨?_, isZero_single_obj_homology (ComplexShape.down ℤ) m _ i⟩
    rintro h rfl
    exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero
      ((singleObjHomologySelfIso (ComplexShape.down ℤ) i (ModuleCat.of ℚ ℚ)).isZero_iff.1 h))
  exact ⟨x, fun n => ⟨⟨fun hn => not_lt.1 fun hm => (h m).1 (hn m hm) rfl,
      fun hn i hi => (h i).2 (hi.trans_le hn).ne⟩,
    ⟨fun hn => not_lt.1 fun hm => (h m).1 (hn m hm) rfl,
      fun hn i hi => (h i).2 (hn.trans_lt hi).ne'⟩⟩⟩

/-- The complex with the identity of `I` from degree `1` to degree `0` has no homology. -/
theorem acyclic_double_id (I : A) :
    (double (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl).Acyclic := fun i => by
  let M := double (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl
  have hz : ∀ i, i ≠ 1 → i ≠ 0 → IsZero (M.X i) := fun i h₁ h₀ => isZero_double_X _ _ i h₁ h₀
  have hd : IsIso (M.d 1 0) :=
    (double_d (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl one_ne_zero) ▸ inferInstance
  rw [exactAt_iff' _ (i + 1) i (i - 1) (by simp) (by simp)]
  by_cases h₁ : i = 1
  · subst h₁
    exact (ShortComplex.exact_iff_mono _ ((hz (1 + 1) (by simp) (by simp)).eq_of_src _ _)).2
      (inferInstanceAs (Mono (M.d 1 0)))
  by_cases h₀ : i = 0
  · subst h₀
    exact (ShortComplex.exact_iff_epi _ ((hz (0 - 1) (by simp) (by simp)).eq_of_tgt _ _)).2
      (inferInstanceAs (Epi (M.d 1 0)))
  · exact ShortComplex.exact_of_isZero_X₂ _ (hz i h₁ h₀)

/-- The identity of the rational numbers, as a complex in degrees `1` and `0`, is not zero but has no
homology, so it lies in both halves for every `n`. -/
theorem exists_mem_derivedGE_derivedLE : ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℚ)) _⦋0⦌,
    ¬ IsZero (derivedUnderlying (ModuleCat.{0} ℚ) x) ∧
      ∀ n, x ∈ derivedGE (ModuleCat.{0} ℚ) n ∧ x ∈ derivedLE (ModuleCat.{0} ℚ) n := by
  let I := ModuleCat.of ℚ ℚ
  obtain ⟨x, hx⟩ := ((derivedUnderlying_bijective (ModuleCat.{0} ℚ)).2
    (double (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl)).2
      (DerivedGeometry.isFibrantComplex_of_isField (Field.toIsField ℚ) _)
  have h : ∀ i, IsZero ((derivedUnderlying (ModuleCat.{0} ℚ) x).homology i) := fun i => by
    rw [hx]
    exact (exactAt_iff_isZero_homology _ i).1 (acyclic_double_id I i)
  refine ⟨x, fun h₀ => ?_, fun n => ⟨fun i _ => h i, fun i _ => h i⟩⟩
  rw [hx] at h₀
  have h₁ : IsZero I := ((eval _ _ 1).map_isZero h₀).of_iso
    (doubleXIso₀ (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl).symm
  exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero h₁)

/-- Of two objects joined by an invertible edge both or neither lie in each half. -/
theorem mem_iff_of_isInvertibleEdge {x y : (derivedInfinityCategory A) _⦋0⦌} {e : SSet.Edge x y}
    (he : IsInvertibleEdge e) (n : ℤ) :
    (x ∈ derivedGE A n ↔ y ∈ derivedGE A n) ∧ (x ∈ derivedLE A n ↔ y ∈ derivedLE A n) := by
  let i : SSet.hoObj x ≅ SSet.hoObj y := @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he)
  exact ⟨⟨mem_derivedGE_of_iso ⟨i⟩, mem_derivedGE_of_iso ⟨i.symm⟩⟩,
    ⟨mem_derivedLE_of_iso ⟨i⟩, mem_derivedLE_of_iso ⟨i.symm⟩⟩⟩

variable (A) in
/-- For a Grothendieck abelian category the objects without homology in negative degrees and those
without homology in positive degrees form a t-structure. -/
theorem isTStructure_derivedGE_derivedLE [IsGrothendieckAbelian.{w} A] :
    IsTStructure (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) :=
  isTStructure_derived.{w} A
    (FurtherTheory.DerivedInfinityCategory.isStableCategory_derivedInfinityCategory A)
    (FurtherTheory.DerivedInfinityCategory.hasConeCofibres_derived A)

/-- The homology in degree `0` used for the functor is that of the chain complex. -/
theorem homologyZero_iso (M : ChainComplex A ℤ) :
    Nonempty ((cyclesHomologyZero A).obj (EnrichedDGCategory.ZeroCycles.mk M) ≅ M.homology 0) :=
  ⟨M.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt (-1) 0 1 (by simp) (by simp)
    (i' := 1) (j' := 0) (k' := -1) (by simp) (by simp) (by simp) (by simp) (by simp)⟩

/-- The integers in one degree are not an object of the derived infinity-category of abelian
groups. -/
theorem derivedUnderlying_ne_int (x : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌) :
    derivedUnderlying (ModuleCat.{0} ℤ) x ≠
      (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ) := fun h =>
  not_isFibrantComplex_int (((derivedUnderlying_bijective (ModuleCat.{0} ℤ)).2 _).1 ⟨x, h⟩)

/-- Some complex of rational vector spaces without homology in negative degrees is sent by
homology in degree `0` to a non-zero space. -/
theorem exists_derivedHomologyZero_ne_zero :
    ∃ x ∈ derivedGE (ModuleCat.{0} ℚ) 0,
      ¬ IsZero (nerveEquiv ((derivedHomologyZero (ModuleCat.{0} ℚ)).app _ x)) := by
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  have := Module.injective_object_of_injective_module ℚ ℚ
  obtain ⟨x, hx⟩ := ((derivedUnderlying_bijective (ModuleCat.{0} ℚ)).2 _).2
    isFibrantComplex_single_rat
  refine ⟨x, (single_mem (ModuleCat.of ℚ ℚ) x hx).1, fun hz => ?_⟩
  have e := (homologyZero_iso (derivedUnderlying (ModuleCat.{0} ℚ) x)).some
  have h1 : IsZero ((derivedUnderlying (ModuleCat.{0} ℚ) x).homology 0) := hz.of_iso e.symm
  rw [hx] at h1
  have h2 := (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 (ModuleCat.of ℚ ℚ)).isZero_iff.1 h1
  exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero h2)

/-- The map from the nerve of the fibrant complexes keeps the complexes. -/
theorem derivedUnderlying_derivedOfFibrant (M : (IsFibrantComplex A).FullSubcategory) :
    derivedUnderlying A ((derivedOfFibrant A).app _ (nerveEquiv.symm M)) = M.obj :=
  rfl

/-- In each degree the edge of a chain map between fibrant complexes is that chain map. -/
theorem derivedOfFibrant_edge (M N : (IsFibrantComplex A).FullSubcategory) (φ : M ⟶ N) (p : ℤ) :
    CochainComplex.HomComplex.Cochain.v (DGNerve.Simplex.f
      ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)).1 0 0 1 Fin.elim0
        ⟨Fin.zero_le 1, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩) p p (add_zero p) =
      φ.hom.f (-p) :=
  CochainComplex.HomComplex.Cochain.ofHom_v _ p

/-- Composable chain maps go to a simplex whose homotopies are all zero. -/
theorem derivedOfFibrant_homotopy (n m : ℕ)
    (F : ComposableArrows (IsFibrantComplex A).FullSubcategory n) (i j : Fin (n + 1))
    (c : Fin (m + 1) → Fin (n + 1)) (h : DGNerve.IsChain i j c) :
    DGNerve.Simplex.f ((derivedOfFibrant A).app (op ⦋n⦌) F).1 (m + 1) i j c h = 0 :=
  rfl

/-- A chain map between fibrant complexes goes to an invertible edge exactly when it is a
quasi-isomorphism. -/
theorem isInvertibleEdge_derivedOfFibrant_iff {M N : (IsFibrantComplex A).FullSubcategory}
    (φ : M ⟶ N) :
    IsInvertibleEdge (SSet.Edge.mk' ((derivedOfFibrant A).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ))) ↔ QuasiIso φ.hom := by
  let ψ := (ChainComplex.cochainComplexEquivalence A).functor.map φ.hom
  let e := SSet.Edge.mk' ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
  refine ⟨fun h => (quasiIso_cochainComplexEquivalence_functor_map_iff φ.hom).1
    ((quasiIso_iff ψ).2 fun i => (quasiIsoAt_iff_isIso_homologyMap ψ i).2 ?_), fun h =>
      CobordismGeneral.Localisation.isInvertibleEdge_mk'
        (isInvertibleEdge_derivedOfFibrant_app A (ComposableArrows.mk₁ φ) h)⟩
  have := (isInvertibleEdge_iff_isIso_class e).1 h
  refine (RightCompleteness.isIso_homologyAt_iff e (φ := ψ) ?_ i).1 inferInstance
  exact DerivedRectification.simplex_one_ext (funext fun j => by fin_cases j <;> rfl) HEq.rfl

/-- Multiplication by a rational number on the rational numbers in degree `0` goes to an invertible
edge exactly when the number is not zero. -/
theorem isInvertibleEdge_smul_iff (a : ℚ)
    (M : (IsFibrantComplex (ModuleCat.{0} ℚ)).FullSubcategory)
    (hM : M.obj = (single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℚ ℚ)) :
    IsInvertibleEdge (SSet.Edge.mk' ((derivedOfFibrant (ModuleCat.{0} ℚ)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (a • 𝟙 M)))) ↔ a ≠ 0 := by
  rw [isInvertibleEdge_derivedOfFibrant_iff]
  refine ⟨fun h ha => ?_, fun ha => ?_⟩
  · subst ha
    have h₀ : QuasiIso (0 : M.obj ⟶ M.obj) := by simpa using h
    have h₁ : IsIso (homologyMap (0 : M.obj ⟶ M.obj) 0) := inferInstance
    rw [homologyMap_zero] at h₁
    have h₂ : IsZero (M.obj.homology 0) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← IsIso.hom_inv_id (0 : M.obj.homology 0 ⟶ M.obj.homology 0), zero_comp])
    rw [hM] at h₂
    exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero
      ((singleObjHomologySelfIso (ComplexShape.down ℤ) 0 (ModuleCat.of ℚ ℚ)).isZero_iff.1 h₂))
  · have : IsIso (a • 𝟙 M) := ⟨a⁻¹ • 𝟙 M, by simp [smul_smul, ha], by simp [smul_smul, ha]⟩
    have : IsIso (a • 𝟙 M).hom := inferInstanceAs (IsIso ((IsFibrantComplex _).ι.map (a • 𝟙 M)))
    infer_instance

/-- Complexes that are not zero may become zero: for the identity of the rational numbers, as a
complex in degrees `1` and `0`, even the zero endomorphism goes to an invertible edge. -/
theorem exists_isInvertibleEdge_zero : ∃ M : (IsFibrantComplex (ModuleCat.{0} ℚ)).FullSubcategory,
    ¬ IsZero M.obj ∧ IsInvertibleEdge (SSet.Edge.mk' ((derivedOfFibrant (ModuleCat.{0} ℚ)).app
      (op ⦋1⦌) (ComposableArrows.mk₁ (0 : M ⟶ M)))) := by
  let I := ModuleCat.of ℚ ℚ
  refine ⟨⟨double (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl,
    DerivedGeometry.isFibrantComplex_of_isField (Field.toIsField ℚ) _⟩, fun h => ?_,
    (isInvertibleEdge_derivedOfFibrant_iff _).2 ((quasiIso_iff _).2 fun i =>
      (quasiIsoAt_iff_exactAt _ i (acyclic_double_id I i)).2 (acyclic_double_id I i))⟩
  have h₁ : IsZero I := ((eval _ _ 1).map_isZero h).of_iso
    (doubleXIso₀ (𝟙 I) (c := ComplexShape.down ℤ) (i₀ := 1) (i₁ := 0) rfl).symm
  exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero h₁)

variable (A) in
/-- The derived infinity-category is the localisation of the category of fibrant complexes at the
quasi-isomorphisms. -/
theorem isLocalization_derivedOfFibrant :
    IsLocalization (derivedOfFibrant A)
      {e | QuasiIso (e : ComposableArrows (IsFibrantComplex A).FullSubcategory 1).hom.hom} :=
  isLocalization_of_isLocalizationAt_mem (isLocalizationAt_derivedOfFibrant A)

variable (A) in
/-- The inclusion of the derived infinity-category of a Grothendieck abelian category in the
differential graded nerve of all complexes has a left adjoint. -/
theorem exists_isLeftAdjoint_inclusion [IsGrothendieckAbelian.{w} A] :
    ∃ L : dgNerve ℤ (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLeftAdjoint L
        (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).ι :=
  FurtherNotions.DerivedReflection.exists_isLeftAdjoint_ι.{w} A

/-- For each left adjoint `L` of the inclusion, the composite of the map from the nerve of the
category of all complexes to their differential graded nerve with `L` is the localisation at the
quasi-isomorphisms, and its restriction to the fibrant complexes is `derivedOfFibrant`. -/
theorem isLocalization_leftAdjoint [IsGrothendieckAbelian.{w} A]
    (L : dgNerve ℤ (ChainComplex A ℤ) ⟶ derivedInfinityCategory A)
    (hL : IsLeftAdjoint L
      (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).ι) :
    IsLocalization (nerveMap (EnrichedDGCategory.chainMapCycles A) ≫
        nerveToDGNerve ℤ (ChainComplex A ℤ) ≫ L)
      {e | QuasiIso (e : ComposableArrows (ChainComplex A ℤ) 1).hom} ∧
    AreNaturallyEquivalent (nerveMap (IsFibrantComplex A).ι ≫
      nerveMap (EnrichedDGCategory.chainMapCycles A) ≫
        nerveToDGNerve ℤ (ChainComplex A ℤ) ≫ L) (derivedOfFibrant A) :=
  ⟨FurtherNotions.DerivedReflection.isLocalization_chains_comp.{w} hL,
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (FurtherNotions.DerivedReflection.natEquiv_fibrant_comp hL)⟩

/-- On a chain map between fibrant complexes the functor `H_0` is the map induced on homology. -/
theorem derivedHomologyZero_map (M N : (IsFibrantComplex A).FullSubcategory) (φ : M ⟶ N) :
    ComposableArrows.hom ((derivedHomologyZero A).app (op ⦋1⦌)
        ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) : ComposableArrows A 1) =
      homologyMap ((ChainComplex.cochainComplexEquivalence A).functor.map φ.hom) 0 := by
  exact congrArg (homologyMap · 0) (CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self _)

end DerivedCategorySanity

end InfinityCat
