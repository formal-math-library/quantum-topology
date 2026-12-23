import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Orthogonal generators of triangulated categories

Let `E i` be a family of objects that generate a triangulated category and have scalar
endomorphisms, no other maps to each other and no maps to proper shifts of each other. Then every
object is a finite direct sum of shifts of the `E i`. There is at most one t-structure whose heart
contains the `E i`, and they are the objects of the heart with scalar endomorphisms.
-/

open CategoryTheory Limits Pretriangulated Triangulated Opposite ZeroObject

namespace ComplementaryLemmas.OrthogonalGenerators

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {I : Type*} (E : I → C)

section Generation

variable {E} (hE : ObjectProperty.IsClassicalTriangulatedGenerator fun X ↦ ∃ i, Nonempty (X ≅ E i))
include hE

/-- An object without maps from the shifts of a family of generators is zero. -/
theorem isZero_of_generator {X : C} (h : ∀ i (n : ℤ) (f : E i ⟶ X⟦n⟧), f = 0) : IsZero X := by
  let P : ObjectProperty C := fun Y ↦ ∃ n : ℤ, Nonempty (Y ≅ X⟦n⟧)
  have : P.IsStableUnderShift ℤ := ⟨fun a ↦ ⟨fun Y ⟨n, ⟨e⟩⟩ ↦
    ⟨n + a, ⟨(shiftFunctor C a).mapIso e ≪≫ (shiftFunctorAdd C n a).symm.app X⟩⟩⟩⟩
  have : P.leftOrthogonal.IsStableUnderRetracts := ⟨fun r h Y f hY ↦ by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, h (r.r ≫ f) hY, comp_zero]⟩
  have hP : P.leftOrthogonal X := by
    have h₁ := (ObjectProperty.triangEnvelope_le_iff (P := fun X ↦ ∃ i, Nonempty (X ≅ E i))
      (Q := P.leftOrthogonal)).2 fun Z ⟨i, ⟨e⟩⟩ Y f ⟨n, ⟨e'⟩⟩ ↦ by
        rw [← cancel_mono e'.hom, ← cancel_epi e.inv]
        exact (h i n _).trans (by simp)
    rw [hE] at h₁
    exact h₁ X trivial
  exact (IsZero.iff_id_eq_zero X).2 (hP (𝟙 X) ⟨0, ⟨((shiftFunctorZero C ℤ).app X).symm⟩⟩)

/-- A map that is bijective on the maps from the shifts of a family of generators is invertible. -/
theorem isIso_of_generator {X Y : C} (f : X ⟶ Y)
    (h : ∀ i (n : ℤ), Function.Bijective fun g : E i ⟶ X⟦n⟧ ↦ g ≫ (shiftFunctor C n).map f) :
    IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_generator hE fun i n u ↦ ?_)
  have h₁ := ((preadditiveCoyoneda.obj (op (E i))).mem_homologicalKernel_trW_iff f).2 fun n ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (h i n)
  have h₂ :=
    ((preadditiveCoyoneda.obj (op (E i))).homologicalKernel.trW_iff_of_distinguished _ hT).1 h₁
  exact ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 (h₂ n)) u

end Generation

section Finite

variable (k : Type*) [Field k] [Linear k C]

/-- The objects `X` with finitely many independent maps from the `E i` to the shifts of `X`. -/
def finiteHoms : ObjectProperty C := fun X ↦
  (∀ i (n : ℤ), Module.Finite k (E i ⟶ X⟦n⟧)) ∧ {p : I × ℤ | ∃ f : E p.1 ⟶ X⟦p.2⟧, f ≠ 0}.Finite

variable {k E}

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- If the maps to the shifts of `X` inject into those to the shifts of `Y`, then `X` has finitely
many of them if `Y` has. -/
theorem finiteHoms_of_injective {X Y : C} (hY : finiteHoms E k Y) {σ : ℤ → ℤ}
    (hσ : Function.Injective σ) (φ : ∀ n : ℤ, X⟦n⟧ ⟶ Y⟦σ n⟧)
    (h : ∀ i n (f : E i ⟶ X⟦n⟧), f ≫ φ n = 0 → f = 0) : finiteHoms E k X := by
  refine ⟨fun i n ↦ ?_, ?_⟩
  · have := hY.1 i (σ n)
    exact Module.Finite.of_injective (Linear.rightComp k (E i) (φ n))
      ((injective_iff_map_eq_zero _).2 fun f hf ↦ h i n f hf)
  · refine (hY.2.preimage ((Function.injective_id.prodMap hσ).injOn)).subset ?_
    rintro ⟨i, n⟩ ⟨f, hf⟩
    exact ⟨f ≫ φ n, fun h₀ ↦ hf (h i n f h₀)⟩

instance : (finiteHoms E k).IsStableUnderShift ℤ :=
  ⟨fun a ↦ ⟨fun _ hX ↦ finiteHoms_of_injective hX (add_right_injective a)
    (fun n ↦ (shiftFunctorAdd C a n).inv.app _) fun _ _ f hf ↦ by
      rwa [← cancel_mono ((shiftFunctorAdd C a _).inv.app _), zero_comp]⟩⟩

instance : (finiteHoms E k).IsStableUnderRetracts :=
  ⟨fun r hY ↦ finiteHoms_of_injective hY Function.injective_id
    (fun n ↦ (shiftFunctor C n).map r.i) fun i n f hf ↦ by
    rw [← Category.comp_id f, ← (shiftFunctor C n).map_id, ← r.retract, Functor.map_comp,
      ← Category.assoc, hf, zero_comp]⟩

instance : (finiteHoms E k).ContainsZero :=
  have h (p : I × ℤ) (f : E p.1 ⟶ (0 : C)⟦p.2⟧) : f = 0 :=
    (Functor.map_isZero (shiftFunctor C p.2) (isZero_zero C)).eq_of_tgt f 0
  ⟨0, isZero_zero C, fun i n ↦
    have : Subsingleton (E i ⟶ (0 : C)⟦n⟧) := ⟨fun f g ↦ (h (i, n) f).trans (h (i, n) g).symm⟩
    inferInstance, by
      convert Set.finite_empty
      exact Set.eq_empty_of_forall_notMem fun p ⟨f, hf⟩ ↦ hf (h p f)⟩

instance : (finiteHoms E k).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    have hT' (i : I) (n : ℤ) (f : E i ⟶ T.obj₂⟦n⟧) (hf : f ≫ (shiftFunctor C n).map T.mor₂ = 0) :
        ∃ g : E i ⟶ T.obj₁⟦n⟧, f = g ≫ (shiftFunctor C n).map T.mor₁ := by
      obtain ⟨g, hg⟩ := (ShortComplex.ab_exact_iff _).1
        ((preadditiveCoyoneda.obj (op (E i))).homologySequence_exact₂ T hT n) f hf
      exact ⟨g, hg.symm⟩
    refine ⟨fun i n ↦ ?_, (h₁.2.union h₃.2).subset ?_⟩
    · have := h₁.1 i n
      have := h₃.1 i n
      have := isNoetherian_of_range_eq_ker
        (Linear.rightComp k (E i) ((shiftFunctor C n).map T.mor₁))
        (Linear.rightComp k (E i) ((shiftFunctor C n).map T.mor₂)) (le_antisymm ?_ fun f hf ↦ ?_)
      · infer_instance
      · rintro _ ⟨g, rfl⟩
        change (g ≫ (shiftFunctor C n).map T.mor₁) ≫ (shiftFunctor C n).map T.mor₂ = 0
        rw [Category.assoc, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero,
          comp_zero]
      · obtain ⟨g, rfl⟩ := hT' i n f hf
        exact ⟨g, rfl⟩
    · rintro ⟨i, n⟩ ⟨f, hf⟩
      by_cases hf' : f ≫ (shiftFunctor C n).map T.mor₂ = 0
      · obtain ⟨g, rfl⟩ := hT' i n f hf'
        exact .inl ⟨g, fun hg ↦ hf (by rw [hg, zero_comp])⟩
      · exact .inr ⟨_, hf'⟩

instance : (finiteHoms E k).IsTriangulated where

end Finite

/-- The identity of a finite direct sum is the sum of the projections to the summands. -/
theorem biproduct_total {D J : Type*} [Category* D] [Preadditive D] [Fintype J] (F : J → D)
    [HasBiproduct F] : ∑ a, biproduct.π F a ≫ biproduct.ι F a = 𝟙 (⨁ F) := by
  classical
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun a _ ha ↦ by
    rw [biproduct.ι_π_ne_assoc F ha.symm, zero_comp]]
  simp

section Decomposition

variable {k : Type*} [Field k] [Linear k C] {E}
  (hE : ObjectProperty.IsClassicalTriangulatedGenerator fun X ↦ ∃ i, Nonempty (X ≅ E i))
  (h₁ : ∀ i (f : E i ⟶ E i), ∃ c : k, f = c • 𝟙 (E i))
  (h₂ : ∀ i j (n : ℤ), i ≠ j ∨ n ≠ 0 → ∀ f : E i ⟶ (E j)⟦n⟧, f = 0)
include hE h₁ h₂

/-- Every object has finitely many independent maps from an orthogonal family of generators to its
shifts. -/
theorem finiteHoms_of_generator (X : C) : finiteHoms E k X := by
  have h (j : I) : finiteHoms E k (E j) := by
    refine ⟨fun i n ↦ ?_, (Set.finite_singleton (j, (0 : ℤ))).subset ?_⟩
    · by_cases hn : i ≠ j ∨ n ≠ 0
      · have : Subsingleton (E i ⟶ (E j)⟦n⟧) :=
          ⟨fun f g ↦ (h₂ i j n hn f).trans (h₂ i j n hn g).symm⟩
        infer_instance
      · obtain ⟨rfl, rfl⟩ : i = j ∧ n = 0 := by simpa using hn
        let e := (shiftFunctorZero C ℤ).app (E i)
        refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ e.inv) fun f ↦ ?_
        obtain ⟨c, hc⟩ := h₁ i (f ≫ e.hom)
        exact ⟨c, by rw [← cancel_mono e.hom, hc]; simp⟩
    · rintro ⟨i, n⟩ ⟨f, hf⟩
      by_contra hn
      exact hf (h₂ i j n (by rwa [Set.mem_singleton_iff, Prod.ext_iff, not_and_or] at hn) f)
  have h' := (ObjectProperty.triangEnvelope_le_iff (P := fun X ↦ ∃ i, Nonempty (X ≅ E i))
    (Q := finiteHoms E k)).2 fun Z ⟨j, ⟨e⟩⟩ ↦ ObjectProperty.prop_of_iso _ e.symm (h j)
  rw [hE] at h'
  exact h' X trivial

/-- Every object is a finite direct sum of shifts of the members of an orthogonal family of
generators. -/
theorem exists_iso_biproduct (X : C) : ∃ (N : ℕ) (i : Fin N → I) (n : Fin N → ℤ),
    Nonempty (X ≅ ⨁ fun a ↦ (E (i a))⟦n a⟧) := by
  have hX := finiteHoms_of_generator hE h₁ h₂ X
  let P := {p : I × ℤ | ∃ f : E p.1 ⟶ X⟦p.2⟧, f ≠ 0}
  have : Finite P := hX.2.to_subtype
  have := Fintype.ofFinite P
  have (p : I × ℤ) : Module.Finite k (E p.1 ⟶ X⟦p.2⟧) := hX.1 p.1 p.2
  let b (p : I × ℤ) := Module.finBasis k (E p.1 ⟶ X⟦p.2⟧)
  let J := Σ p : P, Fin (Module.finrank k (E p.1.1 ⟶ X⟦p.1.2⟧))
  let κ (p : I × ℤ) : E p.1 ≅ (E p.1)⟦-p.2⟧⟦p.2⟧ := (shiftNegShift (E p.1) p.2).symm
  let F (a : J) := (E a.1.1.1)⟦-a.1.1.2⟧
  have (a : J) : ∃ u : F a ⟶ X, (κ a.1).hom ≫ (shiftFunctor C a.1.1.2).map u = b a.1 a.2 := by
    obtain ⟨u, hu⟩ := (shiftFunctor C a.1.1.2).map_surjective ((κ a.1).inv ≫ b a.1 a.2)
    exact ⟨u, by rw [hu, Iso.hom_inv_id_assoc]⟩
  choose u hu using this
  have : IsIso (biproduct.desc u) := isIso_of_generator hE _ fun i n ↦ by
    constructor
    · suffices h : ∀ g : E i ⟶ (⨁ F)⟦n⟧,
          g ≫ (shiftFunctor C n).map (biproduct.desc u) = 0 → g = 0 by
        intro g g' hg
        exact sub_eq_zero.1 (h _ (by rw [Preadditive.sub_comp, sub_eq_zero]; exact hg))
      intro g hg
      have hF (a : J) (ha : a.1.1 ≠ (i, n)) : g ≫ (shiftFunctor C n).map (biproduct.π F a) = 0 := by
        rw [← cancel_mono ((shiftFunctorAdd C (-a.1.1.2) n).inv.app (E a.1.1.1)), zero_comp]
        refine h₂ i _ _ ?_ _
        by_contra! h
        exact ha (Prod.ext h.1.symm (by omega))
      have hg' : g = ∑ a, (g ≫ (shiftFunctor C n).map (biproduct.π F a)) ≫
          (shiftFunctor C n).map (biproduct.ι F a) := by
        have h := congrArg (fun f : ⨁ F ⟶ ⨁ F ↦ g ≫ (shiftFunctor C n).map f) (biproduct_total F)
        simpa only [Functor.map_sum, Preadditive.comp_sum, Functor.map_comp,
          CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc] using h.symm
      by_cases hp : (i, n) ∈ P
      · have hd (j) : ∃ d : k, g ≫ (shiftFunctor C n).map (biproduct.π F ⟨⟨(i, n), hp⟩, j⟩) =
            d • (κ (i, n)).hom := by
          obtain ⟨d, hd⟩ := h₁ i
            (g ≫ (shiftFunctor C n).map (biproduct.π F ⟨⟨(i, n), hp⟩, j⟩) ≫ (κ (i, n)).inv)
          exact ⟨d, by rw [← cancel_mono (κ (i, n)).inv, Category.assoc, hd]; simp⟩
        choose d hd using hd
        have hv {Y : C} (v : ⨁ F ⟶ Y) : g ≫ (shiftFunctor C n).map v =
            ∑ j, d j • (κ (i, n)).hom ≫
              (shiftFunctor C n).map (biproduct.ι F ⟨⟨(i, n), hp⟩, j⟩ ≫ v) := by
          rw [hg', Preadditive.sum_comp, Fintype.sum_sigma,
            Finset.sum_eq_single_of_mem ⟨(i, n), hp⟩ (Finset.mem_univ _)]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hd, Category.assoc, Linear.smul_comp, Functor.map_comp]
          · intro p _ hp'
            exact Finset.sum_eq_zero fun j _ ↦ by
              rw [hF ⟨p, j⟩ fun h ↦ hp' (Subtype.ext h), zero_comp, zero_comp]
        have h₀ : ∑ j, d j • b (i, n) j = 0 := by
          rw [← hg, hv]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [biproduct.ι_desc]
          exact congrArg (d j • ·) (hu ⟨⟨(i, n), hp⟩, j⟩).symm
        have hd₀ := Fintype.linearIndependent_iff.1 (b (i, n)).linearIndependent d h₀
        rw [← Category.comp_id g, ← CategoryTheory.Functor.map_id, hv]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hd₀ j, zero_smul]
      · rw [hg']
        exact Finset.sum_eq_zero fun a _ ↦ by rw [hF a fun h ↦ hp (h ▸ a.1.2), zero_comp]
    · intro h
      by_cases hp : (i, n) ∈ P
      · refine ⟨∑ j, (b (i, n)).repr h j • (κ (i, n)).hom ≫
          (shiftFunctor C n).map (biproduct.ι F ⟨⟨(i, n), hp⟩, j⟩), ?_⟩
        refine Eq.trans ?_ ((b (i, n)).sum_repr h)
        dsimp only
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Linear.smul_comp, Category.assoc, ← Functor.map_comp, biproduct.ι_desc]
        exact congrArg ((b (i, n)).repr h j • ·) (hu ⟨⟨(i, n), hp⟩, j⟩)
      · exact ⟨0, zero_comp.trans (by by_contra h'; exact hp ⟨h, Ne.symm h'⟩)⟩
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨N, fun a ↦ (e.symm a).1.1.1, fun a ↦ -(e.symm a).1.1.2,
    ⟨(asIso (biproduct.desc u)).symm ≪≫ biproduct.whiskerEquiv e fun a ↦
      eqToIso (by simp only [Equiv.symm_apply_apply]; rfl)⟩⟩

/-- The lower half of a t-structure whose heart contains an orthogonal family of generators. -/
theorem le_iff_of_heart {t : TStructure C} (ht : ∀ i, t.heart (E i)) (n : ℤ) (X : C) :
    t.le n X ↔ ∀ i m, n < -m → ∀ f : X ⟶ (E i)⟦m⟧, f = 0 := by
  refine ⟨fun h i m hm f ↦ ?_, fun h ↦ ?_⟩
  · have : t.IsLE X n := ⟨h⟩
    have : t.IsGE ((E i)⟦m⟧) (-m) := ⟨t.ge_shift 0 m (-m) (by omega) _ (ht i).2⟩
    exact t.zero f n (-m) hm
  · obtain ⟨N, i, m, ⟨e⟩⟩ := exists_iso_biproduct hE h₁ h₂ X
    refine (t.le n).prop_of_iso e.symm ?_
    have := (t.isLE_iff_orthogonal n (n + 1) rfl (⨁ fun a ↦ (E (i a))⟦m a⟧)).2 fun Y f hY ↦ by
      refine biproduct.hom_ext' _ _ fun a ↦ ?_
      rw [comp_zero]
      by_cases hm : n < -m a
      · have hπ := h (i a) (m a) hm (e.hom ≫ biproduct.π _ a)
        rw [← comp_zero (f := e.hom), cancel_epi] at hπ
        have hι := biproduct.ι_π_self (fun a ↦ (E (i a))⟦m a⟧) a
        rw [← Category.id_comp (biproduct.ι _ a ≫ f), ← hι, hπ, comp_zero, zero_comp]
      · have : t.IsLE ((E (i a))⟦m a⟧) (-m a) := ⟨t.le_shift 0 (m a) (-m a) (by omega) _ (ht _).1⟩
        exact t.zero _ (-m a) (n + 1) (by omega)
    exact t.le_of_isLE _ n

/-- There is at most one t-structure whose heart contains an orthogonal family of generators. -/
theorem eq_of_heart {t t' : TStructure C} (ht : ∀ i, t.heart (E i)) (ht' : ∀ i, t'.heart (E i)) :
    t = t' := by
  have hle : t.le = t'.le := funext fun n ↦ funext fun X ↦ propext <|
    (le_iff_of_heart hE h₁ h₂ ht n X).trans (le_iff_of_heart hE h₁ h₂ ht' n X).symm
  have hge : t.ge = t'.ge := funext fun n ↦ funext fun X ↦ propext <| by
    have h (s : TStructure C) : s.ge n X ↔ ∀ (Y : C) (f : Y ⟶ X), s.le (n - 1) Y → f = 0 :=
      (show s.ge n X ↔ s.IsGE X n from ⟨fun h ↦ ⟨h⟩, fun h ↦ h.ge⟩).trans <|
        (s.isGE_iff_orthogonal (n - 1) n (by omega) X).trans
          ⟨fun h Y f hY ↦ h Y f ⟨hY⟩, fun h Y f hY ↦ h Y f hY.le⟩
    rw [h, h, hle]
  cases t
  cases t'
  dsimp only at hle hge
  subst hle hge
  rfl

/-- An object of the heart with scalar endomorphisms belongs to the family. -/
theorem exists_iso_of_heart {t : TStructure C} (ht : ∀ i, t.heart (E i)) {X : C} (hX : t.heart X)
    (h : Function.Bijective fun c : k ↦ c • 𝟙 X) : ∃ i, Nonempty (X ≅ E i) := by
  obtain ⟨N, i, m, ⟨e⟩⟩ := exists_iso_biproduct hE h₁ h₂ X
  let F (a : Fin N) := (E (i a))⟦m a⟧
  have hX₀ : 𝟙 X ≠ 0 := fun h₀ ↦ one_ne_zero (h.1 (a₁ := (1 : k)) (a₂ := 0) (by simp [h₀]))
  obtain ⟨a, ha⟩ : ∃ a, e.hom ≫ biproduct.π F a ≫ biproduct.ι F a ≫ e.inv ≠ 0 := by
    by_contra! h'
    refine hX₀ ?_
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, ← biproduct_total F, Preadditive.comp_sum,
      Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun a _ ↦ by simpa using h' a
  obtain ⟨c, hc⟩ := h.2 (e.hom ≫ biproduct.π F a ≫ biproduct.ι F a ≫ e.inv)
  dsimp only at hc
  have hcc : c * c = c := h.1 <| by
    have h' : (c • 𝟙 X) ≫ (c • 𝟙 X) = c • 𝟙 X := by
      rw [hc]
      simp
    simpa [mul_smul] using h'
  have hc₁ : c = 1 := by
    refine (mul_eq_left₀ fun hc₀ ↦ ha ?_).1 hcc
    rw [← hc, hc₀, zero_smul]
  let e' : X ≅ F a :=
    { hom := e.hom ≫ biproduct.π F a
      inv := biproduct.ι F a ≫ e.inv
      hom_inv_id := by rw [Category.assoc, ← hc, hc₁, one_smul]
      inv_hom_id := by simp }
  have : t.IsLE X (-m a) :=
    ⟨(t.le _).prop_of_iso e'.symm (t.le_shift 0 _ _ (by omega) _ (ht _).1)⟩
  have : t.IsGE X (-m a) :=
    ⟨(t.ge _).prop_of_iso e'.symm (t.ge_shift 0 _ _ (by omega) _ (ht _).2)⟩
  have : t.IsLE X 0 := ⟨hX.1⟩
  have : t.IsGE X 0 := ⟨hX.2⟩
  have hm : m a = 0 := by
    by_contra hm
    refine hX₀ ((IsZero.iff_id_eq_zero X).1 ?_)
    rcases lt_or_gt_of_ne hm with hm | hm
    · exact t.isZero X 0 (-m a) (by omega)
    · exact t.isZero X (-m a) 0 (by omega)
  exact ⟨i a, ⟨e' ≪≫ (shiftFunctorZero' C (m a) hm).app _⟩⟩

end Decomposition

end ComplementaryLemmas.OrthogonalGenerators
