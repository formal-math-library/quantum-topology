/-
The category `C_A` is finite semisimple.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Retract
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# The category `C_A` of a datum in a fusion category is finite semisimple

Let `C` be a fusion category over an algebraically closed field.  A morphism of `C_A` has a
generalised inverse in `C`, whose average is one in `C_A`; so `C_A` is semisimple.  Averages of
morphisms through a simple object of `C` factor through one object, so finitely many objects of
`C_A` map non-trivially to all non-zero ones.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.exists_regular`: generalised inverses.
* `CrossingObject.exists_generators`: those finitely many objects.
* `CrossingObject.isSemisimple`, `CrossingObject.isFiniteAbelian`: the classes of `Canon.TensorCat.Basic` for `C_A`.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum.CrossingObject

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The morphism spaces of `C_A` are finite dimensional when those of `C` are. -/
theorem finite_hom [TensorCat.IsLocallyFinite k C] (X Y : D.CrossingObject) :
    Module.Finite k (X ⟶ Y) :=
  have := TensorCat.IsLocallyFinite.finite_hom (k := k) X.X Y.X
  inferInstanceAs (Module.Finite k (homSubmodule X Y))

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- Morphisms of `C_A` have generalised inverses in `C_A`. -/
theorem exists_regular {X Y : D.CrossingObject} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.1
  exact ⟨averageMap g, by rw [← averageMap_naturality f g f, hg, averageMap_eq_self]⟩

variable (D) in
/-- Finitely many objects of `C_A` detect, through their morphisms, the averages that pass
through `S` after a map from `T`. -/
theorem exists_finset_comp_averageMap_eq_zero (T S : C) :
    ∃ t : Finset D.CrossingObject, ∀ Y : D.CrossingObject,
      (∀ G ∈ t, ∀ f : G ⟶ Y, f = 0) → ∀ (j : T ⟶ Y.X) (p : Y.X ⟶ S) (q : S ⟶ Y.X),
        j ≫ (averageMap (p ≫ q)).1 = 0 := by
  classical
  obtain ⟨W, A, B, hAB⟩ := exists_averageMap_factor (D := D) S
  let v : (Σ X : D.CrossingObject, (T ⟶ X.X) × (X.X ⟶ S)) → (T ⟶ W) :=
    fun i => i.2.1 ≫ A i.1 i.2.2
  have := TensorCat.IsLocallyFinite.finite_hom (k := k) T W
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range v)).1
    (IsNoetherian.noetherian (Submodule.span k (Set.range v)))
  choose pre hpre using fun x : s => hs x.2
  refine ⟨Finset.univ.image fun x : s => (pre x).1, fun Y hY j p q => ?_⟩
  have hle : Submodule.span k (Set.range v) ≤ LinearMap.ker (Linear.rightComp k T (B Y q)) := by
    rw [hspan, Submodule.span_le]
    intro x hx
    have h := congrArg Subtype.val (hY _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨x, hx⟩))
      (averageMap ((pre ⟨x, hx⟩).2.2 ≫ q)))
    have e : v (pre ⟨x, hx⟩) = x := hpre ⟨x, hx⟩
    change x ≫ B Y q = 0
    rw [← e, Category.assoc, ← hAB]
    exact (congrArg _ h).trans comp_zero
  have h0 : (j ≫ A Y p) ≫ B Y q = 0 := hle (Submodule.subset_span ⟨⟨Y, j, p⟩, rfl⟩)
  rw [hAB, ← Category.assoc, h0]

variable (D) in
/-- Finitely many objects of `C_A` map non-trivially to each of its non-zero objects. -/
theorem exists_generators :
    ∃ t : Finset D.CrossingObject,
      ∀ Y : D.CrossingObject, 𝟙 Y ≠ 0 → ∃ G ∈ t, ∃ f : G ⟶ Y, f ≠ 0 := by
  classical
  obtain ⟨N, S, -, hS⟩ := TensorCat.IsMultifusion.finite_simples (k := k) (C := C)
  choose t ht using fun a b => exists_finset_comp_averageMap_eq_zero D (S b) (S a)
  refine ⟨Finset.univ.biUnion fun i : Fin N × Fin N => t i.1 i.2, fun Y hY => ?_⟩
  by_contra! hzero
  obtain ⟨n, T, ι, π, hT, hsum⟩ := SemisimpleAbelian.exists_cover_of_forall_bicone
    (fun Z : C => Simple Z) (TensorCat.exists_bicone_simple k) Y.X
  choose a e using fun l => hS (T l) (hT l)
  have key : ∀ b l, ((e b).some.inv ≫ ι b) ≫
      (averageMap ((π l ≫ (e l).some.hom) ≫ (e l).some.inv ≫ ι l)).1 = 0 := fun b l =>
    ht (a l) (a b) Y (fun G hG => hzero G
      (Finset.mem_biUnion.2 ⟨(a l, a b), Finset.mem_univ _, hG⟩)) _ _ _
  refine hY ?_
  have h1 : ∀ l, averageMap (π l ≫ ι l) = (0 : Y ⟶ Y) := fun l => by
    refine Subtype.ext ?_
    change _ = 0
    rw [← Category.id_comp (averageMap (π l ≫ ι l)).1, ← hsum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb := key b l
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.IsIso.comp_left_eq_zero] at hb
    rw [Category.assoc, hb, comp_zero]
  rw [← averageMap_eq_self (𝟙 Y), show (𝟙 Y : Y ⟶ Y).1 = 𝟙 Y.X from rfl, ← hsum]
  have h2 := map_sum (AddMonoidHom.mk' (averageMap : (Y.X ⟶ Y.X) → (Y ⟶ Y)) averageMap_add)
    (fun l => π l ≫ ι l) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at h2
  rw [h2]
  exact Finset.sum_eq_zero fun l _ => h1 l

omit [IsAlgClosed k] in
/-- `C_A` has finite biproducts and split idempotents. -/
theorem hasFiniteBiproducts_and_isIdempotentComplete :
    HasFiniteBiproducts D.CrossingObject ∧ IsIdempotentComplete D.CrossingObject :=
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := C)
  ⟨hasFiniteBiproducts, isIdempotentComplete⟩

variable (D)

/-- `C_A` is semisimple. -/
theorem isSemisimple : TensorCat.IsSemisimple D.CrossingObject :=
  have := (hasFiniteBiproducts_and_isIdempotentComplete (D := D)).2
  SemisimpleAbelian.isSemisimple_of_regular k exists_regular fun X => finite_hom X X

/-- `C_A` is a finite abelian category. -/
theorem isFiniteAbelian : TensorCat.IsFiniteAbelian k D.CrossingObject := by
  obtain ⟨hb, hi⟩ := hasFiniteBiproducts_and_isIdempotentComplete (D := D)
  obtain ⟨t, ht⟩ := exists_generators D
  exact SemisimpleAbelian.isFiniteAbelian_of_regular k exists_regular finite_hom
    (fun j : t => j.1) fun Y hY => by
      obtain ⟨G, hG, f, hf⟩ := ht Y hY
      exact ⟨⟨G, hG⟩, f, hf⟩

end DefectTQFT.SpecialOrbifoldDatum.CrossingObject

end
