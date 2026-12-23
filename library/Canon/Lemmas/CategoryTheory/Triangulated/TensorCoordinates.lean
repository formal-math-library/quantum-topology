import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Vectors in tensor products of coproducts of one object

An object with vectors that have the universal property of a coproduct has coordinates.  Maps from a
compact object to the value of a functor that keeps coproducts are determined by their coordinates.
So vectors in tensor products of two such objects are determined by products of coordinates.

## Main results

* `CategoryTheory.Triangulated.exists_eq_sum_of_coordinates`,
  `CategoryTheory.Triangulated.eq_zero_of_finite_coordinates`,
  `CategoryTheory.Triangulated.eq_zero_of_coordinates`: values of functors.
* `CategoryTheory.Triangulated.eq_zero_of_tensor_coordinates`: tensor products.
-/

universe w

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.Triangulated.CompactThick

namespace CategoryTheory.Triangulated

/-- Vectors that determine the maps out of an object make it a coproduct. -/
theorem nonempty_isColimit_of_bijective {C ι : Type*} [Category* C] {U A : C} {c : ι → (U ⟶ A)}
    (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g) :
    Nonempty (IsColimit (Cofan.mk A c)) :=
  ⟨Cofan.IsColimit.mk _ (fun t => ((hc t.pt).2 t.inj).choose)
    (fun t j => congrFun ((hc t.pt).2 t.inj).choose_spec j) fun t _ hm => (hc t.pt).1
      (funext fun j => (hm j).trans (congrFun ((hc t.pt).2 t.inj).choose_spec j).symm)⟩

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- **Maps from a compact object** to the value of a functor that keeps coproducts, at an object
with coordinates, are finite sums. -/
theorem exists_eq_sum_of_coordinates {ι : Type w} {T : C ⥤ D}
    [PreservesColimitsOfShape (Discrete ι) T] {K : D} (hK : factorsFiniteSums.{w} D K)
    {U A : C} {c : ι → (U ⟶ A)} (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g)
    (v : K ⟶ T.obj A) :
    ∃ (F : Finset ι) (a : ι → (K ⟶ T.obj U)), v = ∑ i ∈ F, a i ≫ T.map (c i) := by
  obtain ⟨hs⟩ := nonempty_isColimit_of_bijective hc
  have hs' := isColimitCofanMkObjOfIsColimit T (fun _ : ι => U) c hs
  have : HasCoproduct fun _ : ι => T.obj U := ⟨_, hs'⟩
  let e : T.obj A ≅ ∐ fun _ : ι => T.obj U := hs'.coconePointUniqueUpToIso (colimit.isColimit _)
  have he (i : ι) : Sigma.ι (fun _ : ι => T.obj U) i ≫ e.inv = T.map (c i) :=
    hs'.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨i⟩
  obtain ⟨F, hF⟩ := hK _ (v ≫ e.hom)
  refine ⟨F, fun i => v ≫ e.hom ≫ sigmaProj _ i, ?_⟩
  rw [← cancel_mono e.hom, ← hF, sigmaRestrict, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he]
  simp

variable [Preadditive C]

/-- They are determined by finitely many coordinates at a time. -/
theorem eq_zero_of_finite_coordinates {ι : Type w} {T : C ⥤ D} [T.Additive]
    [PreservesColimitsOfShape (Discrete ι) T] {K : D} (hK : factorsFiniteSums.{w} D K)
    {U A : C} {c : ι → (U ⟶ A)} (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g)
    {v : K ⟶ T.obj A} (h : ∀ (F : Finset ι), ∀ i ∈ F, ∃ (Q : C) (α : A ⟶ Q),
      (∀ j ∈ F, j ≠ i → c j ≫ α = 0) ∧ Mono (T.map (c i ≫ α)) ∧ v ≫ T.map α = 0) : v = 0 := by
  obtain ⟨F, a, rfl⟩ := exists_eq_sum_of_coordinates hK hc v
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨Q, α, h1, h2, h3⟩ := h F i hi
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_] at h3
  · rw [Category.assoc, ← T.map_comp] at h3
    rw [(cancel_mono (T.map (c i ≫ α))).1 (h3.trans zero_comp.symm), zero_comp]
  · rw [Category.assoc, ← T.map_comp, h1 j hj hji, T.map_zero, comp_zero]

/-- They are determined by their coordinates. -/
theorem eq_zero_of_coordinates {ι : Type w} {T : C ⥤ D} [T.Additive]
    [PreservesColimitsOfShape (Discrete ι) T] {K : D} (hK : factorsFiniteSums.{w} D K)
    {U A : C} {c : ι → (U ⟶ A)} (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g)
    {Q : ι → C} {α : ∀ i, A ⟶ Q i} (hα : ∀ i j, i ≠ j → c j ≫ α i = 0)
    (hα' : ∀ i, Mono (T.map (c i ≫ α i))) {v : K ⟶ T.obj A} (hv : ∀ i, v ≫ T.map (α i) = 0) :
    v = 0 :=
  eq_zero_of_finite_coordinates hK hc fun _ i _ =>
    ⟨Q i, α i, fun j _ h => hα i j h.symm, hα' i, hv i⟩

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- **Vectors in a tensor product** of two objects with coordinates are determined by the products
of coordinates. -/
theorem eq_zero_of_tensor_coordinates {ι κ : Type w}
    (hι : ∀ M : C, PreservesColimitsOfShape (Discrete ι) (tensorRight M))
    (hκ : ∀ M : C, PreservesColimitsOfShape (Discrete κ) (tensorLeft M)) {K : C}
    (hK : factorsFiniteSums.{w} C K) {U A B Q : C} {c : ι → (U ⟶ A)}
    (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g) {d : κ → (U ⟶ B)}
    (hd : ∀ Q, Function.Bijective fun (g : B ⟶ Q) i => d i ≫ g) {o : U ⟶ Q} [IsIso o]
    {α : ι → (A ⟶ Q)} (hα : ∀ i j, i ≠ j → c j ≫ α i = 0) (hα' : ∀ i, c i ≫ α i = o)
    {β : κ → (B ⟶ Q)} (hβ : ∀ i j, i ≠ j → d j ≫ β i = 0) (hβ' : ∀ i, d i ≫ β i = o)
    {v : K ⟶ A ⊗ B} (hv : ∀ i j, v ≫ (α i ⊗ₘ β j) = 0) : v = 0 := by
  have := hι B
  have := hκ Q
  refine eq_zero_of_coordinates (T := tensorRight B) hK hc hα (fun i => ?_) fun i => ?_
  · rw [hα']
    infer_instance
  · refine eq_zero_of_coordinates (T := tensorLeft Q) hK hd hβ (fun j => ?_) fun j => ?_
    · rw [hβ']
      infer_instance
    · exact (Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) (tensorHom_def _ _).symm).trans (hv i j))

end CategoryTheory.Triangulated

end
