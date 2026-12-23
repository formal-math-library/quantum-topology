import Canon.Lemmas.Algebra.Module.FiniteOfInjective
import Canon.Lemmas.CategoryTheory.Triangulated.BrownRepresentability
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Finitely generated values of homological functors

Let `H` be a homological functor that preserves coproducts from a compactly generated triangulated
category to modules over a noetherian ring, with finitely generated values at the generators.  Maps
from the values of `H` to an injective module are represented by an object, and maps to a sum of
injective modules by the coproduct of these objects.  So the value at `X` is finitely generated if
every map from `X` to such a coproduct factors through finitely many summands.

## Main results

* `CategoryTheory.Triangulated.finite_obj_of_factors`
-/

universe w v u

open CategoryTheory Limits Pretriangulated Opposite

namespace CategoryTheory.Triangulated

open CompactThick

/-- Maps from the values of a coproduct preserving functor to a module send coproducts to
products. -/
theorem sendsCoproducts_mapsTo {C : Type u} [Category.{v} C] {A : Type w} [Ring A]
    (H : C ⥤ ModuleCat.{w} A) [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]
    (I : ModuleCat.{w} A) : SendsCoproducts.{w} (H.op ⋙ preadditiveYoneda.obj I) :=
  fun J Y _ => by
    let hc := isColimitOfPreserves H (coproductIsCoproduct Y)
    exact ⟨fun x y hxy => hc.hom_ext fun ⟨j⟩ => congrFun hxy j, fun x =>
      ⟨hc.desc ⟨I, Discrete.natTrans fun ⟨j⟩ => x j⟩, funext fun j => hc.fac _ ⟨j⟩⟩⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A : Type w} [Ring A]
  (H : C ⥤ ModuleCat.{w} A)

/-- Maps from the values of a homological functor to an injective module are cohomological. -/
theorem isCohomological_mapsToInjective [H.IsHomological] (I : ModuleCat.{w} A) [Injective I] :
    IsCohomological (H.op ⋙ preadditiveYoneda.obj I) := fun T hT x hx => by
  have h := H.map_distinguished_exact T hT
  exact ⟨h.descToInjective x hx, h.comp_descToInjective x hx⟩

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C] [IsNoetherianRing A]
  [H.IsHomological] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {ι : Type w} (G : ι → C)

include G in
/-- **Maps to a sum of injective modules** are represented by a coproduct, if the values at the
generators are finitely generated. -/
theorem exists_representation_sum (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hfin : ∀ i (n : ℤ), Module.Finite A (H.obj ((G i)⟦n⟧))) (I : ℕ → Type w)
    [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)] (hI : ∀ n, Module.Injective A (I n)) :
    ∃ (E : ULift.{w} ℕ → C) (ε : H.obj (∐ E) ⟶ ModuleCat.of A (Π₀ n, I n)),
      (∀ X, Function.Bijective fun f : X ⟶ ∐ E => H.map f ≫ ε) ∧
        ∀ j n, j.down ≠ n → H.map (Sigma.ι E j) ≫ ε ≫ ModuleCat.ofHom (DFinsupp.lapply n) = 0 := by
  classical
  have hI' (n : ℕ) : Injective (ModuleCat.of A (I n)) :=
    have := hI n
    Module.injective_object_of_injective_module A (I n)
  have : Injective (ModuleCat.of A (Π₀ n, I n)) :=
    have := Module.Injective.dfinsupp I hI
    Module.injective_object_of_injective_module A _
  have h (j : ULift.{w} ℕ) : ∃ (E : C) (e : H.obj E ⟶ ModuleCat.of A (I j.down)), ∀ X,
      Function.Bijective fun f : X ⟶ E => H.map f ≫ e :=
    exists_universalElement (K := H.op ⋙ preadditiveYoneda.obj (ModuleCat.of A (I j.down))) G
      (isCohomological_mapsToInjective H _) (sendsCoproducts_mapsTo H _) hG hdetect
  choose E e he using h
  let S := ModuleCat.of A (Π₀ n, I n)
  let π (n : ℕ) : S ⟶ ModuleCat.of A (I n) := ModuleCat.ofHom (DFinsupp.lapply n)
  let σ (n : ℕ) : ModuleCat.of A (I n) ⟶ S := ModuleCat.ofHom (DFinsupp.lsingle n)
  have hσ (n) : σ n ≫ π n = 𝟙 _ := by ext x; exact DFinsupp.single_eq_same
  have hσ' {m n : ℕ} (h : m ≠ n) : σ m ≫ π n = 0 := by ext x; exact DFinsupp.single_eq_of_ne h.symm
  let hc := isColimitOfPreserves H (coproductIsCoproduct E)
  obtain ⟨ε, hε⟩ : ∃ ε : H.obj (∐ E) ⟶ S, ∀ j, H.map (Sigma.ι E j) ≫ ε = e j ≫ σ j.down :=
    ⟨hc.desc ⟨S, Discrete.natTrans fun ⟨j⟩ => e j ≫ σ j.down⟩, fun j => hc.fac _ ⟨j⟩⟩
  have hπ (j) : ε ≫ π j.down = H.map (sigmaProj E j) ≫ e j := hc.hom_ext fun ⟨i⟩ => by
    show H.map (Sigma.ι E i) ≫ ε ≫ π j.down =
      H.map (Sigma.ι E i) ≫ H.map (sigmaProj E j) ≫ e j
    rw [reassoc_of% hε, ← H.map_comp_assoc]
    by_cases hij : i = j
    · subst hij
      rw [hσ, Category.comp_id, ι_sigmaProj_self, H.map_id, Category.id_comp]
    · rw [hσ' fun h => hij (ULift.down_injective h), ι_sigmaProj_of_ne _ hij, H.map_zero, comp_zero,
        zero_comp]
  refine ⟨E, ε, representedAt_of_generators (K := H.op ⋙ preadditiveYoneda.obj S) (ε := ε) G
    (isCohomological_mapsToInjective H _) (sendsCoproducts_mapsTo H _) hG hdetect fun i n =>
      ⟨fun f g hfg => ?_, fun φ => ?_⟩,
    fun j n h => by rw [reassoc_of% hε]; exact (congrArg (e j ≫ ·) (hσ' h)).trans comp_zero⟩
  · have hj (j) : f ≫ sigmaProj E j = g ≫ sigmaProj E j := (he j _).1 (by
      have h : H.map f ≫ ε = H.map g ≫ ε := hfg
      show H.map (f ≫ sigmaProj E j) ≫ e j = H.map (g ≫ sigmaProj E j) ≫ e j
      rw [H.map_comp, H.map_comp, Category.assoc, Category.assoc, ← hπ, reassoc_of% h])
    have hX := (factorsFiniteSums.{w} C).le_shift n _ (hG i)
    obtain ⟨s, hs⟩ := hX E f
    obtain ⟨t, ht⟩ := hX E g
    rw [← comp_sigmaRestrict_mono E (Finset.subset_union_left (s₂ := t)) hs,
      ← comp_sigmaRestrict_mono E (Finset.subset_union_right (s₁ := s)) ht]
    simp only [sigmaRestrict, Preadditive.comp_sum, reassoc_of% hj]
  · let φ' : H.obj ((G i)⟦n⟧) ⟶ S := φ
    have := hfin i n
    obtain ⟨s, hs⟩ := Module.finite_def.1 (hfin i n)
    let t : Finset ℕ := s.biUnion fun x => (φ' x : Π₀ n, I n).support
    have ht (x) {m : ℕ} (hm : m ∉ t) : (φ' x : Π₀ n, I n) m = 0 := by
      have h : (φ' ≫ π m).hom = 0 := LinearMap.ext_on hs fun y hy => by
        by_contra h3
        exact hm (Finset.mem_biUnion.2 ⟨y, hy, DFinsupp.mem_support_iff.2 h3⟩)
      exact LinearMap.congr_fun h x
    choose f hf using fun m : ℕ => (he ⟨m⟩ _).2 (φ' ≫ π m)
    refine ⟨∑ m ∈ t, f m ≫ Sigma.ι E ⟨m⟩, ?_⟩
    show H.map (∑ m ∈ t, f m ≫ Sigma.ι E ⟨m⟩) ≫ ε = φ'
    have h : ∑ m ∈ t, φ' ≫ π m ≫ σ m = φ' := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have h₁ : (∑ m ∈ t, φ' ≫ π m ≫ σ m).hom x =
          (∑ m ∈ t, DFinsupp.single m ((φ' x : Π₀ n, I n) m) : Π₀ n, I n) := by
        rw [ModuleCat.hom_sum, LinearMap.sum_apply]
        rfl
      refine h₁.trans (DFinsupp.ext fun m => ?_)
      rw [DFinsupp.finsetSum_apply]
      by_cases hm : m ∈ t
      · rw [Finset.sum_eq_single_of_mem m hm fun b _ hb => DFinsupp.single_eq_of_ne hb.symm]
        exact DFinsupp.single_eq_same
      · rw [Finset.sum_eq_zero fun b hb =>
          DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hb hm).symm]
        exact (ht x hm).symm
    refine Eq.trans ?_ h
    rw [H.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [H.map_comp, Category.assoc, hε, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ m) (hf m)

include G in
/-- **The value at an object is finitely generated** if the values at the generators are, and every
map from the object to a coproduct that receives only zero maps from objects with value zero
factors through finitely many summands. -/
theorem finite_obj_of_factors (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hfin : ∀ i (n : ℤ), Module.Finite A (H.obj ((G i)⟦n⟧))) {X : C}
    (hX : ∀ Y : ULift.{w} ℕ → C, (∀ Z, IsZero (H.obj Z) → ∀ f : Z ⟶ ∐ Y, f = 0) →
      ∀ f : X ⟶ ∐ Y, ∃ s : Finset (ULift.{w} ℕ), f ≫ sigmaRestrict Y s = f) :
    Module.Finite A (H.obj X) :=
  Module.Finite.of_forall_injective fun I _ _ hI f => by
    obtain ⟨E, ε, hε, hε'⟩ := exists_representation_sum H G hG hdetect hfin I hI
    obtain ⟨g, hg⟩ := (hε X).2 (ModuleCat.ofHom f)
    obtain ⟨s, hs⟩ := hX E (fun Z hZ h => (hε Z).1 (hZ.eq_of_src _ _)) g
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.image ULift.down)
    refine ⟨n, fun x => ?_⟩
    have h : H.map g ≫ ε ≫ ModuleCat.ofHom (DFinsupp.lapply n) = 0 := by
      rw [← hs, sigmaRestrict, Preadditive.comp_sum, H.map_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [H.map_comp, H.map_comp, Category.assoc, Category.assoc, hε' j n fun h =>
        hn (Finset.mem_image.2 ⟨j, hj, h⟩), comp_zero, comp_zero]
    rw [← Category.assoc] at h
    have h' := (congrArg (· ≫ ModuleCat.ofHom (DFinsupp.lapply n)) hg).symm.trans h
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') x

end CategoryTheory.Triangulated
