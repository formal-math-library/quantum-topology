import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.RingTheory.ZPlusRing.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Matching bases forces matching duals

An isomorphism from a based ring to the Grothendieck ring of a multifusion category, over any
field, that carries the basis onto the classes of the simple objects carries the involution of
the based ring to duality of objects.

* `CategoryTheory.nonempty_iso_rightDual_of_ringEquiv`: the simple object matched with `i*` is
  the right dual of the one matched with `i`.
-/

namespace CategoryTheory

open MonoidalCategory Limits

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The class of a tensor product in the Grothendieck ring is the product of the classes. -/
theorem grothendieckRingCls_tensor (X Y : C) :
    GrothendieckRing.cls (X ⊗ Y) = GrothendieckRing.cls X * GrothendieckRing.cls Y := by
  unfold GrothendieckRing.cls
  rw [Skeleton.toSkeleton_tensorObj, map_mul, map_mul]

/-- Isomorphic objects have the same class in the Grothendieck ring. -/
theorem grothendieckRingCls_of_iso {X Y : C} (e : X ≅ Y) :
    GrothendieckRing.cls X = GrothendieckRing.cls Y := by
  unfold GrothendieckRing.cls
  rw [congr_toSkeleton_of_iso e]

/-- The class of a finite biproduct is the sum of the classes of the summands. -/
theorem grothendieckRingCls_biproduct {n : ℕ} (S : Fin n → C) :
    GrothendieckRing.cls (⨁ S) = ∑ m, GrothendieckRing.cls (S m) :=
  AdditiveOnShortExact.map_bicone (GrothendieckRing.cls : C → GrothendieckRing C) (fun T hT => by
    unfold GrothendieckRing.cls
    rw [← map_add]
    exact RingQuot.mkRingHom_rel ⟨T, hT, rfl, rfl⟩) (biproduct.bicone S) (biproduct.isBilimit S)

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsMultifusionCategory k C]

include k in
/-- Let a ring isomorphism from a based ring to the Grothendieck ring of a multifusion category
send each basis element to the class of the simple object matched with it by a bijection. Then
the simple object matched with `i*` is the right dual of the one matched with `i`. -/
theorem nonempty_iso_rightDual_of_ringEquiv {ι A : Type*} [Ring A] (R : BasedRing ι A)
    (e : A ≃+* GrothendieckRing C) (b : ι ≃ SimpleClass C)
    (h : ∀ i, e (R.basis i) = GrothendieckRing.cls (b i).1.out) (i : ι) :
    Nonempty ((b (R.dual i)).1.out ≅ ((b i).1.out)ᘁ) := by
  classical
  have hsimple : ∀ l, Simple (b l).1.out := fun l => (b l).2
  have : Simple (((b i).1.out)ᘁ) := TensorCat.simple_of_exactPairing (b i).1.out _
    (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩) (fun W => ⟨ᘁW, ⟨inferInstance⟩⟩)
  have hidx : ∀ Y : C, Simple Y → ∃ l, Nonempty ((b l).1.out ≅ Y) := fun Y hY => by
    obtain ⟨φ⟩ : Nonempty ((⟦Y⟧ : _root_.Quotient (isIsomorphicSetoid C)).out ≅ Y) :=
      _root_.Quotient.mk_out (s := isIsomorphicSetoid C) Y
    let L : SimpleClass C := ⟨⟦Y⟧, Simple.of_iso φ⟩
    refine ⟨b.symm L, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨φ⟩
  obtain ⟨j, ⟨φj⟩⟩ := hidx _ this
  obtain ⟨n, S, hS, ⟨eS⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k)
    ((b i).1.out ⊗ (b j).1.out)
  obtain ⟨m, T, hT, ⟨eT⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k) (𝟙_ C)
  choose s hs using fun x => hidx (S x) (hS x)
  choose t ht using fun x => hidx (T x) (hT x)
  have hprod : R.basis i * R.basis j = ∑ x, R.basis (s x) := e.injective (by
    rw [map_mul, h, h, map_sum, ← grothendieckRingCls_tensor, grothendieckRingCls_of_iso eS,
      grothendieckRingCls_biproduct]
    exact Finset.sum_congr rfl fun x _ =>
      ((h _).trans (grothendieckRingCls_of_iso (hs x).some)).symm)
  have hone : (1 : A) = ∑ x, R.basis (t x) := e.injective (by
    rw [map_one, map_sum, Finset.sum_congr rfl fun x _ =>
      (h _).trans (grothendieckRingCls_of_iso (ht x).some), ← grothendieckRingCls_biproduct,
      ← grothendieckRingCls_of_iso eT]
    unfold GrothendieckRing.cls
    rw [← Skeleton.one_eq, map_one, map_one])
  obtain ⟨x, y, hxy⟩ : ∃ x y, s x = t y := by
    by_contra! hne
    have hzero : ∀ f : 𝟙_ C ⟶ (b i).1.out ⊗ ((b i).1.out)ᘁ, f = 0 := by
      intro f
      have : Simple (b i).1.out := hsimple i
      let g := eT.inv ≫ f ≫ ((b i).1.out ◁ φj.inv) ≫ eS.hom
      have hg : g = 0 := biproduct.hom_ext' _ _ fun y => biproduct.hom_ext _ _ fun x => by
        rw [comp_zero, zero_comp]
        by_contra hne0
        have := hT y
        have := hS x
        have hiso := isIso_of_hom_simple hne0
        refine hne x y (b.injective (Subtype.ext (_root_.Quotient.out_equiv_out.1 ?_)))
        exact ⟨(hs x).some ≪≫ (@asIso _ _ _ _ _ hiso).symm ≪≫ (ht y).some.symm⟩
      calc f = eT.hom ≫ g ≫ eS.inv ≫ ((b i).1.out ◁ φj.hom) := by simp [g]
        _ = 0 := by rw [hg, zero_comp, comp_zero]
    have hη := ExactPairing.evaluation_coevaluation (b i).1.out ((b i).1.out)ᘁ
    rw [hzero (η_ (b i).1.out ((b i).1.out)ᘁ), MonoidalPreadditive.zero_whiskerRight,
      zero_comp] at hη
    apply id_nonzero (b i).1.out
    rw [← cancel_epi (λ_ (b i).1.out).hom, Category.comp_id, comp_zero]
    rw [← cancel_mono (ρ_ (b i).1.out).inv, zero_comp]
    exact hη.symm
  have hmem : ∀ y, t y ∈ R.unitIndices := fun y => by
    change R.basis.repr 1 (t y) ≠ 0
    rw [hone, map_sum, Finsupp.finsetSum_apply]
    refine ne_of_gt (Finset.sum_pos' (fun z _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩) <;>
      rw [Module.Basis.repr_self, Finsupp.single_apply] <;> split_ifs <;> norm_num at *
  have htau : R.tau (R.basis i * R.basis j) ≠ 0 := by
    rw [hprod, map_sum]
    refine ne_of_gt (Finset.sum_pos' (fun z _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩) <;>
      rw [ZPlusRing.tau, Module.Basis.constr_basis]
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [hxy, Set.indicator_of_mem (hmem y)]
      exact one_pos
  have hij : R.dual i = j := by
    by_contra hne
    exact htau (R.tau_mul_of_ne i j fun hi => hne (by rw [hi, R.dual_involutive j]))
  exact ⟨eqToIso (congrArg (fun l => (b l).1.out) hij) ≪≫ φj⟩

end CategoryTheory
