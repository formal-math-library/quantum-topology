import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Square roots of automorphisms of the identity functor

In a semisimple category over an algebraically closed field an automorphism of the identity functor
is a scalar on each simple object, so it has a square root.  The framing factor `κ` of combinatorial
quantisation is such a root of the inverse of the twist.

## Main results

* `AGS.exists_sqrt_natIso`: an automorphism of the identity functor is a square.
-/

universe w v u

open CategoryTheory TensorCat

namespace AGS

/-- In a semisimple locally finite category over an algebraically closed field every automorphism
of the identity functor has a square root. -/
theorem exists_sqrt_natIso (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] (t : 𝟭 C ≅ 𝟭 C) :
    ∃ κ : 𝟭 C ≅ 𝟭 C, κ ≪≫ κ = t := by
  classical
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hs : ∀ a : SimpleClass C, ∃ r : k, (r * r) • 𝟙 a.out = t.hom.app a.out := fun a => by
    obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k
      (show a.out ⟶ a.out from t.hom.app a.out)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self s
    exact ⟨r, by rw [← hr]; exact hs⟩
  choose r hr using hs
  let D := fun X : C => (nonempty_decomposition_out k X).some
  let K : ∀ X : C, X ⟶ X := fun X => ∑ j, r ((D X).idx j) • (D X).π j ≫ (D X).ι j
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ K Y = K X ≫ f := fun {X Y} f => by
    have h : ∀ j l, r ((D Y).idx l) • ((D X).ι j ≫ f ≫ (D Y).π l) =
        r ((D X).idx j) • ((D X).ι j ≫ f ≫ (D Y).π l) := fun j l => by
      by_cases he : (D X).idx j = (D Y).idx l
      · rw [show r ((D X).idx j) = r ((D Y).idx l) from congrArg r he]
      · rw [SimpleClass.homOrthogonal_out.eq_zero he ((D X).ι j ≫ f ≫ (D Y).π l), smul_zero,
          smul_zero]
    calc f ≫ K Y = ∑ j, (D X).π j ≫ (D X).ι j ≫ f ≫ K Y := ((D X).total_comp _).symm
      _ = ∑ j, ∑ l, r ((D Y).idx l) • (D X).π j ≫
            ((D X).ι j ≫ f ≫ (D Y).π l) ≫ (D Y).ι l := by
        simp only [K, Preadditive.comp_sum, Linear.comp_smul, Category.assoc]
      _ = ∑ j, ∑ l, r ((D X).idx j) • (D X).π j ≫
            ((D X).ι j ≫ f ≫ (D Y).π l) ≫ (D Y).ι l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Linear.comp_smul, ← Linear.smul_comp, h j l, Linear.smul_comp, Linear.comp_smul]
      _ = ∑ j, r ((D X).idx j) • (D X).π j ≫ (D X).ι j ≫ f := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.smul_sum, ← Preadditive.comp_sum]
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, (D Y).total, Category.comp_id]
      _ = K X ≫ f := by
        simp only [K, Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  have hsq : ∀ X : C, K X ≫ K X = t.hom.app X := fun X => by
    have ht : ∀ j, (D X).ι j ≫ t.hom.app X =
        (r ((D X).idx j) * r ((D X).idx j)) • (D X).ι j := fun j => by
      have := t.hom.naturality ((D X).ι j)
      simp only [Functor.id_map] at this
      rw [this, ← hr ((D X).idx j)]
      exact (Linear.smul_comp (R := k) _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))
    conv_rhs => rw [← (D X).total_comp (t.hom.app X)]
    simp only [ht]
    rw [show K X = ∑ j, r ((D X).idx j) • (D X).π j ≫ (D X).ι j from rfl, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun l _ hl => ?_) fun h =>
      absurd (Finset.mem_univ j) h]
    · rw [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc,
        ← Category.assoc ((D X).ι j), (D X).ι_π, Category.id_comp, Linear.comp_smul]
    · rw [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc,
        ← Category.assoc ((D X).ι j), (D X).ι_π_ne j l hl.symm, Limits.zero_comp, Limits.comp_zero, smul_zero]
  refine ⟨NatIso.ofComponents (fun X => ⟨K X, K X ≫ t.inv.app X, ?_, ?_⟩) hnat, ?_⟩
  · rw [← Category.assoc, hsq]
    exact t.hom_inv_id_app X
  · have := t.inv.naturality (K X)
    simp only [Functor.id_map] at this
    rw [Category.assoc, ← this, ← Category.assoc, hsq]
    exact t.hom_inv_id_app X
  · ext X
    exact hsq X

end AGS
