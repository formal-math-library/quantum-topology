import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.SupIndep
import Mathlib.Algebra.Ring.Parity
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Weights on a monoidal functor to vector spaces

Let `F` be a monoidal functor to modules and `W X` a decomposition of each `F X` into weight
spaces indexed by a commutative monoid. If the comparison `F A ⊗ F B ⟶ F (A ⊗ B)` carries
weights `a`, `b` into weight `a + b`, then the weight spaces of a tensor product are exactly the
sums of these images, the unit has weight zero, and the grading by a homomorphic image of the
weights, such as the cohomological degree, is additive as well.

* `iSup_ge_inf_iSup_le`, `tensorImage_mem_of_complementary`: two complementary filtrations that
  are multiplicative give an additive decomposition.
* `weight_tensor_eq`, `unitVector_mem_weight_zero`, `tensorImage_mem_degree`.
* `eq_zero_of_derivation_unit`: a natural derivation kills the unit.
* `eq_sign_smul_of_parity`: on objects of pure parity the sign rule is one sign.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

section Filtrations

variable {k M Λ : Type*} [CommRing k] [AddCommGroup M] [Module k M] [PartialOrder Λ]

/-- The two filtrations of an independent family indexed by an ordered set meet in the summand
where they cross. -/
theorem iSup_ge_inf_iSup_le {W : Λ → Submodule k M} (hW : iSupIndep W) (l : Λ) :
    (⨆ a ≥ l, W a) ⊓ (⨆ a ≤ l, W a) = W l := by
  have h₁ : (⨆ a ≥ l, W a) = W l ⊔ ⨆ a ∈ {a | l < a}, W a := by
    refine le_antisymm (iSup₂_le fun a ha => ?_) (sup_le (le_iSup₂_of_le l le_rfl le_rfl) ?_)
    · rcases eq_or_lt_of_le ha with rfl | h
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)
    · exact iSup₂_le fun a ha => le_iSup₂_of_le a ha.le le_rfl
  have h₂ : Disjoint (⨆ a ∈ {a | l < a}, W a) (⨆ a ∈ {a | a ≤ l}, W a) :=
    hW.disjoint_biSup_biSup (Set.disjoint_left.2 fun a h h' => h.not_ge h')
  rw [h₁, sup_inf_assoc_of_le _ (le_iSup₂ (f := fun a (_ : a ≤ l) => W a) l le_rfl)]
  exact (congrArg (W l ⊔ ·) h₂.eq_bot).trans (sup_bot_eq _)

end Filtrations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Λ : Type*}

section Ring

variable {k : Type w} [CommRing k] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- If the two filtrations of a decomposition into weight spaces are both multiplicative, then
so is the decomposition. -/
theorem tensorImage_mem_of_complementary [Add Λ] [PartialOrder Λ]
    (W : ∀ X : C, Λ → Submodule k (F.obj X)) (hW : ∀ X, iSupIndep (W X))
    (hge : ∀ A B a b, Submodule.map₂ (tensorImage F A B) (⨆ a' ≥ a, W A a') (⨆ b' ≥ b, W B b') ≤
      ⨆ c ≥ a + b, W (A ⊗ B) c)
    (hle : ∀ A B a b, Submodule.map₂ (tensorImage F A B) (⨆ a' ≤ a, W A a') (⨆ b' ≤ b, W B b') ≤
      ⨆ c ≤ a + b, W (A ⊗ B) c)
    (A B : C) (a b : Λ) :
    Submodule.map₂ (tensorImage F A B) (W A a) (W B b) ≤ W (A ⊗ B) (a + b) := by
  have h₁ : ∀ X l, W X l ≤ ⨆ m ≥ l, W X m := fun X l =>
    le_iSup₂ (f := fun m (_ : m ≥ l) => W X m) l le_rfl
  have h₂ : ∀ X l, W X l ≤ ⨆ m ≤ l, W X m := fun X l =>
    le_iSup₂ (f := fun m (_ : m ≤ l) => W X m) l le_rfl
  rw [← iSup_ge_inf_iSup_le (hW (A ⊗ B)) (a + b)]
  exact le_inf ((Submodule.map₂_le_map₂ (h₁ A a) (h₁ B b)).trans (hge A B a b))
    ((Submodule.map₂_le_map₂ (h₂ A a) (h₂ B b)).trans (hle A B a b))

/-- The images of pure tensors span. -/
theorem map₂_tensorImage_top (A B : C) :
    Submodule.map₂ (tensorImage F A B) ⊤ ⊤ = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  have h : (Submodule.map₂ (tensorImage F A B) ⊤ ⊤).mkQ = 0 :=
    linearMap_ext_tensorImage F fun a b => (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h x)

/-- If weights add under the comparison, the weight `l` part of a tensor product is exactly the
sum of the images of the pairs of weights that add up to `l`. -/
theorem weight_tensor_eq [Add Λ] (W : ∀ X : C, Λ → Submodule k (F.obj X))
    (hW : ∀ X, iSupIndep (W X)) (htop : ∀ X, ⨆ l, W X l = ⊤)
    (hmul : ∀ A B a b,
      Submodule.map₂ (tensorImage F A B) (W A a) (W B b) ≤ W (A ⊗ B) (a + b))
    (A B : C) (l : Λ) :
    W (A ⊗ B) l = ⨆ (p : Λ × Λ) (_ : p.1 + p.2 = l),
      Submodule.map₂ (tensorImage F A B) (W A p.1) (W B p.2) := by
  let T : Λ → Submodule k (F.obj (A ⊗ B)) := fun l => ⨆ (p : Λ × Λ) (_ : p.1 + p.2 = l),
    Submodule.map₂ (tensorImage F A B) (W A p.1) (W B p.2)
  have hle : T ≤ W (A ⊗ B) := fun l => iSup₂_le fun p hp => hp ▸ hmul A B p.1 p.2
  have hT : iSup T = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← map₂_tensorImage_top F A B, ← htop A, ← htop B, Submodule.map₂_iSup_left]
    refine iSup_le fun a => ?_
    rw [Submodule.map₂_iSup_right]
    exact iSup_le fun b => le_iSup_of_le (a + b) (le_iSup₂_of_le (a, b) rfl le_rfl)
  exact (congrFun (((hW (A ⊗ B)).le_iff_eq_of_iSup_eq_top hT).1 hle) l).symm

/-- If weights add under the comparison, so does their image under a homomorphism, such as the
degree. -/
theorem tensorImage_mem_degree [Add Λ] {Γ : Type*} [Add Γ] (deg : Λ → Γ)
    (hdeg : ∀ a b, deg (a + b) = deg a + deg b) (W : ∀ X : C, Λ → Submodule k (F.obj X))
    (hmul : ∀ A B a b,
      Submodule.map₂ (tensorImage F A B) (W A a) (W B b) ≤ W (A ⊗ B) (a + b))
    (A B : C) (d e : Γ) :
    Submodule.map₂ (tensorImage F A B) (⨆ (a) (_ : deg a = d), W A a)
        (⨆ (b) (_ : deg b = e), W B b) ≤
      ⨆ (c) (_ : deg c = d + e), W (A ⊗ B) c := by
  simp_rw [Submodule.map₂_iSup_left]
  refine iSup₂_le fun a ha => ?_
  simp_rw [Submodule.map₂_iSup_right]
  exact iSup₂_le fun b hb =>
    (hmul A B a b).trans
      (le_iSup₂ (f := fun c (_ : deg c = d + e) => W (A ⊗ B) c) (a + b) (by rw [hdeg, ha, hb]))

/-- A natural endomorphism that is a derivation for the comparison kills the unit. -/
theorem eq_zero_of_derivation_unit (c : F ⟶ F)
    (hc : ∀ A B a b, (c.app (A ⊗ B)).hom (tensorImage F A B a b) =
      tensorImage F A B ((c.app A).hom a) b + tensorImage F A B a ((c.app B).hom b)) :
    (c.app (𝟙_ C)).hom (unitVector F) = 0 := by
  set u := unitVector F with hu
  have h := congrArg (F.map (λ_ (𝟙_ C)).hom).hom (hc _ _ u u)
  rw [map_add, map_leftUnitor_tensorImage] at h
  have h₁ : (F.map (λ_ (𝟙_ C)).hom).hom ((c.app (𝟙_ C ⊗ 𝟙_ C)).hom (tensorImage F _ _ u u)) =
      (c.app (𝟙_ C)).hom u := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← c.naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply, map_leftUnitor_tensorImage]
  have h₂ : ∀ x, (F.map (λ_ (𝟙_ C)).hom).hom (tensorImage F _ _ x u) = x := fun x => by
    rw [unitors_equal]
    exact map_rightUnitor_tensorImage F _ x
  rw [h₁, h₂] at h
  simpa using h

end Ring

section Field

variable {k : Type w} [Field k] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- If weights are natural and add under the comparison, the unit has weight zero. -/
theorem unitVector_mem_weight_zero [AddCancelCommMonoid Λ]
    (W : ∀ X : C, Λ → Submodule k (F.obj X)) (hW : ∀ X, iSupIndep (W X))
    (htop : ∀ X, ⨆ l, W X l = ⊤)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y) (l : Λ), (W X l).map (F.map f).hom ≤ W Y l)
    (hmul : ∀ A B a b,
      Submodule.map₂ (tensorImage F A B) (W A a) (W B b) ≤ W (A ⊗ B) (a + b)) :
    unitVector F ∈ W (𝟙_ C) 0 := by
  have hne : unitVector F ≠ 0 := fun h => one_ne_zero (α := k)
    ((η_unitVector F).symm.trans (by rw [h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, W (𝟙_ C) m ≠ ⊥ := by
    by_contra! h
    have := htop (𝟙_ C)
    simp only [h, iSup_bot] at this
    exact hne ((Submodule.mem_bot k).1 (this ▸ Submodule.mem_top))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hu : unitVector F ∈ W (𝟙_ C) m := by
    rw [eq_smul_unitVector F x] at hx hx0
    exact (Submodule.smul_mem_iff _ fun h => hx0 (by rw [h, zero_smul])).1 hx
  have hu2 : unitVector F ∈ W (𝟙_ C) (m + m) :=
    hnat (λ_ (𝟙_ C)).hom (m + m) ⟨_, hmul _ _ m m (Submodule.apply_mem_map₂ _ hu hu),
      map_leftUnitor_tensorImage F _ _⟩
  by_cases hm0 : m + m = m
  · rwa [add_eq_left.1 hm0] at hu
  · exact absurd (Submodule.disjoint_def.1 ((hW (𝟙_ C)).pairwiseDisjoint hm0) _ hu2 hu) hne

end Field

section Parity

variable {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P]

/-- Two bilinear maps that differ by the sign rule on graded spaces differ by one sign if both
spaces are supported in degrees of one parity. -/
theorem eq_sign_smul_of_parity (D : ℤ → Submodule k M) (E : ℤ → Submodule k N)
    (hD : ⨆ p, D p = ⊤) (hE : ⨆ q, E q = ⊤) {r s : ℤ}
    (hr : ∀ p, D p ≠ ⊥ → Even (p - r)) (hs : ∀ q, E q ≠ ⊥ → Even (q - s))
    (f g : M →ₗ[k] N →ₗ[k] P)
    (hfg : ∀ p q, ∀ x ∈ D p, ∀ y ∈ E q, f x y = ((-1 : k) ^ (p * q)) • g x y) :
    f = ((-1 : k) ^ (r * s)) • g := by
  have h : ∀ p q, ∀ x ∈ D p, ∀ y ∈ E q, f x y = (((-1 : k) ^ (r * s)) • g) x y := by
    intro p q x hx y hy
    by_cases hp : D p = ⊥
    · simp [(Submodule.mem_bot k).1 (hp ▸ hx)]
    by_cases hq : E q = ⊥
    · simp [(Submodule.mem_bot k).1 (hq ▸ hy)]
    have he : p * q = r * s + ((p - r) * q + r * (q - s)) := by ring
    have hev : Even ((p - r) * q + r * (q - s)) :=
      (Even.mul_right (hr p hp) q).add (Even.mul_left (hs q hq) r)
    rw [hfg p q x hx y hy, he, zpow_add₀ (neg_ne_zero.2 one_ne_zero), hev.neg_one_zpow, mul_one]
    rfl
  refine LinearMap.ext_on (s := ⋃ p, (D p : Set M)) ?_ ?_
  · rw [← hD, Submodule.iSup_eq_span]
  · intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hx
    refine LinearMap.ext_on (s := ⋃ q, (E q : Set N)) ?_ ?_
    · rw [← hE, Submodule.iSup_eq_span]
    · intro y hy
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hy
      exact h p q x hp y hq

end Parity

end CategoryTheory.FibreFunctor
