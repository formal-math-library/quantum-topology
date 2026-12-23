/-
Tests for the hat grid homology tensored with the modules `V_c`, and for the tensor product of a
bigraded module with these modules beneath it.
-/
import Canon.Grid.TensorV
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.HopfFour
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Logic.Equiv.Fin.Basic

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n)

namespace TensorVSanity

/-- Summands of equal bidegrees are isomorphic. -/
theorem nonempty_congr (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    {d d' : ℤ} {s s' : G.Component → ℚ} (hd : d = d') (hs : s = s') :
    Nonempty (H d s ≃ₗ[k] H d' s') := by
  subst hd hs
  exact ⟨LinearEquiv.refl _ _⟩

/-- A product of modules indexed by a type with one element is its only factor. -/
theorem nonempty_pi_unique (k : Type*) [CommRing k] {ι : Type*} [Unique ι] (X : ι → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] :
    Nonempty (((i : ι) → X i) ≃ₗ[k] X default) := by
  refine ⟨LinearEquiv.ofBijective (LinearMap.proj (default : ι)) ⟨?_, ?_⟩⟩
  · intro f g hfg
    funext i
    rw [Unique.eq_default i]
    exact hfg
  · intro y
    refine ⟨fun i => (Unique.eq_default i) ▸ y, ?_⟩
    rfl

/-- With no factor the module is unchanged. -/
theorem tensorV_zero (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (d : ℤ) (s : G.Component → ℚ) : Nonempty (G.tensorV k H 0 d s ≃ₗ[k] H d s) := by
  have : IsEmpty (Σ c : G.Component, Fin ((0 : G.Component → ℕ) c)) :=
    ⟨fun x => Fin.elim0 x.2⟩
  obtain ⟨e₁⟩ := nonempty_pi_unique k
    (fun T : Finset (Σ c : G.Component, Fin ((0 : G.Component → ℕ) c)) =>
      H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))
  have hdef : (default : Finset (Σ c : G.Component, Fin ((0 : G.Component → ℕ) c))) = ∅ :=
    Subsingleton.elim _ _
  obtain ⟨e₂⟩ := nonempty_congr G k H
    (d := d + (default : Finset (Σ c : G.Component, Fin ((0 : G.Component → ℕ) c))).card)
    (d' := d)
    (s := s + ∑ x ∈ (default : Finset (Σ c : G.Component, Fin ((0 : G.Component → ℕ) c))),
      Pi.single x.1 1) (s' := s) (by rw [hdef]; simp) (by rw [hdef]; simp)
  exact ⟨e₁.trans e₂⟩

/-- A product indexed by the finite subsets of a type can be indexed by the finite subsets of a
type in bijection with it. -/
theorem nonempty_pi_finset_congr (k : Type*) [CommRing k] {F F' : Type*} (e : F ≃ F')
    (X : Finset F → Type*) (Y : Finset F' → Type*) [∀ T, AddCommGroup (X T)]
    [∀ T, Module k (X T)] [∀ T, AddCommGroup (Y T)] [∀ T, Module k (Y T)]
    (h : ∀ T : Finset F, Nonempty (X T ≃ₗ[k] Y (T.map e.toEmbedding))) :
    Nonempty (((T : Finset F) → X T) ≃ₗ[k] ((S : Finset F') → Y S)) :=
  ⟨(LinearEquiv.piCongrRight fun T => (h T).some).trans
    (LinearEquiv.piCongrLeft k Y (Equiv.finsetCongr e))⟩

/-- A product indexed by the finite subsets of a disjoint union is an iterated product indexed by
the finite subsets of the two parts. -/
theorem nonempty_pi_finset_sum (k : Type*) [CommRing k] {A B : Type*}
    (X : Finset (A ⊕ B) → Type*) [∀ T, AddCommGroup (X T)] [∀ T, Module k (X T)] :
    Nonempty (((T : Finset (A ⊕ B)) → X T) ≃ₗ[k]
      ((T₂ : Finset B) → (T₁ : Finset A) → X (T₁.disjSum T₂))) := by
  have e₁ : ((p : Finset A × Finset B) → X (p.1.disjSum p.2)) ≃ₗ[k] ((T : Finset (A ⊕ B)) → X T) :=
    LinearEquiv.piCongrLeft k X Finset.sumEquiv.symm.toEquiv
  have e₂ : ((p : Finset A × Finset B) → X (p.1.disjSum p.2)) ≃ₗ[k]
      ((T₂ : Finset B) → (T₁ : Finset A) → X (T₁.disjSum T₂)) :=
    { toFun := fun f T₂ T₁ => f (T₁, T₂)
      invFun := fun g p => g p.2 p.1
      left_inv := fun f => rfl
      right_inv := fun g => rfl
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  exact ⟨e₁.symm.trans e₂⟩

/-- Tensoring with the factors in two steps: the tensor product with `m c + m' c` factors for
every component `c` is the tensor product, with `m' c` factors, of the tensor product with `m c`
factors. -/
theorem tensorV_add (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (m m' : G.Component → ℕ) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.tensorV k H (m + m') d s ≃ₗ[k] G.tensorV k (G.tensorV k H m) m' d s) := by
  let e : (Σ c : G.Component, Fin ((m + m') c)) ≃
      (Σ c : G.Component, Fin (m c)) ⊕ (Σ c : G.Component, Fin (m' c)) :=
    (Equiv.sigmaCongrRight fun c => (finSumFinEquiv (m := m c) (n := m' c)).symm).trans
      (Equiv.sigmaSumDistrib (fun c => Fin (m c)) (fun c => Fin (m' c)))
  have he : ∀ x, Sum.elim Sigma.fst Sigma.fst (e x) = x.1 := by
    rintro ⟨c, j⟩
    show Sum.elim Sigma.fst Sigma.fst
      (Equiv.sigmaSumDistrib (fun c => Fin (m c)) (fun c => Fin (m' c))
        ⟨c, (finSumFinEquiv (m := m c) (n := m' c)).symm j⟩) = c
    cases (finSumFinEquiv (m := m c) (n := m' c)).symm j <;> rfl
  obtain ⟨e₁⟩ := nonempty_pi_finset_congr k e
    (fun T => H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))
    (fun S => H (d + S.card) (s + ∑ x ∈ S, Pi.single (Sum.elim Sigma.fst Sigma.fst x) 1))
    (fun T => nonempty_congr G k H (by rw [Finset.card_map]) (by
      rw [Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, he]))
  obtain ⟨e₂⟩ := nonempty_pi_finset_sum k
    (fun S : Finset ((Σ c : G.Component, Fin (m c)) ⊕ (Σ c : G.Component, Fin (m' c))) =>
      H (d + S.card) (s + ∑ x ∈ S, Pi.single (Sum.elim Sigma.fst Sigma.fst x) 1))
  have e₃ : ∀ (T₂ : Finset (Σ c : G.Component, Fin (m' c)))
      (T₁ : Finset (Σ c : G.Component, Fin (m c))),
      Nonempty (H (d + (T₁.disjSum T₂).card)
          (s + ∑ x ∈ T₁.disjSum T₂, Pi.single (Sum.elim Sigma.fst Sigma.fst x) 1) ≃ₗ[k]
        H (d + T₂.card + T₁.card)
          (s + ∑ x ∈ T₂, Pi.single x.1 1 + ∑ x ∈ T₁, Pi.single x.1 1)) := by
    intro T₂ T₁
    refine nonempty_congr G k H ?_ ?_
    · rw [Finset.card_disjSum]
      push_cast
      ring
    · rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      abel
  exact ⟨e₁.trans (e₂.trans (LinearEquiv.piCongrRight fun T₂ =>
    LinearEquiv.piCongrRight fun T₁ => (e₃ T₂ T₁).some))⟩

/-- A product indexed by the subsets of a type with one element has two factors. -/
theorem nonempty_pi_finset_unique (k : Type*) [CommRing k] {F : Type*} [Unique F]
    (X : Finset F → Type*) [∀ T, AddCommGroup (X T)] [∀ T, Module k (X T)] :
    Nonempty (((T : Finset F) → X T) ≃ₗ[k] (X ∅ × X {default})) := by
  have hT : ∀ T : Finset F, T ≠ ∅ → T = {default} := fun T h =>
    (Finset.nonempty_iff_ne_empty.2 h).eq_singleton_default
  refine ⟨LinearEquiv.ofBijective
    ((LinearMap.proj (∅ : Finset F)).prod (LinearMap.proj ({default} : Finset F))) ⟨?_, ?_⟩⟩
  · intro f g hfg
    funext T
    by_cases h : T = ∅
    · subst h
      exact congrArg Prod.fst hfg
    · rw [hT T h]
      exact congrArg Prod.snd hfg
  · rintro ⟨a, b⟩
    refine ⟨fun T => if h : T = ∅ then h ▸ a else (hT T h) ▸ b, ?_⟩
    refine Prod.ext ?_ ?_
    · simp
    · show (if h : ({default} : Finset F) = ∅ then h ▸ a else (hT {default} h) ▸ b) = b
      rw [dif_neg (Finset.singleton_ne_empty _)]

/-- One factor: the tensor product with the module `V_c` of a component `c` has, in bidegree
`(d, s)`, the summand of `H` of that bidegree, from the generator of `V_c` of bidegree `(0, 0)`,
and the summand of `H` of bidegree `(d + 1, s + e)`, from the generator of bidegree `(-1, -e)`;
here `e` is the basis vector of `c`. -/
theorem tensorV_single (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (c : G.Component) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.tensorV k H (Pi.single c 1) d s ≃ₗ[k] (H d s × H (d + 1) (s + Pi.single c 1))) := by
  have hc : (Pi.single c 1 : G.Component → ℕ) c = 1 := Pi.single_eq_same c 1
  let x₀ : Σ c' : G.Component, Fin ((Pi.single c 1 : G.Component → ℕ) c') := ⟨c, ⟨0, by simp⟩⟩
  have hx : ∀ x : Σ c' : G.Component, Fin ((Pi.single c 1 : G.Component → ℕ) c'), x = x₀ := by
    rintro ⟨c', j⟩
    have hc' : c' = c := by
      by_contra h
      have h0 : (Pi.single c 1 : G.Component → ℕ) c' = 0 := Pi.single_eq_of_ne h 1
      have hj := lt_of_lt_of_eq j.2 h0
      omega
    subst hc'
    have hj := lt_of_lt_of_eq j.2 hc
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by show j.1 = 0; omega)))
  let _ : Unique (Σ c' : G.Component, Fin ((Pi.single c 1 : G.Component → ℕ) c')) := ⟨⟨x₀⟩, hx⟩
  obtain ⟨e₁⟩ := nonempty_pi_finset_unique k
    (fun T : Finset (Σ c' : G.Component, Fin ((Pi.single c 1 : G.Component → ℕ) c')) =>
      H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))
  obtain ⟨e₂⟩ := nonempty_congr G k H
    (d := d + (∅ : Finset (Σ c' : G.Component, Fin ((Pi.single c 1 : G.Component → ℕ) c'))).card)
    (d' := d)
    (s := s + ∑ x ∈ (∅ : Finset (Σ c' : G.Component,
      Fin ((Pi.single c 1 : G.Component → ℕ) c'))), Pi.single x.1 1) (s' := s) (by simp) (by simp)
  obtain ⟨e₃⟩ := nonempty_congr G k H
    (d := d + ({default} : Finset (Σ c' : G.Component,
      Fin ((Pi.single c 1 : G.Component → ℕ) c'))).card) (d' := d + 1)
    (s := s + ∑ x ∈ ({default} : Finset (Σ c' : G.Component,
      Fin ((Pi.single c 1 : G.Component → ℕ) c'))), Pi.single x.1 1)
    (s' := s + Pi.single c 1) (by simp) (by
      rw [Finset.sum_singleton]
      rfl)
  exact ⟨e₁.trans (LinearEquiv.prodCongr e₂ e₃)⟩

/-- One more factor: the summand of bidegree `(d, s)` of the tensor product with one more factor
`V_c` is the sum of the summands of bidegrees `(d, s)` and `(d + 1, s + e)` of the tensor product
without it, where `e` is the basis vector of `c`.  These are the contributions of the generator
of bidegree `(0, 0)` and of the generator of bidegree `(-1, -e)` of the new factor. -/
theorem tensorV_add_single (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (m : G.Component → ℕ) (c : G.Component) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.tensorV k H (m + Pi.single c 1) d s ≃ₗ[k]
      (G.tensorV k H m d s × G.tensorV k H m (d + 1) (s + Pi.single c 1))) := by
  obtain ⟨e₁⟩ := tensorV_add G k H m (Pi.single c 1) d s
  obtain ⟨e₂⟩ := tensorV_single G k (G.tensorV k H m) c d s
  exact ⟨e₁.trans e₂⟩

/-- A product with a module that has one element is the other factor. -/
theorem nonempty_prod_of_subsingleton_right (k : Type*) [CommRing k] (M N : Type*)
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Subsingleton N] :
    Nonempty ((M × N) ≃ₗ[k] M) :=
  ⟨LinearEquiv.ofBijective (LinearMap.fst k M N)
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun m => ⟨(m, 0), rfl⟩⟩⟩

/-- A product with a module that has one element is the other factor. -/
theorem nonempty_prod_of_subsingleton_left (k : Type*) [CommRing k] (M N : Type*)
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Subsingleton M] :
    Nonempty ((M × N) ≃ₗ[k] N) :=
  ⟨LinearEquiv.ofBijective (LinearMap.snd k M N)
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim _ _) h, fun m => ⟨(0, m), rfl⟩⟩⟩

/-- The bigraded module with one generator, of bidegree `(0, 0)`, is the ground ring in that
bidegree. -/
theorem nonempty_unit_zero (k : Type*) [CommRing k] :
    Nonempty ((ModuleCat.of k (PLift ((0 : ℤ) = 0 ∧ (0 : G.Component → ℚ) = 0) → k)) ≃ₗ[k] k) := by
  have : Unique (PLift ((0 : ℤ) = 0 ∧ (0 : G.Component → ℚ) = 0)) :=
    ⟨⟨⟨rfl, rfl⟩⟩, fun _ => rfl⟩
  exact ⟨LinearEquiv.funUnique _ k k⟩

/-- The bigraded module with one generator, of bidegree `(0, 0)`, vanishes in the other
bidegrees. -/
theorem subsingleton_unit (k : Type*) [CommRing k] (d : ℤ) (s : G.Component → ℚ)
    (h : ¬ (d = 0 ∧ s = 0)) : Subsingleton (ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) := by
  have : IsEmpty (PLift (d = 0 ∧ s = 0)) := ⟨fun x => h x.down⟩
  exact inferInstanceAs (Subsingleton (PLift (d = 0 ∧ s = 0) → k))

/-- The module `V_c` itself, as the tensor product of the ground ring placed in bidegree `(0, 0)`
with one factor: its summand of bidegree `(0, 0)` is the ground ring. -/
theorem tensorV_unit_zero (k : Type*) [CommRing k] (c : G.Component) :
    Nonempty (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k))
      (Pi.single c 1) 0 0 ≃ₗ[k] k) := by
  obtain ⟨e₁⟩ := tensorV_single G k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) c 0 0
  obtain ⟨e₂⟩ := nonempty_unit_zero G k
  have : Subsingleton (ModuleCat.of k (PLift ((0 : ℤ) + 1 = 0 ∧
      (0 : G.Component → ℚ) + Pi.single c 1 = 0) → k)) :=
    subsingleton_unit G k _ _ fun h => by
      have := h.1
      omega
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_right k
    (ModuleCat.of k (PLift ((0 : ℤ) = 0 ∧ (0 : G.Component → ℚ) = 0) → k))
    (ModuleCat.of k (PLift ((0 : ℤ) + 1 = 0 ∧
      (0 : G.Component → ℚ) + Pi.single c 1 = 0) → k))
  exact ⟨e₁.trans (e₃.trans e₂)⟩

/-- The module `V_c` itself: its summand of Maslov grading `-1` and Alexander multi-grading minus
the basis vector of the component `c` is the ground ring. -/
theorem tensorV_unit_shifted (k : Type*) [CommRing k] (c : G.Component) :
    Nonempty (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k))
      (Pi.single c 1) (-1) (-Pi.single c 1) ≃ₗ[k] k) := by
  obtain ⟨e₁⟩ := tensorV_single G k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) c
    (-1) (-Pi.single c 1)
  obtain ⟨e₂⟩ := nonempty_unit_zero G k
  obtain ⟨e₄⟩ := nonempty_congr G k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k))
    (d := -1 + 1) (d' := 0) (s := -Pi.single c 1 + Pi.single c 1) (s' := 0)
    (by norm_num) (by simp)
  have : Subsingleton (ModuleCat.of k (PLift ((-1 : ℤ) = 0 ∧
      (-Pi.single c 1 : G.Component → ℚ) = 0) → k)) :=
    subsingleton_unit G k _ _ fun h => by
      have := h.1
      omega
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_left k
    (ModuleCat.of k (PLift ((-1 : ℤ) = 0 ∧
      (-Pi.single c 1 : G.Component → ℚ) = 0) → k))
    (ModuleCat.of k (PLift ((-1 : ℤ) + 1 = 0 ∧
      (-Pi.single c 1 + Pi.single c 1 : G.Component → ℚ) = 0) → k))
  exact ⟨e₁.trans (e₃.trans (e₄.trans e₂))⟩

/-- The module `V_c` itself has no other summand: it is two-dimensional, with one generator of
bidegree `(0, 0)` and one of Maslov grading `-1` and Alexander multi-grading minus the basis
vector of `c`. -/
theorem tensorV_unit_subsingleton (k : Type*) [CommRing k] (c : G.Component) (d : ℤ)
    (s : G.Component → ℚ) (h₀ : ¬ (d = 0 ∧ s = 0))
    (h₁ : ¬ (d = -1 ∧ s = -Pi.single c 1)) :
    Subsingleton (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k))
      (Pi.single c 1) d s) := by
  obtain ⟨e₁⟩ := tensorV_single G k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) c
    d s
  have h2 : Subsingleton (ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) :=
    subsingleton_unit G k d s h₀
  have h3 : Subsingleton (ModuleCat.of k (PLift (d + 1 = 0 ∧
      s + Pi.single c 1 = 0) → k)) :=
    subsingleton_unit G k _ _ fun h => h₁ ⟨by have := h.1; omega, eq_neg_of_add_eq_zero_left h.2⟩
  exact e₁.toEquiv.subsingleton

/-- The tensor product of the modules `V_c` themselves, as the tensor product of the ground ring
placed in bidegree `(0, 0)` with `m c` factors for every component `c`: its summand of bidegree
`(d, s)` is free on the sets `T` of factors with `d = -|T|` and `s` minus the sum of the basis
vectors of the components of the factors in `T`.  These are the products of generators, `T` being
the set of factors in which the generator of Maslov grading `-1` is taken. -/
theorem tensorV_unit (k : Type*) [CommRing k] (m : G.Component → ℕ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m d s ≃ₗ[k]
      ({T : Finset (Σ c : G.Component, Fin (m c)) //
        d = -(T.card : ℤ) ∧ s = -∑ x ∈ T, Pi.single x.1 1} → k)) := by
  let e : {T : Finset (Σ c : G.Component, Fin (m c)) //
        d = -(T.card : ℤ) ∧ s = -∑ x ∈ T, Pi.single x.1 1} ≃
      (Σ T : Finset (Σ c : G.Component, Fin (m c)),
        PLift (d + T.card = 0 ∧ s + ∑ x ∈ T, Pi.single x.1 (1 : ℚ) = 0)) :=
    { toFun := fun T => ⟨T.1, ⟨by have := T.2.1; omega, add_eq_zero_iff_eq_neg.2 T.2.2⟩⟩
      invFun := fun T => ⟨T.1, by have := T.2.down.1; omega,
        add_eq_zero_iff_eq_neg.1 T.2.down.2⟩
      left_inv := fun T => rfl
      right_inv := fun T => rfl }
  exact ⟨(LinearEquiv.piCurry k (fun (T : Finset (Σ c : G.Component, Fin (m c)))
      (_ : PLift (d + T.card = 0 ∧ s + ∑ x ∈ T, Pi.single x.1 (1 : ℚ) = 0)) =>
        k)).symm.trans (LinearEquiv.funCongrLeft k k e)⟩

open scoped TensorProduct DirectSum

/-- A direct sum, over an index `p`, of the products of copies of `M p` over the fibre of a map
`q` from a finite type is the product of the modules `M (q t)`. -/
theorem nonempty_pi_equiv_directSum_fiber (k : Type*) [CommRing k] {ι τ : Type*} [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (q : τ → ι) (M : ι → Type*) [∀ p, AddCommGroup (M p)]
    [∀ p, Module k (M p)] :
    Nonempty (((t : τ) → M (q t)) ≃ₗ[k] ⨁ p : ι, ({t : τ // q t = p} → M p)) := by
  have e1 : ((t : τ) → M (q t)) ≃ₗ[k] ⨁ t : τ, M (q t) :=
    (DirectSum.linearEquivFunOnFintype k τ fun t => M (q t)).symm
  have e2 : (⨁ t : τ, M (q t)) ≃ₗ[k] ⨁ x : (Σ p : ι, {t : τ // q t = p}), M (q x.2.1) :=
    DirectSum.lequivCongrLeft k (Equiv.sigmaFiberEquiv q).symm
  have e3 : (⨁ x : (Σ p : ι, {t : τ // q t = p}), M (q x.2.1)) ≃ₗ[k]
      ⨁ x : (Σ p : ι, {t : τ // q t = p}), M x.1 :=
    DirectSum.congrLinearEquiv fun x => LinearEquiv.cast (R := k) (M := M) x.2.2
  have e4 : (⨁ x : (Σ p : ι, {t : τ // q t = p}), M x.1) ≃ₗ[k]
      ⨁ p : ι, ⨁ _ : {t : τ // q t = p}, M p :=
    DirectSum.sigmaLcurryEquiv k (δ := fun p (_ : {t : τ // q t = p}) => M p)
  have e5 : (⨁ p : ι, ⨁ _ : {t : τ // q t = p}, M p) ≃ₗ[k]
      ⨁ p : ι, ({t : τ // q t = p} → M p) :=
    DirectSum.congrLinearEquiv fun p =>
      DirectSum.linearEquivFunOnFintype k {t : τ // q t = p} fun _ => M p
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans e5)))⟩

/-- The notion is the tensor product of bigraded modules: the summand of bidegree `(d, s)` of the
tensor product of `H` with `m c` factors `V_c` for every component `c` is the direct sum, over all
bidegrees `p`, of the tensor products of the summand of `H` of bidegree `p` with the summand of
bidegree `(d, s) - p` of the tensor product of the modules `V_c` themselves, which is the tensor
product of the ground ring placed in bidegree `(0, 0)` with these factors. -/
theorem tensorV_equiv_directSum_tensorProduct (k : Type*) [CommRing k]
    (H : ℤ → (G.Component → ℚ) → ModuleCat k) (m : G.Component → ℕ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.tensorV k H m d s ≃ₗ[k]
      ⨁ p : ℤ × (G.Component → ℚ), (H p.1 p.2 ⊗[k]
        G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m
          (d - p.1) (s - p.2))) := by
  obtain ⟨e₁⟩ := nonempty_pi_equiv_directSum_fiber k
    (fun T : Finset (Σ c : G.Component, Fin (m c)) =>
      ((d + T.card, s + ∑ x ∈ T, Pi.single x.1 1) : ℤ × (G.Component → ℚ)))
    (fun p => H p.1 p.2)
  have e₂ : ∀ p : ℤ × (G.Component → ℚ),
      Nonempty (({T : Finset (Σ c : G.Component, Fin (m c)) //
          ((d + T.card, s + ∑ x ∈ T, Pi.single x.1 1) : ℤ × (G.Component → ℚ)) = p} →
            H p.1 p.2) ≃ₗ[k]
        (H p.1 p.2 ⊗[k] G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m
          (d - p.1) (s - p.2))) := by
    intro p
    obtain ⟨e⟩ := tensorV_unit G k m (d - p.1) (s - p.2)
    have f : {T : Finset (Σ c : G.Component, Fin (m c)) //
          ((d + T.card, s + ∑ x ∈ T, Pi.single x.1 1) : ℤ × (G.Component → ℚ)) = p} ≃
        {T : Finset (Σ c : G.Component, Fin (m c)) //
          d - p.1 = -(T.card : ℤ) ∧ s - p.2 = -∑ x ∈ T, Pi.single x.1 1} :=
      Equiv.subtypeEquivRight fun T => by
        constructor
        · rintro rfl
          exact ⟨by simp, by simp⟩
        · rintro ⟨h1, h2⟩
          refine Prod.ext ?_ ?_
          · show d + (T.card : ℤ) = p.1
            omega
          · show s + ∑ x ∈ T, Pi.single x.1 1 = p.2
            rw [sub_eq_iff_eq_add.1 h2]
            abel
    exact ⟨((TensorProduct.congr (LinearEquiv.refl k _)
      (e.trans (LinearEquiv.funCongrLeft k k f))).trans
        (TensorProduct.piScalarRight k k _ _)).symm⟩
  exact ⟨e₁.trans (DirectSum.congrLinearEquiv fun p => (e₂ p).some)⟩

/-- The tensor product of the modules `V_c` with `m c + m' c` factors for every component `c` is
the tensor product of bigraded modules of those with `m c` and with `m' c` factors: its summand
of bidegree `(d, s)` is the direct sum, over all bidegrees `p`, of the tensor products of the
summands of bidegrees `p` and `(d, s) - p`. -/
theorem tensorV_unit_add (k : Type*) [CommRing k] (m m' : G.Component → ℕ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) (m + m') d s
      ≃ₗ[k] ⨁ p : ℤ × (G.Component → ℚ),
        (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m p.1 p.2 ⊗[k]
          G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m'
            (d - p.1) (s - p.2))) := by
  obtain ⟨e₁⟩ := tensorV_add G k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m m' d s
  obtain ⟨e₂⟩ := tensorV_equiv_directSum_tensorProduct G k
    (G.tensorV k (fun d s => ModuleCat.of k (PLift (d = 0 ∧ s = 0) → k)) m) m' d s
  exact ⟨e₁.trans e₂⟩

/-- Finiteness: if every summand of `H` is a finitely generated module, so is every summand of
the tensor product. -/
theorem tensorV_finite (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (hH : ∀ d s, Module.Finite k (H d s)) (m : G.Component → ℕ) (d : ℤ) (s : G.Component → ℚ) :
    Module.Finite k (G.tensorV k H m d s) := by
  unfold tensorV
  exact Module.Finite.pi

/-- Dimensions: over a field, one more factor `V_c` multiplies the Poincaré polynomial by
`1 + q⁻¹ t_c⁻¹`: the dimension of the summand of bidegree `(d, s)` becomes the sum of the
dimensions of the summands of bidegrees `(d, s)` and `(d + 1, s + e)`, where `e` is the basis
vector of `c`. -/
theorem finrank_tensorV_add_single (k : Type*) [Field k]
    (H : ℤ → (G.Component → ℚ) → ModuleCat k) (hH : ∀ d s, Module.Finite k (H d s))
    (m : G.Component → ℕ) (c : G.Component) (d : ℤ) (s : G.Component → ℚ) :
    Module.finrank k (G.tensorV k H (m + Pi.single c 1) d s) =
      Module.finrank k (G.tensorV k H m d s) +
        Module.finrank k (G.tensorV k H m (d + 1) (s + Pi.single c 1)) := by
  obtain ⟨e⟩ := tensorV_add_single G k H m c d s
  have h1 := tensorV_finite G k H hH m d s
  have h2 := tensorV_finite G k H hH m (d + 1) (s + Pi.single c 1)
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

/-- The grid diagram of grid number two with its `O`s on the diagonal and its `X`s on the
antidiagonal: a diagram of the unknot.  It is `Grid.Diagram.unknotTwo`, written out. -/
def unknot : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

/-- The facts on the `2 × 2` diagram of the unknot behind the three tests below: its one
component carries two `O`s, so there is `n_c - 1 = 1` factor, and its hat homology over the field
with two elements is of dimension one in bidegree `(0, 0)` and vanishes in all other bidegrees. -/
theorem unknot_facts :
    (fun c : unknot.Component => unknot.numO c - 1) = Pi.single (unknot.comp 0) 1 ∧
      (Pi.single (unknot.comp 0) 1 : unknot.Component → ℚ) = (fun _ => 1) ∧
      Nonempty (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} 0 (fun _ => 0) ≃ₗ[ZMod 2]
        ZMod 2) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ), (d, s) ≠ (0, fun _ => 0) →
        Subsingleton (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 2 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  have hsub : Subsingleton unknot.Component :=
    Fintype.card_le_one_iff_subsingleton.1 (le_of_eq unknotTwo_card_component)
  refine ⟨?_, ?_, ?_, fun d s h => ?_⟩
  · funext c
    rw [Subsingleton.elim c (unknot.comp 0), Pi.single_eq_same]
    show (unknot.columns (unknot.comp 0)).card - 1 = 1
    rw [show unknot.columns (unknot.comp 0) = Finset.univ from unknotTwo_columns _]
    rfl
  · funext c
    rw [Subsingleton.elim c (unknot.comp 0), Pi.single_eq_same]
  · rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_hat (ZMod 2) _
  · rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_hat_subsingleton (ZMod 2) _ d s h

/-- The one component of the `2 × 2` diagram of the unknot carries the column `0`: this column
is a choice of one `O` on every component. -/
theorem unknot_comp_zero (c : unknot.Component) : unknot.comp 0 = c := by
  have hsub : Subsingleton unknot.Component :=
    Fintype.card_le_one_iff_subsingleton.1 (le_of_eq unknotTwo_card_component)
  exact Subsingleton.elim _ _

/-- The set of the chosen columns of the `2 × 2` diagram of the unknot is the column `0`. -/
theorem unknot_image_zero :
    (Finset.univ.image fun _ : unknot.Component => (0 : Fin 2)) = {0} :=
  Finset.image_const ⟨unknot.comp 0, Finset.mem_univ _⟩ 0

/-- A grid diagram: the hat homology of the `2 × 2` diagram of the unknot over the field with two
elements, tensored with the `n_c - 1 = 1` factor of its one component, is of dimension one in
bidegree `(0, 0)`, as is the tilde homology of the diagram. -/
theorem hatTensorV_unknot_zero :
    Nonempty (unknot.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) unknot_comp_zero 0
      (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨hm, hone, h0, hz⟩ := unknot_facts
  unfold hatTensorV
  rw [unknot_image_zero, hm]
  obtain ⟨e₁⟩ := tensorV_single unknot (ZMod 2)
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0}) (unknot.comp 0) 0 (fun _ => 0)
  obtain ⟨e₂⟩ := h0
  have := hz (0 + 1) ((fun _ => 0) + Pi.single (unknot.comp 0) 1) (by
    intro h
    have := congrArg Prod.fst h
    simp at this)
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_right (ZMod 2)
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} 0 (fun _ => 0))
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} (0 + 1)
      ((fun _ => 0) + Pi.single (unknot.comp 0) 1))
  exact ⟨e₁.trans (e₃.trans e₂)⟩

/-- The same tensor product is of dimension one in bidegree `(-1, -1)`, from the generator of
the factor of Maslov grading `-1`. -/
theorem hatTensorV_unknot_neg_one :
    Nonempty (unknot.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) unknot_comp_zero (-1)
      (fun _ => -1) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨hm, hone, h0, hz⟩ := unknot_facts
  unfold hatTensorV
  rw [unknot_image_zero, hm]
  obtain ⟨e₁⟩ := tensorV_single unknot (ZMod 2)
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0}) (unknot.comp 0) (-1) (fun _ => -1)
  obtain ⟨e₂⟩ := h0
  obtain ⟨e₄⟩ := nonempty_congr unknot (ZMod 2) (unknot.gridHomology (ZMod 2) (fun _ => 1) {0})
    (d := -1 + 1) (d' := 0) (s := (fun _ => -1) + Pi.single (unknot.comp 0) 1)
    (s' := fun _ => 0) (by norm_num) (by
      rw [hone]
      funext c
      simp)
  have := hz (-1) (fun _ => -1) (by
    intro h
    have := congrArg Prod.fst h
    simp at this)
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_left (ZMod 2)
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} (-1) (fun _ => -1))
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0} (-1 + 1)
      ((fun _ => -1) + Pi.single (unknot.comp 0) 1))
  exact ⟨e₁.trans (e₃.trans (e₄.trans e₂))⟩

/-- The same tensor product vanishes in every bidegree other than `(0, 0)` and `(-1, -1)`: with
`n_c` factors in place of `n_c - 1` it would not vanish in bidegree `(-2, -2)`, and with none it
would vanish in bidegree `(-1, -1)`. -/
theorem hatTensorV_unknot_subsingleton (d : ℤ) (s : unknot.Component → ℚ)
    (hds : (d, s) ≠ (0, fun _ => 0)) (hds' : (d, s) ≠ (-1, fun _ => -1)) :
    Subsingleton (unknot.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) unknot_comp_zero d s) := by
  obtain ⟨hm, hone, h0, hz⟩ := unknot_facts
  unfold hatTensorV
  rw [unknot_image_zero, hm]
  obtain ⟨e₁⟩ := tensorV_single unknot (ZMod 2)
    (unknot.gridHomology (ZMod 2) (fun _ => 1) {0}) (unknot.comp 0) d s
  have h2 := hz d s hds
  have h3 := hz (d + 1) (s + Pi.single (unknot.comp 0) 1) (by
    intro h
    apply hds'
    have hd : d + 1 = 0 := congrArg Prod.fst h
    have hs : s + Pi.single (unknot.comp 0) 1 = fun _ => 0 := congrArg Prod.snd h
    refine Prod.ext (by show d = -1; omega) ?_
    show s = fun _ => -1
    rw [hone] at hs
    funext c
    have := congrFun hs c
    simp only [Pi.add_apply] at this
    linarith)
  exact e₁.toEquiv.subsingleton

/-- Proposition 2.15 of the source on the `2 × 2` diagram of the unknot, from the values of its
two sides: in every bidegree the tilde homology of the diagram is isomorphic to the summand of
its hat homology tensored with the one factor of its component.  Both are of dimension one in
the bidegrees `(0, 0)` and `(-1, -1)` and vanish in all the others. -/
theorem hatTensorV_unknot_tilde (d : ℤ) (s : unknot.Component → ℚ) :
    Nonempty (unknot.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
      unknot.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) unknot_comp_zero d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 2 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  by_cases h0 : (d, s) = (0, fun _ => 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    obtain ⟨e⟩ := hatTensorV_unknot_zero
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    obtain ⟨e'⟩ := unknotTwo_blockedHomology_tilde_zero (ZMod 2) (fun _ => 1)
    exact ⟨e'.trans e.symm⟩
  by_cases h1 : (d, s) = (-1, fun _ => -1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨e⟩ := hatTensorV_unknot_neg_one
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    obtain ⟨e'⟩ := unknotTwo_blockedHomology_tilde_negOne (ZMod 2) (fun _ => 1)
    exact ⟨e'.trans e.symm⟩
  have hsub := hatTensorV_unknot_subsingleton d s h0 h1
  have hsub' : Subsingleton (unknot.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_tilde_subsingleton (ZMod 2) (fun _ => 1) d s h0 h1
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The tensor product vanishes in a bidegree in which all the summands of `H` that it is made
of vanish. -/
theorem tensorV_subsingleton (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (m : G.Component → ℕ) (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ T : Finset (Σ c : G.Component, Fin (m c)),
      Subsingleton (H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))) :
    Subsingleton (G.tensorV k H m d s) := by
  unfold tensorV
  exact ⟨fun f g => funext fun T => (h T).elim (f T) (g T)⟩

/-- If the summands of `H` reached through at least one generator of Maslov grading `-1` vanish,
the tensor product has, in bidegree `(d, s)`, the summand of `H` of that bidegree only, from the
product of the generators of bidegree `(0, 0)`. -/
theorem tensorV_top (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (m : G.Component → ℕ) (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ T : Finset (Σ c : G.Component, Fin (m c)), T ≠ ∅ →
      Subsingleton (H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))) :
    Nonempty (G.tensorV k H m d s ≃ₗ[k] H d s) := by
  obtain ⟨e₂⟩ := nonempty_congr G k H
    (d := d + (∅ : Finset (Σ c : G.Component, Fin (m c))).card) (d' := d)
    (s := s + ∑ x ∈ (∅ : Finset (Σ c : G.Component, Fin (m c))), Pi.single x.1 1) (s' := s)
    (by simp) (by simp)
  have hbij : Function.Bijective
      (LinearMap.proj (R := k)
        (φ := fun T : Finset (Σ c : G.Component, Fin (m c)) =>
          H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1)) ∅) := by
    constructor
    · intro f g hfg
      funext T
      by_cases hT : T = ∅
      · subst hT
        exact hfg
      · exact (h T hT).elim _ _
    · intro y
      refine ⟨fun T => if hT : T = ∅ then hT ▸ y else 0, ?_⟩
      show (if hT : (∅ : Finset (Σ c : G.Component, Fin (m c))) = ∅ then hT ▸ y else 0) = y
      rw [dif_pos rfl]
  exact ⟨(LinearEquiv.ofBijective _ hbij).trans e₂⟩

/-- In bidegree `(-1, -1)` the tensor product of the hat homology of the `2 × 2` diagram of the
unknot with the factor of its component is not the hat homology: the first is of dimension one,
from the generator of the factor of bidegree `(-1, -1)`, and the second vanishes. -/
theorem hatTensorV_unknot_ne_hat :
    ¬ Nonempty (unknot.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) unknot_comp_zero (-1)
      (fun _ => -1) ≃ₗ[ZMod 2]
        unknot.gridHomology (ZMod 2) (fun _ => 1) {0} (-1) (fun _ => -1)) := by
  rintro ⟨e⟩
  obtain ⟨e'⟩ := hatTensorV_unknot_neg_one
  have hsub := unknot_facts.2.2.2 (-1) (fun _ => -1) (by
    intro h
    have := congrArg Prod.fst h
    simp at this)
  have h01 : (0 : ZMod 2) = 1 := (e'.symm.trans e).injective (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

/-- The grid diagram of grid number five with the `O` of column `i` in row `i` and its `X` in row
`i + 2` modulo `5`: a diagram of a trefoil.  It is `Grid.Diagram.trefoilFive`, written out. -/
def trefoil : Diagram 5 :=
  ⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩

/-- The `5 × 5` diagram of the trefoil has one component, which carries the column `0`: this
column is a choice of one `O` on every component. -/
theorem trefoil_comp_zero (c : trefoil.Component) : trefoil.comp 0 = c := by
  have hsub : Subsingleton trefoil.Component :=
    Fintype.card_le_one_iff_subsingleton.1 (le_of_eq trefoilFive_card_component)
  exact Subsingleton.elim _ _

/-- The set of the chosen columns of the `5 × 5` diagram of the trefoil is the column `0`. -/
theorem trefoil_image_zero :
    (Finset.univ.image fun _ : trefoil.Component => (0 : Fin 5)) = {0} :=
  Finset.image_const ⟨trefoil.comp 0, Finset.mem_univ _⟩ 0

/-- On the `5 × 5` diagram of the trefoil, a product of generators of the factors that takes
`j` generators of Maslov grading `-1` raises the Alexander grading of the summand of the hat
homology that it meets by `j`. -/
theorem trefoil_sum_single (m : trefoil.Component → ℕ)
    (T : Finset (Σ c : trefoil.Component, Fin (m c))) (c : trefoil.Component) :
    (∑ x ∈ T, (Pi.single x.1 1 : trefoil.Component → ℚ)) c = T.card := by
  rw [Finset.sum_apply]
  have h : ∀ x ∈ T, (Pi.single x.1 1 : trefoil.Component → ℚ) c = 1 := fun x _ => by
    rw [← trefoil_comp_zero c, ← trefoil_comp_zero x.1, Pi.single_eq_same]
  rw [Finset.sum_congr rfl h]
  simp

/-- A second grid diagram, with four factors: the hat homology of the `5 × 5` diagram of the
trefoil over the field with two elements, tensored with the `n_c - 1 = 4` factors of its one
component, is of dimension one in the bidegree `(2, 1)`, the highest Alexander grading, as is
the hat homology itself: every other product of generators of the factors meets the hat homology
in an Alexander grading above `1`, where it vanishes. -/
theorem hatTensorV_trefoil_two_one :
    Nonempty (trefoil.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) trefoil_comp_zero 2
      (fun _ => 1) ≃ₗ[ZMod 2] ZMod 2) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 5 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  unfold hatTensorV
  rw [trefoil_image_zero]
  obtain ⟨e₁⟩ := tensorV_top trefoil (ZMod 2) (trefoil.gridHomology (ZMod 2) (fun _ => 1) {0})
    (fun c => trefoil.numO c - 1) 2 (fun _ => 1) (fun T hT => by
      have hpos : (1 : ℚ) ≤ T.card := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_of_ne_empty hT)
      have key : ∀ c : trefoil.Component,
          1 < ((fun _ => 1) + ∑ x ∈ T, Pi.single x.1 1 : trefoil.Component → ℚ) c := fun c => by
        rw [Pi.add_apply, trefoil_sum_single _ T c]
        linarith
      rw [gridHomology_eq _ (ZMod 2) _ _ hS]
      exact trefoilFive_blockedHomology_subsingleton_of_lt (ZMod 2) _ _ _ key)
  have e₂ : Nonempty (trefoil.gridHomology (ZMod 2) (fun _ => 1) {0} 2 (fun _ => 1) ≃ₗ[ZMod 2]
      ZMod 2) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact trefoilFive_blockedHomology_two_one (ZMod 2) _
  obtain ⟨e₂⟩ := e₂
  exact ⟨e₁.trans e₂⟩

/-- On the `5 × 5` diagram of the trefoil the tensor product vanishes, like the hat homology, in
every bidegree whose Alexander grading is greater than `1`, the genus of the trefoil: the
factors only lower the Alexander grading. -/
theorem hatTensorV_trefoil_subsingleton_of_lt (d : ℤ) (s : trefoil.Component → ℚ)
    (hs : ∀ c, 1 < s c) :
    Subsingleton (trefoil.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0) trefoil_comp_zero d
      s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 5 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  unfold hatTensorV
  rw [trefoil_image_zero]
  refine tensorV_subsingleton trefoil (ZMod 2) _ _ d s fun T => ?_
  have key : ∀ c : trefoil.Component,
      1 < (s + ∑ x ∈ T, Pi.single x.1 1 : trefoil.Component → ℚ) c := fun c => by
    have hpos : (0 : ℚ) ≤ T.card := Nat.cast_nonneg _
    have := hs c
    rw [Pi.add_apply, trefoil_sum_single _ T c]
    linarith
  rw [gridHomology_eq _ (ZMod 2) _ _ hS]
  exact trefoilFive_blockedHomology_subsingleton_of_lt (ZMod 2) _ _ _ key

/-- The one component of the `5 × 5` diagram of the trefoil carries five `O`s, so the tensor
product has `n_c - 1 = 4` factors. -/
theorem trefoil_card_factors :
    Fintype.card (Σ c : trefoil.Component, Fin (trefoil.numO c - 1)) = 4 := by
  have hsub : Subsingleton trefoil.Component :=
    Fintype.card_le_one_iff_subsingleton.1 (le_of_eq trefoilFive_card_component)
  have hnum : ∀ c : trefoil.Component, trefoil.numO c - 1 = 4 := fun c => by
    show (trefoil.columns c).card - 1 = 4
    rw [show trefoil.columns c = Finset.univ from trefoilFive_columns c]
    rfl
  have hcard : Fintype.card trefoil.Component = 1 := trefoilFive_card_component
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun c _ => by rw [Fintype.card_fin, hnum c],
    Finset.sum_const, Finset.card_univ, hcard]
  rfl

/-- The tensor product counts the factors: on the `5 × 5` diagram of the trefoil, over the field
with two elements, its summand of bidegree `(1, 0)` is of dimension `5 = 1 + 4`.  The hat
homology is of dimension one in the bidegrees `(1, 0)` and `(2, 1)` and vanishes above; the
product of the generators of bidegree `(0, 0)` of the four factors meets it in bidegree `(1, 0)`,
and each of the four products with one generator of bidegree `(-1, -1)` meets it in bidegree
`(2, 1)`.  With five factors the dimension would be `6`, with none `1`. -/
theorem finrank_hatTensorV_trefoil_one_zero :
    Module.finrank (ZMod 2) (trefoil.hatTensorV (ZMod 2) (fun _ => 1) (fun _ => 0)
      trefoil_comp_zero 1 (fun _ => 0)) = 5 := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 5 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  have hfin : ∀ (d : ℤ) (s : trefoil.Component → ℚ),
      Module.Finite (ZMod 2) (trefoil.gridHomology (ZMod 2) (fun _ => 1) {0} d s) :=
    fun d s => trefoil.finite_gridHomology (ZMod 2) _ _ d s
  have hrank : ∀ T : Finset (Σ c : trefoil.Component, Fin (trefoil.numO c - 1)),
      Module.finrank (ZMod 2) (trefoil.gridHomology (ZMod 2) (fun _ => 1) {0} (1 + T.card)
        ((fun _ => 0) + ∑ x ∈ T, Pi.single x.1 1)) =
        (fun j : ℕ => if j = 0 then 1 else if j = 1 then 1 else 0) T.card := by
    intro T
    have hs : ((fun _ => 0) + ∑ x ∈ T, Pi.single x.1 1 : trefoil.Component → ℚ) =
        fun _ => (T.card : ℚ) := by
      funext c
      rw [Pi.add_apply, trefoil_sum_single _ T c, zero_add]
    rw [hs]
    rcases Nat.lt_or_ge T.card 2 with h2 | h2
    · rcases Nat.lt_or_ge T.card 1 with h1 | h1
      · have h0 : T.card = 0 := by omega
        rw [h0, gridHomology_eq _ (ZMod 2) _ _ hS]
        obtain ⟨e⟩ := trefoilFive_blockedHomology_one_zero (fun _ => 1)
        have hd : (1 : ℤ) + ((0 : ℕ) : ℤ) = 1 := by norm_num
        have hs0 : (fun _ : trefoil.Component => (((0 : ℕ)) : ℚ)) = fun _ => 0 := by
          funext c
          norm_num
        rw [hd, hs0]
        exact (LinearEquiv.finrank_eq e).trans (Module.finrank_self _)
      · have h1' : T.card = 1 := by omega
        rw [h1', gridHomology_eq _ (ZMod 2) _ _ hS]
        obtain ⟨e⟩ := trefoilFive_blockedHomology_two_one (ZMod 2) (fun _ => 1)
        have hd : (1 : ℤ) + ((1 : ℕ) : ℤ) = 2 := by norm_num
        have hs1 : (fun _ : trefoil.Component => (((1 : ℕ)) : ℚ)) = fun _ => 1 := by
          funext c
          norm_num
        rw [hd, hs1]
        exact (LinearEquiv.finrank_eq e).trans (Module.finrank_self _)
    · have hsub : Subsingleton (trefoil.gridHomology (ZMod 2) (fun _ => 1) {0} (1 + T.card)
          (fun _ => (T.card : ℚ))) := by
        have key : ∀ c : trefoil.Component, 1 < (fun _ : trefoil.Component => (T.card : ℚ)) c :=
          fun c => by
            show (1 : ℚ) < T.card
            exact_mod_cast h2
        rw [gridHomology_eq _ (ZMod 2) _ _ hS]
        exact trefoilFive_blockedHomology_subsingleton_of_lt (ZMod 2) _ _ _ key
      rw [Module.finrank_zero_of_subsingleton]
      have h0 : T.card ≠ 0 := by omega
      have h1 : T.card ≠ 1 := by omega
      simp [h0, h1]
  unfold hatTensorV
  rw [trefoil_image_zero]
  unfold tensorV
  change Module.finrank (ZMod 2)
    ((T : Finset (Σ c : trefoil.Component, Fin (trefoil.numO c - 1))) →
      trefoil.gridHomology (ZMod 2) (fun _ => 1) {0} (1 + T.card)
        ((fun _ => 0) + ∑ x ∈ T, Pi.single x.1 1)) = 5
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun T _ => hrank T,
    ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun j : ℕ => if j = 0 then 1 else if j = 1 then 1 else 0),
    Finset.card_univ, trefoil_card_factors]
  decide

/-- Two factors, of the components `c` and `c'`: the summand of bidegree `(d, s)` of the tensor
product with `V_c` and `V_c'` is the sum of four summands of `H`, one for each product of
generators of the two factors; the Alexander multi-grading is shifted by the basis vector of
`c` for the second generator of `V_c` and by that of `c'` for the second generator of `V_c'`. -/
theorem tensorV_single_add_single (k : Type*) [CommRing k]
    (H : ℤ → (G.Component → ℚ) → ModuleCat k) (c c' : G.Component) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.tensorV k H (Pi.single c 1 + Pi.single c' 1) d s ≃ₗ[k]
      ((H d s × H (d + 1) (s + Pi.single c 1)) ×
        (H (d + 1) (s + Pi.single c' 1) ×
          H (d + 1 + 1) (s + Pi.single c' 1 + Pi.single c 1)))) := by
  obtain ⟨e₁⟩ := tensorV_add_single G k H (Pi.single c 1) c' d s
  obtain ⟨e₂⟩ := tensorV_single G k H c d s
  obtain ⟨e₃⟩ := tensorV_single G k H c (d + 1) (s + Pi.single c' 1)
  exact ⟨e₁.trans (LinearEquiv.prodCongr e₂ e₃)⟩

set_option maxRecDepth 100000 in
/-- The facts on the `4 × 4` diagram of the Hopf link behind the tests below: its link has two
components, through the columns `0` and `1`, and each of them carries two `O`s, so that there is
one factor for each component. -/
theorem hopf_facts :
    hopfFour.comp 0 ≠ hopfFour.comp 1 ∧
      (Finset.univ : Finset hopfFour.Component) = {hopfFour.comp 0, hopfFour.comp 1} ∧
      (fun c : hopfFour.Component => hopfFour.numO c - 1) =
        Pi.single (hopfFour.comp 0) 1 + Pi.single (hopfFour.comp 1) 1 := by
  have hne : hopfFour.comp 0 ≠ hopfFour.comp 1 := by decide +kernel
  have huniv : (Finset.univ : Finset hopfFour.Component) = {hopfFour.comp 0, hopfFour.comp 1} := by
    decide +kernel
  have h0 : hopfFour.numO (hopfFour.comp 0) = 2 := by decide +kernel
  have h1 : hopfFour.numO (hopfFour.comp 1) = 2 := by decide +kernel
  refine ⟨hne, huniv, ?_⟩
  funext c
  have hc : c ∈ ({hopfFour.comp 0, hopfFour.comp 1} : Finset hopfFour.Component) :=
    huniv ▸ Finset.mem_univ c
  rcases Finset.mem_insert.1 hc with rfl | hc
  · rw [h0, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]
    rfl
  · rw [Finset.mem_singleton.1 hc, h1, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm]

/-- The grid homology of the `4 × 4` diagram of the Hopf link over the field with two elements,
with any set `Z` of variables set to zero, tensored with one factor for each of the two
components `c` and `c'`: in Maslov grading `0` and in the Alexander multi-grading that is `-1/2`
on `c` and `1/2` on `c'`, it is the sum of the homology in that bidegree and of one copy of the
field.  The copy comes from the top generator, of Maslov grading `1` and Alexander multi-grading
`(1/2, 1/2)`, and the second generator of the factor of `c`. -/
theorem tensorV_hopf_sub_single (Z : Finset (Fin 4)) {c c' : hopfFour.Component} (hcc : c ≠ c')
    (huniv : (Finset.univ : Finset hopfFour.Component) = {c, c'}) :
    Nonempty (hopfFour.tensorV (ZMod 2) (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z)
        (Pi.single c 1 + Pi.single c' 1) 0 ((fun _ => 1 / 2) - Pi.single c 1) ≃ₗ[ZMod 2]
      (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z 0 ((fun _ => 1 / 2) - Pi.single c 1) ×
        ZMod 2)) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  obtain ⟨e⟩ := tensorV_single_add_single hopfFour (ZMod 2)
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z) c c' 0 ((fun _ => 1 / 2) - Pi.single c 1)
  obtain ⟨e₁⟩ := nonempty_congr hopfFour (ZMod 2) (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z)
    (d := 0 + 1) (d' := 1) (s := (fun _ => 1 / 2) - Pi.single c 1 + Pi.single c 1)
    (s' := fun _ => 1 / 2) (by norm_num) (by simp)
  have e₂ : Nonempty (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2]
      ZMod 2) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) _ Z
  obtain ⟨e₂⟩ := e₂
  have h3 : Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z (0 + 1)
      ((fun _ => 1 / 2) - Pi.single c 1 + Pi.single c' 1)) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    refine hopfFour_blockedHomology_subsingleton (ZMod 2) _ Z _ _ ?_ fun h => ?_
    · rw [huniv, Finset.sum_pair hcc]
      simp [Pi.single_eq_of_ne hcc, Pi.single_eq_of_ne hcc.symm]
      norm_num
    · have := congrFun (congrArg Prod.snd h) c
      simp [Pi.single_eq_of_ne hcc] at this
  have h4 : Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z (0 + 1 + 1)
      ((fun _ => 1 / 2) - Pi.single c 1 + Pi.single c' 1 + Pi.single c 1)) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    refine hopfFour_blockedHomology_subsingleton (ZMod 2) _ Z _ _ ?_ fun h => ?_
    · rw [huniv, Finset.sum_pair hcc]
      simp [Pi.single_eq_of_ne hcc, Pi.single_eq_of_ne hcc.symm]
      norm_num
    · have := congrArg Prod.fst h
      simp at this
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_right (ZMod 2)
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z 0 ((fun _ => 1 / 2) - Pi.single c 1) ×
      hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z (0 + 1)
        ((fun _ => 1 / 2) - Pi.single c 1 + Pi.single c 1))
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z (0 + 1)
        ((fun _ => 1 / 2) - Pi.single c 1 + Pi.single c' 1) ×
      hopfFour.gridHomology (ZMod 2) (fun _ => 1) Z (0 + 1 + 1)
        ((fun _ => 1 / 2) - Pi.single c 1 + Pi.single c' 1 + Pi.single c 1))
  exact ⟨e.trans (e₃.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (e₁.trans e₂)))⟩

/-- A link with two components: the hat homology of the `4 × 4` diagram of the Hopf link over
the field with two elements, for any choice `u` of one `O` on each component, tensored with the
`n_c - 1 = 1` factor of each of the two components.  Its summand of bidegree `(d, s)` is the sum
of four summands of the hat homology: of bidegree `(d, s)`, of bidegree `(d + 1, s + e₀)`, of
bidegree `(d + 1, s + e₁)` and of bidegree `(d + 2, s + e₀ + e₁)`, where `e₀` and `e₁` are the
basis vectors of the components through the columns `0` and `1`.  The factor of a component
shifts the Alexander grading of that component only. -/
theorem hatTensorV_hopf (u : hopfFour.Component → Fin 4) (hu : ∀ c, hopfFour.comp (u c) = c)
    (d : ℤ) (s : hopfFour.Component → ℚ) :
    Nonempty (hopfFour.hatTensorV (ZMod 2) (fun _ => 1) u hu d s ≃ₗ[ZMod 2]
      ((hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s ×
          hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + 1)
            (s + Pi.single (hopfFour.comp 0) 1)) ×
        (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + 1)
            (s + Pi.single (hopfFour.comp 1) 1) ×
          hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + 1 + 1)
            (s + Pi.single (hopfFour.comp 1) 1 + Pi.single (hopfFour.comp 0) 1)))) := by
  obtain ⟨-, -, hm⟩ := hopf_facts
  unfold hatTensorV
  rw [hm]
  exact tensorV_single_add_single hopfFour (ZMod 2) _ _ _ d s

/-- The top of the Hopf link: in Maslov grading `1` and Alexander multi-grading `(1/2, 1/2)` the
hat homology of the `4 × 4` diagram of the Hopf link tensored with the two factors is of
dimension one, as is the hat homology there: no second generator of a factor contributes. -/
theorem hatTensorV_hopf_top (u : hopfFour.Component → Fin 4)
    (hu : ∀ c, hopfFour.comp (u c) = c) :
    Nonempty (hopfFour.hatTensorV (ZMod 2) (fun _ => 1) u hu 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2]
      ZMod 2) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  obtain ⟨hne, huniv, -⟩ := hopf_facts
  obtain ⟨e⟩ := hatTensorV_hopf u hu 1 (fun _ => 1 / 2)
  have e₂ : Nonempty (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) 1
      (fun _ => 1 / 2) ≃ₗ[ZMod 2] ZMod 2) := by
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) _ _
  obtain ⟨e₂⟩ := e₂
  have hsub : ∀ (d : ℤ) (s : hopfFour.Component → ℚ), d ≠ 1 → 1 ≤ ∑ c, s c →
      Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s) := by
    intro d s hd hs
    rw [gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_subsingleton (ZMod 2) _ _ d s hs
      fun h => hd (congrArg Prod.fst h)
  have h1 := hsub (1 + 1) ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 0) 1) (by norm_num) (by
    rw [huniv, Finset.sum_pair hne]
    simp [Pi.single_eq_of_ne hne.symm]
    norm_num)
  have h2 := hsub (1 + 1) ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 1) 1) (by norm_num) (by
    rw [huniv, Finset.sum_pair hne]
    simp [Pi.single_eq_of_ne hne]
    norm_num)
  have h3 := hsub (1 + 1 + 1)
    ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 1) 1 + Pi.single (hopfFour.comp 0) 1)
    (by norm_num) (by
    rw [huniv, Finset.sum_pair hne]
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    norm_num)
  obtain ⟨e₃⟩ := nonempty_prod_of_subsingleton_right (ZMod 2)
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) 1 (fun _ => 1 / 2) ×
      hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (1 + 1)
        ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 0) 1))
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (1 + 1)
        ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 1) 1) ×
      hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (1 + 1 + 1)
        ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 1) 1 + Pi.single (hopfFour.comp 0) 1))
  obtain ⟨e₄⟩ := nonempty_prod_of_subsingleton_right (ZMod 2)
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) 1 (fun _ => 1 / 2))
    (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (1 + 1)
      ((fun _ => 1 / 2) + Pi.single (hopfFour.comp 0) 1))
  exact ⟨e.trans (e₃.trans (e₄.trans e₂))⟩

/-- One step below the top of the Hopf link, on either component `c`: in Maslov grading `0` and
in the Alexander multi-grading that is `-1/2` on `c` and `1/2` on the other component, the hat
homology of the `4 × 4` diagram of the Hopf link tensored with the two factors is the sum of the
hat homology in that bidegree and of one copy of the field, which comes from the top generator
and the second generator of the factor of `c`.  If the factors shifted the Alexander gradings of
both components at once there would be no such copy, and if both factors shifted the grading of
one fixed component there would be two copies for that component and none for the other. -/
theorem hatTensorV_hopf_sub_single (u : hopfFour.Component → Fin 4)
    (hu : ∀ c, hopfFour.comp (u c) = c) (c : hopfFour.Component) :
    Nonempty (hopfFour.hatTensorV (ZMod 2) (fun _ => 1) u hu 0
        ((fun _ => 1 / 2) - Pi.single c 1) ≃ₗ[ZMod 2]
      (hopfFour.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) 0
        ((fun _ => 1 / 2) - Pi.single c 1) × ZMod 2)) := by
  obtain ⟨hne, huniv, hm⟩ := hopf_facts
  unfold hatTensorV
  rw [hm]
  have hc : c ∈ ({hopfFour.comp 0, hopfFour.comp 1} : Finset hopfFour.Component) :=
    huniv ▸ Finset.mem_univ c
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact tensorV_hopf_sub_single _ hne huniv
  · rw [Finset.mem_singleton.1 hc, add_comm (Pi.single (hopfFour.comp 0) 1)]
    exact tensorV_hopf_sub_single _ hne.symm (by rw [huniv, Finset.pair_comm])

/-- The columns of the two components of the `4 × 4` diagram of the Hopf link: every component
is the component of the column `0`, which carries the columns `0` and `2`, or the component of
the column `1`, which carries the columns `1` and `3`. -/
theorem hopf_columns :
    (∀ c : hopfFour.Component, c = hopfFour.comp 0 ∨ c = hopfFour.comp 1) ∧
      hopfFour.columns (hopfFour.comp 0) = {0, 2} ∧
      hopfFour.columns (hopfFour.comp 1) = {1, 3} := by
  decide +kernel

/-- A choice of one `O` on every component of the `4 × 4` diagram of the Hopf link: the column
`0` on the component of the column `0` and the column `1` on the other component. -/
def hopfColumn (c : hopfFour.Component) : Fin 4 := if c = hopfFour.comp 0 then 0 else 1

/-- The chosen column of a component lies on it. -/
theorem hopf_comp_hopfColumn (c : hopfFour.Component) : hopfFour.comp (hopfColumn c) = c := by
  revert c
  decide +kernel

/-- The set of the chosen columns of the `4 × 4` diagram of the Hopf link. -/
theorem hopf_image_hopfColumn : Finset.univ.image hopfColumn = {0, 1} := by
  decide +kernel

/-- The bidegree of a generator `U^m x` of the `4 × 4` diagram of the Hopf link in which the
variables of the columns `0` and `1` do not occur. -/
theorem hopf_generatorDegree (x : Equiv.Perm (Fin 4)) (m : Fin 4 → ℕ) (h0 : m 0 = 0)
    (h1 : m 1 = 0) :
    hopfFour.generatorDegree (x, m) =
      (hopfFour.maslov x - 2 * ((m 2 : ℤ) + m 3),
        fun c => hopfFour.alexander x c - if c = hopfFour.comp 0 then (m 2 : ℚ) else m 3) := by
  obtain ⟨hc, hcol0, hcol1⟩ := hopf_columns
  have hne := hopf_facts.1
  unfold generatorDegree
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp [Fin.sum_univ_four, h0, h1]
  · rcases hc c with rfl | rfl
    · simp [hcol0, h0]
    · simp [hcol1, h1, hne.symm]

/-- The bidegree of a generator `U^m x` of the `4 × 4` diagram of the Hopf link in which the
variables of the columns `0` and `1` do not occur, compared with a given bidegree. -/
theorem hopf_generatorDegree_eq_iff (x : Equiv.Perm (Fin 4)) (m : Fin 4 → ℕ) (h0 : m 0 = 0)
    (h1 : m 1 = 0) (d : ℤ) (s : hopfFour.Component → ℚ) :
    hopfFour.generatorDegree (x, m) = (d, s) ↔
      hopfFour.maslov x - 2 * ((m 2 : ℤ) + m 3) = d ∧
        hopfFour.alexander x (hopfFour.comp 0) - (m 2 : ℚ) = s (hopfFour.comp 0) ∧
        hopfFour.alexander x (hopfFour.comp 1) - (m 3 : ℚ) = s (hopfFour.comp 1) := by
  obtain ⟨hc, -, -⟩ := hopf_columns
  have hne := hopf_facts.1
  rw [hopf_generatorDegree x m h0 h1, Prod.mk.injEq]
  refine and_congr Iff.rfl ⟨fun h => ⟨?_, ?_⟩, fun h => funext fun c => ?_⟩
  · have := congrFun h (hopfFour.comp 0)
    simpa using this
  · have := congrFun h (hopfFour.comp 1)
    simpa [hne.symm] using this
  · rcases hc c with rfl | rfl
    · simpa using h.1
    · simpa [hne.symm] using h.2

/-- `hopfFits d s x`: by its gradings, the state `x` of the `4 × 4` diagram of the Hopf link
underlies a generator `U^m x` of bidegree `(d, s)` without the variables of the columns `0` and
`1`: `A_c(x) ≥ s_c` on both components `c` and `M(x) - 2 ∑ (A_c(x) - s_c) = d`. -/
def hopfFits (d : ℤ) (s : hopfFour.Component → ℚ) (x : Equiv.Perm (Fin 4)) : Prop :=
  0 ≤ hopfFour.alexander x (hopfFour.comp 0) - s (hopfFour.comp 0) ∧
    0 ≤ hopfFour.alexander x (hopfFour.comp 1) - s (hopfFour.comp 1) ∧
    (hopfFour.maslov x : ℚ) - 2 * (hopfFour.alexander x (hopfFour.comp 0) - s (hopfFour.comp 0) +
      (hopfFour.alexander x (hopfFour.comp 1) - s (hopfFour.comp 1))) = d

/-- Whether a state fits a bidegree can be decided by evaluation. -/
instance (d : ℤ) (s : hopfFour.Component → ℚ) (x : Equiv.Perm (Fin 4)) :
    Decidable (hopfFits d s x) := by
  unfold hopfFits
  infer_instance

/-- The exponents of the generator `U^m x` of Alexander multi-grading `s` at a state `x` that
fits: `A_c(x) - s_c` for the variables of the columns `2` and `3`, none for the others. -/
def hopfExponent (s : hopfFour.Component → ℚ) (x : Equiv.Perm (Fin 4)) : Fin 4 → ℕ :=
  ![0, 0, (hopfFour.alexander x (hopfFour.comp 0) - s (hopfFour.comp 0)).num.toNat,
    (hopfFour.alexander x (hopfFour.comp 1) - s (hopfFour.comp 1)).num.toNat]

/-- There is no generator of bidegree `(d, s)` of the `4 × 4` diagram of the Hopf link without
the variables of the columns `0` and `1`, when no state fits the bidegree. -/
theorem hopf_generatorDegree_ne (d : ℤ) (s : hopfFour.Component → ℚ)
    (h : ∀ x : Equiv.Perm (Fin 4), ¬ hopfFits d s x)
    (g : Equiv.Perm (Fin 4) × (Fin 4 → ℕ)) (hg : ∀ i ∈ ({0, 1} : Finset (Fin 4)), g.2 i = 0) :
    hopfFour.generatorDegree g ≠ (d, s) := by
  obtain ⟨x, m⟩ := g
  intro hdeg
  obtain ⟨hd, hs0, hs1⟩ :=
    (hopf_generatorDegree_eq_iff x m (hg 0 (by decide)) (hg 1 (by decide)) d s).1 hdeg
  refine h x ⟨?_, ?_, ?_⟩
  · rw [← hs0]
    simp
  · rw [← hs1]
    simp
  · rw [← hs0, ← hs1, ← hd]
    push_cast
    ring

/-- The generators of bidegree `(d, s)` of the `4 × 4` diagram of the Hopf link without the
variables of the columns `0` and `1` are the members of the family `b`, provided each member is
such a generator and every state that fits the bidegree occurs in `b` with its exponents. -/
theorem hopf_range_eq (d : ℤ) (s : hopfFour.Component → ℚ) {q : ℕ}
    (b : Fin q → Equiv.Perm (Fin 4) × (Fin 4 → ℕ))
    (h1 : ∀ j, (∀ i ∈ ({0, 1} : Finset (Fin 4)), (b j).2 i = 0) ∧
      hopfFour.generatorDegree (b j) = (d, s))
    (h2 : ∀ x : Equiv.Perm (Fin 4), hopfFits d s x → ∃ j, b j = (x, hopfExponent s x)) :
    Set.range b = {g | (∀ i ∈ ({0, 1} : Finset (Fin 4)), g.2 i = 0) ∧
      hopfFour.generatorDegree g = (d, s)} := by
  ext ⟨x, m⟩
  constructor
  · rintro ⟨j, hj⟩
    have := h1 j
    rw [hj] at this
    exact this
  · rintro ⟨hZ, hdeg⟩
    have h0 := hZ 0 (by decide)
    have h1' := hZ 1 (by decide)
    obtain ⟨hd, hs0, hs1⟩ := (hopf_generatorDegree_eq_iff x m h0 h1' d s).1 hdeg
    have e0 : hopfFour.alexander x (hopfFour.comp 0) - s (hopfFour.comp 0) = (m 2 : ℚ) := by
      rw [← hs0]
      ring
    have e1 : hopfFour.alexander x (hopfFour.comp 1) - s (hopfFour.comp 1) = (m 3 : ℚ) := by
      rw [← hs1]
      ring
    obtain ⟨j, hj⟩ := h2 x ⟨by rw [e0]; positivity, by rw [e1]; positivity, by
      rw [e0, e1, ← hd]
      push_cast
      ring⟩
    refine ⟨j, hj.trans ?_⟩
    unfold hopfExponent
    rw [e0, e1, Rat.num_natCast, Rat.num_natCast, Int.toNat_natCast, Int.toNat_natCast]
    congr 1
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1'.symm
    · rfl
    · rfl

/-- The Alexander multi-grading of the `4 × 4` diagram of the Hopf link with entry `a` at the
component of the column `0` and entry `b` at the other component. -/
def hopfGrading (a b : ℚ) : hopfFour.Component → ℚ := fun c => if c = hopfFour.comp 0 then a else b

/-- The hat homology of the `4 × 4` diagram of the Hopf link, over the field with two elements
and with the variables of the columns `0` and `1` set to zero, vanishes in a bidegree `(d, s)`
without generators: when no state fits the bidegree. -/
theorem hopf_hat_subsingleton (d : ℤ) (s : hopfFour.Component → ℚ)
    (h : ∀ x : Equiv.Perm (Fin 4), ¬ hopfFits d s x) :
    Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  rw [gridHomology_eq _ (ZMod 2) _ _ hS]
  exact hopfFour.blockedHomology_subsingleton_of_forall_ne (ZMod 2) _ _ d s
    fun g hg => hopf_generatorDegree_ne d s h g hg

/-- The generators of the `4 × 4` diagram of the Hopf link of bidegree `(0, (-1/2, 1/2))`. -/
def hopfGensSingle : Fin 2 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The generator of the `4 × 4` diagram of the Hopf link of bidegree `(-1, (-1/2, 1/2))`: the
variable of the column `2` times the state `i ↦ i + 2`. -/
def hopfTargetsSingle : Fin 1 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, ![0, 0, 1, 0])]

/-- The rectangles leaving the generators of bidegree `(0, (-1/2, 1/2))` that the differential
counts: the columns of each rectangle and the index of the generator reached. -/
def hopfHintsSingle : Fin 2 → List ((Fin 4 × Fin 4) × Fin 1) :=
  ![[((2, 3), 0)], [((1, 0), 0)]]

/-- The hat homology of the `4 × 4` diagram of the Hopf link over the field with two elements is
of dimension one in the bidegree `(0, (-1/2, 1/2))`: the two generators have the same boundary,
and there is no generator of Maslov grading `1`. -/
theorem hopf_hat_zero_single :
    Nonempty (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} 0 (hopfGrading (-1 / 2) (1 / 2))
      ≃ₗ[ZMod 2] ZMod 2) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  rw [gridHomology_eq _ (ZMod 2) _ _ hS]
  obtain ⟨e⟩ := hopfFour.nonempty_blockedHomology_linearEquiv_of_hints (fun _ => 1) {0, 1} 0 1
    (by norm_num) (hopfGrading (-1 / 2) (1 / 2)) Fin.elim0 hopfGensSingle hopfTargetsSingle
    (fun i => i.elim0) (by decide +kernel) (by decide +kernel)
    (hopf_range_eq 1 _ Fin.elim0 (fun j => j.elim0) (by decide +kernel))
    (hopf_range_eq 0 _ hopfGensSingle (by decide +kernel) (by decide +kernel))
    (fun i => i.elim0) hopfHintsSingle (fun i => i.elim0) (by decide +kernel)
    (Matrix.of ![![1], ![1]]) (Matrix.of ![![1, 0]]) 0 (Matrix.of ![![0], ![1]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

/-- The generators of the `4 × 4` diagram of the Hopf link of bidegree `(0, (-1/2, -1/2))`. -/
def hopfGensBoth : Fin 2 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The generators of the `4 × 4` diagram of the Hopf link of bidegree `(-1, (-1/2, -1/2))`. -/
def hopfTargetsBoth : Fin 8 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The rectangles leaving the generators of bidegree `(0, (-1/2, -1/2))` that the differential
counts: the columns of each rectangle and the index of the generator reached. -/
def hopfHintsBoth : Fin 2 → List ((Fin 4 × Fin 4) × Fin 8) :=
  ![[((0, 1), 0), ((1, 2), 1), ((2, 3), 2), ((3, 0), 3)],
    [((0, 1), 4), ((1, 2), 5), ((2, 3), 6), ((3, 0), 7)]]

/-- The hat homology of the `4 × 4` diagram of the Hopf link over the field with two elements
vanishes in the bidegree `(0, (-1/2, -1/2))`: the boundaries of the two generators are linearly
independent, and there is no generator of Maslov grading `1`. -/
theorem hopf_hat_zero_both :
    Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} 0
      (hopfGrading (-1 / 2) (-1 / 2))) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  rw [gridHomology_eq _ (ZMod 2) _ _ hS]
  obtain ⟨e⟩ := hopfFour.nonempty_blockedHomology_linearEquiv_of_hints (fun _ => 1) {0, 1} 0 1
    (by norm_num) (hopfGrading (-1 / 2) (-1 / 2)) Fin.elim0 hopfGensBoth hopfTargetsBoth
    (fun i => i.elim0) (by decide +kernel) (by decide +kernel)
    (hopf_range_eq 1 _ Fin.elim0 (fun j => j.elim0) (by decide +kernel))
    (hopf_range_eq 0 _ hopfGensBoth (by decide +kernel) (by decide +kernel))
    (fun i => i.elim0) hopfHintsBoth (fun i => i.elim0) (by decide +kernel)
    (0 : Matrix (Fin 2) (Fin 0) (ZMod 2)) (0 : Matrix (Fin 0) (Fin 2) (ZMod 2)) 0
    (Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.toEquiv.subsingleton

/-- A constant Alexander multi-grading of the `4 × 4` diagram of the Hopf link. -/
theorem hopfGrading_const (a : ℚ) : (fun _ : hopfFour.Component => a) = hopfGrading a a := by
  funext c
  unfold hopfGrading
  split_ifs <;> rfl

/-- Adding the basis vector of the component of the column `0`. -/
theorem hopfGrading_add_single_zero (a b : ℚ) :
    hopfGrading a b + Pi.single (hopfFour.comp 0) 1 = hopfGrading (a + 1) b := by
  obtain ⟨hc, -, -⟩ := hopf_columns
  have hne := hopf_facts.1
  funext c
  rcases hc c with rfl | rfl
  · simp [hopfGrading]
  · simp [hopfGrading, hne.symm]

/-- Adding the basis vector of the component of the column `1`. -/
theorem hopfGrading_add_single_one (a b : ℚ) :
    hopfGrading a b + Pi.single (hopfFour.comp 1) 1 = hopfGrading a (b + 1) := by
  obtain ⟨hc, -, -⟩ := hopf_columns
  have hne := hopf_facts.1
  funext c
  rcases hc c with rfl | rfl
  · simp [hopfGrading, hne]
  · simp [hopfGrading, hne.symm]

/-- Subtracting the basis vector of the component of the column `0`. -/
theorem hopfGrading_sub_single_zero (a b : ℚ) :
    hopfGrading a b - Pi.single (hopfFour.comp 0) 1 = hopfGrading (a - 1) b := by
  rw [sub_eq_iff_eq_add, hopfGrading_add_single_zero, sub_add_cancel]

/-- Subtracting the basis vector of the component of the column `1`. -/
theorem hopfGrading_sub_single_one (a b : ℚ) :
    hopfGrading a b - Pi.single (hopfFour.comp 1) 1 = hopfGrading a (b - 1) := by
  rw [sub_eq_iff_eq_add, hopfGrading_add_single_one, sub_add_cancel]

/-- The value one step below the top on one component, for the columns `0` and `1` as the
choice of one `O` on each component: over the field with two elements, the hat homology of the
`4 × 4` diagram of the Hopf link tensored with the two factors is of dimension two in the
bidegree `(0, (1/2, 1/2) - e)`, where `e` is the basis vector of the component of the column
`0`.  One dimension is the hat homology of that bidegree, the other is the top generator, of
bidegree `(1, (1/2, 1/2))`, times the generator of bidegree `(-1, -e)` of the factor of that
component.  If that generator were shifted in both components the dimension would be one, and
with two factors for every component it would be three. -/
theorem hatTensorV_hopf_sub_single_equiv_prod :
    Nonempty (hopfFour.hatTensorV (ZMod 2) (fun _ => 1) hopfColumn hopf_comp_hopfColumn 0
      ((fun _ => 1 / 2) - Pi.single (hopfFour.comp 0) 1) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := hatTensorV_hopf_sub_single hopfColumn hopf_comp_hopfColumn (hopfFour.comp 0)
  have hs : ((fun _ => 1 / 2) - Pi.single (hopfFour.comp 0) 1 : hopfFour.Component → ℚ) =
      hopfGrading (-1 / 2) (1 / 2) := by
    rw [hopfGrading_const, hopfGrading_sub_single_zero]
    norm_num
  rw [hopf_image_hopfColumn, hs] at e
  rw [hs]
  obtain ⟨eA⟩ := hopf_hat_zero_single
  exact ⟨e.trans (eA.prodCongr (LinearEquiv.refl _ _))⟩

/-- A shift of both components at once does not occur, for the columns `0` and `1` as the
choice of one `O` on each component: over the field with two elements, the hat homology of the
`4 × 4` diagram of the Hopf link tensored with the two factors vanishes in the bidegree
`(0, (1/2, 1/2) - e - e')`, where `e` and `e'` are the basis vectors of the two components.  If
the generator of Maslov grading `-1` of a factor were shifted in both components, its product
with the top generator, of bidegree `(1, (1/2, 1/2))`, would lie in this bidegree. -/
theorem hatTensorV_hopf_sub_both_subsingleton :
    Subsingleton (hopfFour.hatTensorV (ZMod 2) (fun _ => 1) hopfColumn hopf_comp_hopfColumn 0
      ((fun _ => 1 / 2) - Pi.single (hopfFour.comp 0) 1 - Pi.single (hopfFour.comp 1) 1)) := by
  have hs : ((fun _ => 1 / 2) - Pi.single (hopfFour.comp 0) 1 - Pi.single (hopfFour.comp 1) 1 :
      hopfFour.Component → ℚ) = hopfGrading (-1 / 2) (-1 / 2) := by
    rw [hopfGrading_const, hopfGrading_sub_single_zero, hopfGrading_sub_single_one]
    norm_num
  rw [hs]
  obtain ⟨e⟩ := hatTensorV_hopf hopfColumn hopf_comp_hopfColumn 0 (hopfGrading (-1 / 2) (-1 / 2))
  rw [hopf_image_hopfColumn] at e
  have hA := hopf_hat_zero_both
  have hB : Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} (0 + 1)
      (hopfGrading (-1 / 2) (-1 / 2) + Pi.single (hopfFour.comp 0) 1)) := by
    rw [hopfGrading_add_single_zero]
    exact hopf_hat_subsingleton _ _ (by decide +kernel)
  have hC : Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} (0 + 1)
      (hopfGrading (-1 / 2) (-1 / 2) + Pi.single (hopfFour.comp 1) 1)) := by
    rw [hopfGrading_add_single_one]
    exact hopf_hat_subsingleton _ _ (by decide +kernel)
  have hD : Subsingleton (hopfFour.gridHomology (ZMod 2) (fun _ => 1) {0, 1} (0 + 1 + 1)
      (hopfGrading (-1 / 2) (-1 / 2) + Pi.single (hopfFour.comp 1) 1 +
        Pi.single (hopfFour.comp 0) 1)) := by
    rw [hopfGrading_add_single_one, hopfGrading_add_single_zero]
    exact hopf_hat_subsingleton _ _ (by decide +kernel)
  exact e.toEquiv.subsingleton

/-- Finiteness: if the hat homology is finitely generated in every bidegree, so is its tensor
product with the modules `V_c`. -/
theorem hatTensorV_finite (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c)
    (hH : ∀ d s, Module.Finite k (G.gridHomology k S (Finset.univ.image u) d s)) (d : ℤ)
    (s : G.Component → ℚ) : Module.Finite k (G.hatTensorV k S u hu d s) :=
  tensorV_finite G k _ hH _ d s

end TensorVSanity

end Diagram

end Grid
