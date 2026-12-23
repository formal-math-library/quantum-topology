import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearPieces
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Presentation.Equations

/-!
# Split pairs and change of scalars

The data that make the classes of the pairs `(z, v)`, `d z = ∑ vᵢ · dxᵢ`, free once an element `g`
is inverted, and the linear complex split exact above degree one. Being given by linear maps they
survive every change of scalars in which `g` is a unit.

* `DerivedGeometry.Amplitude.SplitPairs G x g`: the data;
* `DerivedGeometry.Amplitude.SplitPairs.exists_span`, `eq_zero_of_relation`,
  `exists_linear_primitive`: the three consequences over another algebra.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Amplitude

section ChangeScalars

variable {H B : Type u} [CommRing H] [CommRing B] (ψ : H →+* B) {ι ι' : Type u}

/-- Change of scalars in the coefficients. -/
noncomputable def push : (ι →₀ H) →ₛₗ[ψ] (ι →₀ B) where
  toFun := Finsupp.mapRange ψ ψ.map_zero
  map_add' := Finsupp.mapRange_add ψ.map_add
  map_smul' c z := Finsupp.ext fun i => by simp

theorem push_apply (z : ι →₀ H) (i : ι) : push ψ z i = ψ (z i) := rfl

theorem push_single (i : ι) (c : H) : push ψ (Finsupp.single i c) = Finsupp.single i (ψ c) :=
  Finsupp.mapRange_single (hf := ψ.map_zero)

/-- A linear map after change of scalars. -/
noncomputable def extendMap (f : (ι →₀ H) →ₗ[H] (ι' →₀ H)) : (ι →₀ B) →ₗ[B] (ι' →₀ B) :=
  Finsupp.linearCombination B fun i => push ψ (f (Finsupp.single i 1))

theorem extendMap_single (f : (ι →₀ H) →ₗ[H] (ι' →₀ H)) (i : ι) (c : B) :
    extendMap ψ f (Finsupp.single i c) = c • push ψ (f (Finsupp.single i 1)) :=
  Finsupp.linearCombination_single _ _ _

theorem extendMap_push (f : (ι →₀ H) →ₗ[H] (ι' →₀ H)) (z : ι →₀ H) :
    extendMap ψ f (push ψ z) = push ψ (f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i c =>
    rw [push_single, extendMap_single, ← Finsupp.smul_single_one i c, map_smul, map_smulₛₗ]

/-- A linear form after change of scalars. -/
noncomputable def extendForm (f : (ι →₀ H) →ₗ[H] H) : (ι →₀ B) →ₗ[B] B :=
  Finsupp.linearCombination B fun i => ψ (f (Finsupp.single i 1))

theorem extendForm_single (f : (ι →₀ H) →ₗ[H] H) (i : ι) (c : B) :
    extendForm ψ f (Finsupp.single i c) = c * ψ (f (Finsupp.single i 1)) :=
  Finsupp.linearCombination_single _ _ _

theorem extendForm_push (f : (ι →₀ H) →ₗ[H] H) (z : ι →₀ H) :
    extendForm ψ f (push ψ z) = ψ (f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i c =>
    rw [push_single, extendForm_single, ← Finsupp.smul_single_one i c, map_smul, smul_eq_mul,
      map_mul]

/-- A chain is the combination of the basis with its coefficients. -/
theorem eq_sum_push_single (z : ι →₀ B) :
    z = z.sum fun i c => c • push ψ (Finsupp.single i 1) := by
  simp [push_single]

end ChangeScalars

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A) {n : ℕ}
  (x : Fin n → A.zeroCycles)

/-- A pair `(z, v)` with `z` of degree one and `d z = ∑ vᵢ · dxᵢ`. -/
def IsPair (z : G.LinearModule) (v : Fin n → A.zeroHomology) : Prop :=
  z ∈ G.linearPiece 1 ∧ G.linearD z = ∑ i, v i • G.linearPart (x i).1

/-- Linear data that make the classes of the pairs free once `g` is inverted and split the linear
complex above degree one. -/
structure SplitPairs (g : A.zeroHomology) where
  /-- The number of basic pairs. -/
  rank : ℕ
  /-- The chains of the basic pairs. -/
  ω : Fin rank → G.LinearModule
  /-- Their covectors. -/
  u : Fin rank → Fin n → A.zeroHomology
  isPair : ∀ j, IsPair G x (ω j) (u j)
  /-- The chain part of a lift of a chain of degree zero. -/
  liftChain : G.LinearModule →ₗ[A.zeroHomology] G.LinearModule
  /-- The covector part of that lift. -/
  liftCovector : Fin n → G.LinearModule →ₗ[A.zeroHomology] A.zeroHomology
  liftChain_mem : ∀ w, liftChain w ∈ G.linearPiece 1
  linearD_lift : ∀ w ∈ G.linearPiece 0,
    G.linearD (liftChain w) - ∑ i, liftCovector i w • G.linearPart (x i).1 = w
  /-- The coordinates of a pair, on chains. -/
  coord : Fin rank → G.LinearModule →ₗ[A.zeroHomology] A.zeroHomology
  /-- The coordinates of a pair, on covectors. -/
  coordCovector : Fin rank → Fin n → A.zeroHomology
  coord_basic : ∀ j l, coord l (ω j) + ∑ i, u j i * coordCovector l i = if j = l then g else 0
  coord_boundary : ∀ η ∈ G.linearPiece 2, ∀ l, coord l (G.linearD η) = 0
  exists_eq : ∀ z v, IsPair G x z v → ∃ η ∈ G.linearPiece 2,
    g • z = ∑ l, (coord l z + ∑ i, v i * coordCovector l i) • ω l + G.linearD η ∧
      ∀ i, g * v i = ∑ l, (coord l z + ∑ i', v i' * coordCovector l i') * u l i
  /-- Contractions of the boundaries in positive degrees. -/
  contract : ℕ → G.LinearModule →ₗ[A.zeroHomology] G.LinearModule
  contract_mem : ∀ d, ∀ w, contract d w ∈ G.linearPiece (d + 1)
  linearD_contract : ∀ d, 1 ≤ d → ∀ z ∈ G.linearPiece (d + 1),
    G.linearD (contract d (G.linearD z)) = G.linearD z
  exact : ∀ d, 2 ≤ d → ∀ z ∈ G.linearPiece d, G.linearD z = 0 →
    ∃ η ∈ G.linearPiece (d + 1), z = G.linearD η

namespace SplitPairs

variable {G x} [Algebra ℚ k] {g : A.zeroHomology} (P : SplitPairs G x g) {B : Type u} [CommRing B]
  (ψ : A.zeroHomology →+* B)

/-- Over another algebra in which `g` is a unit the basic pairs span all pairs modulo
boundaries. -/
theorem exists_span (hg : IsUnit (ψ g)) (z : G.Index →₀ B)
    (hz : ∀ i, G.degree i ≠ 1 → z i = 0) (v : Fin n → B)
    (hzv : extendMap ψ G.linearD z = ∑ i, v i • push ψ (G.linearPart (x i).1)) :
    ∃ (c : Fin P.rank → B) (η : G.Index →₀ B), (∀ i, G.degree i ≠ 2 → η i = 0) ∧
      z = ∑ j, c j • push ψ (P.ω j) + extendMap ψ G.linearD η ∧
        ∀ i, v i = ∑ j, c j * ψ (P.u j i) := by
  classical
  let σ := fun w : G.LinearModule => P.liftChain w
  let τ := fun w : G.LinearModule => fun i => P.liftCovector i w
  -- the projection of the basis onto the pairs
  have hgen : ∀ i : G.Index, G.degree i = 1 →
      IsPair G x (Finsupp.single i 1 - σ (G.linearD (Finsupp.single i 1)))
        (fun l => - τ (G.linearD (Finsupp.single i 1)) l) := fun i hi => by
    have hm : Finsupp.single i (1 : A.zeroHomology) ∈ G.linearPiece 1 :=
      (G.mem_linearPiece).2 fun j hj => Finsupp.single_eq_of_ne fun e => hj (e ▸ hi)
    refine ⟨sub_mem hm (P.liftChain_mem _), ?_⟩
    have h := P.linearD_lift _ (G.linearD_mem_linearPiece hm)
    rw [sub_eq_iff_eq_add] at h
    simp only [map_sub, σ, τ, neg_smul, Finset.sum_neg_distrib]
    rw [h]
    abel
  have hcov : ∀ l : Fin n, G.linearPart (x l).1 ∈ G.linearPiece 0 := fun l =>
    (G.mem_linearPiece).2 fun j hj =>
      G.linearPart_apply_eq_zero (x l).2.1 (by exact_mod_cast hj)
  have hvec : ∀ l : Fin n, IsPair G x (σ (G.linearPart (x l).1))
      (fun i => (Pi.single l 1 : Fin n → A.zeroHomology) i + τ (G.linearPart (x l).1) i) :=
    fun l => by
      refine ⟨P.liftChain_mem _, ?_⟩
      have h := P.linearD_lift _ (hcov l)
      rw [sub_eq_iff_eq_add] at h
      simp only [σ, τ, add_smul, Finset.sum_add_distrib, h]
      simp [Pi.single_apply]
  -- the coordinates of a pushed pair
  have key : ∀ w r, IsPair G x w r → ∃ (c : Fin P.rank → B) (η : G.Index →₀ B),
      (∀ i, G.degree i ≠ 2 → η i = 0) ∧
        push ψ w = ∑ j, c j • push ψ (P.ω j) + extendMap ψ G.linearD η ∧
          ∀ i, ψ (r i) = ∑ j, c j * ψ (P.u j i) := fun w r hwr => by
    obtain ⟨η, hη, h₁, h₂⟩ := P.exists_eq w r hwr
    obtain ⟨e, he⟩ := hg
    refine ⟨fun j => ↑e⁻¹ * ψ (P.coord j w + ∑ i, r i * P.coordCovector j i),
      (↑e⁻¹ : B) • push ψ η, fun i hi => ?_, ?_, fun i => ?_⟩
    · simp [push_apply, (G.mem_linearPiece).1 hη i hi]
    · have h := congrArg (fun q => (↑e⁻¹ : B) • push ψ q) h₁
      simp only [map_smulₛₗ, map_add, map_sum, ← he, smul_smul, Units.inv_mul, one_smul,
        smul_add, Finset.smul_sum] at h
      rw [h, map_smul, extendMap_push]
      simp
    · have h := congrArg (fun q => (↑e⁻¹ : B) * ψ q) (h₂ i)
      simp only [map_mul, ← he, ← mul_assoc, Units.inv_mul, one_mul, map_sum, Finset.mul_sum] at h
      exact h.trans (Finset.sum_congr rfl fun j _ => by simp)
  let S : Set ((G.Index →₀ B) × (Fin n → B)) := {q | ∃ (c : Fin P.rank → B) (η : G.Index →₀ B),
    (∀ i, G.degree i ≠ 2 → η i = 0) ∧
      q.1 = ∑ j, c j • push ψ (P.ω j) + extendMap ψ G.linearD η ∧
        ∀ i, q.2 i = ∑ j, c j * ψ (P.u j i)}
  let W : Submodule B ((G.Index →₀ B) × (Fin n → B)) :=
    { carrier := S
      add_mem' := by
        rintro a b ⟨c, η, h₁, h₂, h₃⟩ ⟨c', η', h₁', h₂', h₃'⟩
        refine ⟨c + c', η + η', fun i hi => by simp [h₁ i hi, h₁' i hi], ?_, fun i => ?_⟩
        · rw [Prod.fst_add, h₂, h₂', map_add]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        · rw [Prod.snd_add, Pi.add_apply, h₃, h₃']
          simp [add_mul, Finset.sum_add_distrib]
      zero_mem' := ⟨0, 0, fun _ _ => rfl, by simp, fun _ => by simp⟩
      smul_mem' := by
        rintro a b ⟨c, η, h₁, h₂, h₃⟩
        refine ⟨a • c, a • η, fun i hi => by simp [h₁ i hi], ?_, fun i => ?_⟩
        · rw [Prod.smul_fst, h₂, map_smul, smul_add, Finset.smul_sum]
          simp [smul_smul]
        · rw [Prod.smul_snd, Pi.smul_apply, h₃, smul_eq_mul, Finset.mul_sum]
          simp [mul_assoc] }
  -- the pair is a combination of pushed pairs
  let L : G.Index → (G.Index →₀ B) × (Fin n → B) := fun i =>
    (push ψ (Finsupp.single i 1 - σ (G.linearD (Finsupp.single i 1))),
      fun l => ψ (- τ (G.linearD (Finsupp.single i 1)) l))
  let V : Fin n → (G.Index →₀ B) × (Fin n → B) := fun l =>
    (push ψ (σ (G.linearPart (x l).1)),
      fun i => ψ ((Pi.single l 1 : Fin n → A.zeroHomology) i + τ (G.linearPart (x l).1) i))
  have hmem : (z.sum fun i c => c • L i) + ∑ l, v l • V l ∈ W := by
    refine add_mem (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (key _ _ (hvec l)))
    exact key _ _ (hgen i (by_contra fun h => Finsupp.mem_support_iff.1 hi (hz i h)))
  have hτ : ∀ (q : G.Index →₀ B) (l : Fin n),
      extendForm ψ (P.liftCovector l) q = q.sum fun i c => c * ψ (τ (Finsupp.single i 1) l) :=
    fun q l => Finsupp.linearCombination_apply _ _
  suffices h : (z.sum fun i c => c • L i) + ∑ l, v l • V l = (z, v) by
    rw [h] at hmem
    exact hmem
  refine Prod.ext ?_ (funext fun m => ?_)
  · have h0 := congrArg (extendMap ψ P.liftChain) hzv
    simp only [map_sum, map_smul, extendMap_push] at h0
    rw [Prod.fst_add, Finsupp.sum, Prod.fst_sum, Prod.fst_sum]
    simp only [L, V, σ, Prod.smul_fst, map_sub, smul_sub, Finset.sum_sub_distrib, ← h0]
    conv_lhs =>
      enter [2]
      rw [eq_sum_push_single ψ z, Finsupp.sum, map_sum, map_sum]
    simp only [map_smul, extendMap_push, sub_add_cancel]
    exact (eq_sum_push_single ψ z).symm
  · have h0 := congrArg (extendForm ψ (P.liftCovector m)) hzv
    simp only [map_sum, map_smul, extendForm_push, smul_eq_mul] at h0
    have hzero : extendForm ψ (P.liftCovector m) (extendMap ψ G.linearD z) =
        ∑ i ∈ z.support, z i * ψ (τ (G.linearD (Finsupp.single i 1)) m) := by
      conv_lhs => rw [eq_sum_push_single ψ z, Finsupp.sum, map_sum, map_sum]
      simp [map_smul, extendMap_push, extendForm_push, τ]
    rw [Prod.snd_add, Finsupp.sum, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      Finset.sum_apply]
    simp only [L, V, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_neg, mul_neg,
      Finset.sum_neg_distrib, ← hzero, h0, τ, map_add, mul_add, Finset.sum_add_distrib]
    simp [Pi.single_apply, apply_ite ψ]

omit [Algebra ℚ k] in
/-- Over another algebra in which `g` is a unit the basic pairs are independent modulo
boundaries. -/
theorem eq_zero_of_relation (hg : IsUnit (ψ g)) (c : Fin P.rank → B) (η : G.Index →₀ B)
    (hη : ∀ i, G.degree i ≠ 2 → η i = 0)
    (h₁ : ∑ j, c j • push ψ (P.ω j) = extendMap ψ G.linearD η)
    (h₂ : ∀ i, ∑ j, c j * ψ (P.u j i) = 0) : c = 0 := by
  classical
  funext l
  have hbd : extendForm ψ (P.coord l) (extendMap ψ G.linearD η) = 0 := by
    rw [eq_sum_push_single ψ η, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, map_smul, extendMap_push, extendForm_push, P.coord_boundary _ ?_ l, map_zero,
      smul_zero]
    exact (G.mem_linearPiece).2 fun j hj => Finsupp.single_eq_of_ne fun e =>
      Finsupp.mem_support_iff.1 hi (hη i (e ▸ hj))
  have h0 : ∀ i, (∑ j, c j * ψ (P.u j i)) * ψ (P.coordCovector l i) = 0 := fun i => by
    rw [h₂, zero_mul]
  have hsum : ∑ j, c j * ψ (P.coord l (P.ω j) + ∑ i, P.u j i * P.coordCovector l i) = 0 := by
    simp only [map_add, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => c j * (ψ (P.u j i) * ψ (P.coordCovector l i)))]
    have h1 : ∑ j, c j * ψ (P.coord l (P.ω j)) = 0 := by
      rw [← hbd, ← h₁]
      simp [extendForm_push]
    rw [h1, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [← h0 i, Finset.sum_mul]; simp [mul_assoc]
  simp only [P.coord_basic, apply_ite ψ, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hsum
  exact (hg.mul_left_eq_zero).1 hsum

include P in
omit [Algebra ℚ k] in
/-- Over every other algebra the linear complex is exact above degree one. -/
theorem exists_linear_primitive {d : ℕ} (hd : 2 ≤ d) (z : G.Index →₀ B)
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (hdz : extendMap ψ G.linearD z = 0) :
    ∃ η : G.Index →₀ B, (∀ i, G.degree i ≠ d + 1 → η i = 0) ∧ z = extendMap ψ G.linearD η := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hm : ∀ i ∈ z.support, Finsupp.single i (1 : A.zeroHomology) ∈ G.linearPiece (d + 1) :=
    fun i hi => (G.mem_linearPiece).2 fun j hj => Finsupp.single_eq_of_ne fun e =>
      Finsupp.mem_support_iff.1 hi (hz i (e ▸ hj))
  have hcyc : ∀ i ∈ z.support, ∃ η ∈ G.linearPiece (d + 2),
      Finsupp.single i 1 - P.contract d (G.linearD (Finsupp.single i 1)) = G.linearD η :=
    fun i hi => P.exact (d + 1) hd _ (sub_mem (hm i hi) (P.contract_mem d _)) (by
      rw [map_sub, P.linearD_contract d (by omega) _ (hm i hi), sub_self])
  choose η hη hηd using hcyc
  refine ⟨∑ i ∈ z.support.attach, z i.1 • push ψ (η i.1 i.2), fun j hj => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, push_apply, (G.mem_linearPiece).1 (hη i.1 i.2) j hj, map_zero,
      smul_zero]
  · have h0 := congrArg (extendMap ψ (P.contract d)) hdz
    rw [map_zero] at h0
    conv_lhs at h0 => rw [eq_sum_push_single ψ z, Finsupp.sum, map_sum, map_sum]
    simp only [map_smul, extendMap_push] at h0
    rw [map_sum]
    simp only [map_smul, extendMap_push, ← hηd, map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_attach _ fun i => z i • push ψ (Finsupp.single i 1),
      Finset.sum_attach _ fun i => z i • push ψ (P.contract d (G.linearD (Finsupp.single i 1))),
      h0, sub_zero]
    exact eq_sum_push_single ψ z

end SplitPairs

end DerivedGeometry.Amplitude
