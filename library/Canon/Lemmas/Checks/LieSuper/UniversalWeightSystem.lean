/-
The universal weight system of a metrized Lie superalgebra by the action of the symmetric group.
-/
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.Soergel.Internal
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The universal weight system by the action of the symmetric group

On the tensor powers of a super vector space the symmetric group acts by permuting the factors,
where the exchange of two neighbours carries the sign `-1` if both are odd.  The universal weight
system of a metrized Lie superalgebra takes the product of the tensors of the chords, brings its
factors by this action into the order of the circle, and multiplies them in the universal
enveloping superalgebra.  This file proves that `LieSuper.universalWeightSystem`, which is defined
by a signed sum over the labellings of the chords, is this construction.

## Main results

* `Checks.LieSuper.existsUnique_exchangesFactors`: there is exactly one such action of the
  symmetric group on a tensor power of a super vector space.
* `Checks.LieSuper.exists_onCircles_mk_eq`: every chord diagram is given by numbering the ends of
  its chords.
* `Checks.LieSuper.coe_universalWeightSystem_eq_multiplyOut`: the universal weight system of a
  chord diagram by this action.
-/

open TensorProduct Equiv LieSuper
open Soergel.Internal (proj proj_of_mem proj_of_mem_ne)

noncomputable section

namespace Checks.LieSuper

section Inversions

variable {m : ℕ}

/-- The number, modulo two, of the pairs of odd places that a permutation brings out of order. -/
def oddInversions (σ : Perm (Fin m)) (d : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then d i * d j else 0

/-- The sum of a symmetric function over the pairs of places does not change when the places are
permuted. -/
theorem sum_lt_comp_perm {A : Type*} [AddCommMonoid A] (G : Fin m → Fin m → A)
    (hG : ∀ i j, G i j = G j i) (τ : Perm (Fin m)) :
    ∑ i, ∑ j, (if i < j then G (τ i) (τ j) else 0) = ∑ i, ∑ j, if i < j then G i j else 0 := by
  have h1 : ∑ i, ∑ j, (if τ.symm i < τ.symm j then G i j else 0) =
      ∑ i, ∑ j, if i < j then G (τ i) (τ j) else 0 := by
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp τ]
    simp
  have h2 : ∀ i j, (if τ.symm i < τ.symm j then G i j else 0) =
      (if i < j then (if τ.symm i < τ.symm j then G i j else 0) else 0) +
        if j < i then (if τ.symm i < τ.symm j then G i j else 0) else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  rw [← h1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then _ else _)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h h3 h4 h4
  · exact absurd h4 h3.not_gt
  · simp
  · simp [hG j i]
  · exact absurd (τ.symm.injective (le_antisymm (not_lt.1 h4) (not_lt.1 h3))) h.ne
  · simp

/-- The identity brings nothing out of order. -/
theorem oddInversions_one (d : Fin m → ZMod 2) : oddInversions 1 d = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun h => lt_asymm h.1 h.2

/-- The inversions of a product of permutations, modulo two. -/
theorem oddInversions_mul (σ τ : Perm (Fin m)) (d : Fin m → ZMod 2) :
    oddInversions (σ * τ) d = oddInversions τ d + oddInversions σ (d ∘ τ.symm) := by
  have h := sum_lt_comp_perm (fun i j => if (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j) then
    d (τ.symm i) * d (τ.symm j) else 0) (fun i j => by simp only [or_comm, mul_comm]) τ
  have h0 : oddInversions σ (d ∘ τ.symm) = ∑ i, ∑ j, if i < j then
      (if (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j) then
        d (τ.symm i) * d (τ.symm j) else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp [hij, hij.not_gt]
    · simp [hij]
  rw [h0, ← h]
  simp only [oddInversions, ← Finset.sum_add_distrib, symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have h2 : d i * d j + d i * d j = 0 := CharTwo.add_self_eq_zero _
    have hne : τ i ≠ τ j := fun e => hij.ne (τ.injective e)
    have hne' : σ (τ i) ≠ σ (τ j) := fun e => hne (σ.injective e)
    simp only [hij, true_and, if_true, Perm.mul_apply]
    rcases lt_or_gt_of_ne hne with h3 | h3 <;> rcases lt_or_gt_of_ne hne' with h4 | h4 <;>
      simp [h3, h3.not_gt, h4, h4.not_gt, h2]
  · simp [hij]

/-- The exchange of two neighbours brings only this pair out of order. -/
theorem oddInversions_swap {i j : Fin m} (hij : (j : ℕ) = i + 1) (d : Fin m → ZMod 2) :
    oddInversions (swap i j) d = d i * d j := by
  have h : ∀ k l : Fin m, (k < l ∧ swap i j l < swap i j k) ↔ k = i ∧ l = j := by
    intro k l
    simp only [swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  simp only [oddInversions, h]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

end Inversions

section Representation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (𝒜 : ZMod 2 → Submodule R M)
  {m : ℕ}

/-- An action of the symmetric group on a tensor power of a super vector space, with the even part
`𝒜 0` and the odd part `𝒜 1`, in which the transposition of two neighbouring places exchanges the
two factors there, with the sign `-1` if both are odd. -/
def ExchangesFactors (ρ : Perm (Fin m) →* Module.End R (⨂[R] _ : Fin m, M)) : Prop :=
  ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ (d : Fin m → ZMod 2) (x : Fin m → M),
    (∀ k, x k ∈ 𝒜 (d k)) → ρ (swap i j) (PiTensorProduct.tprod R x) =
      (-1 : R) ^ ((d i).val * (d j).val) • PiTensorProduct.tprod R fun k => x (swap i j k)

variable [DirectSum.Decomposition 𝒜]

variable {𝒜}

/-- An element is the sum of its even and its odd component. -/
theorem sum_decompose (x : M) : ∑ i, (DirectSum.decompose 𝒜 x i : M) = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simpa using hi

/-- A linear map on a tensor power of a super vector space is determined by its values at the
products of homogeneous elements. -/
theorem tensorPower_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (⨂[R] _ : Fin m, M) →ₗ[R] N}
    (h : ∀ (d : Fin m → ZMod 2) (x : Fin m → M), (∀ i, x i ∈ 𝒜 (d i)) →
      f (PiTensorProduct.tprod R x) = g (PiTensorProduct.tprod R x)) : f = g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  have hx : x = fun i => ∑ k, (DirectSum.decompose 𝒜 (x i) k : M) :=
    funext fun i => (sum_decompose (x i)).symm
  simp only [LinearMap.compMultilinearMap_apply]
  rw [hx, MultilinearMap.map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => h d _ fun i => SetLike.coe_mem _

variable (𝒜) in
/-- A permutation of the factors of a tensor power of a super vector space, with the sign of its
inversions of odd factors. -/
def superPerm (σ : Perm (Fin m)) : (⨂[R] _ : Fin m, M) →ₗ[R] ⨂[R] _ : Fin m, M :=
  ∑ d : Fin m → ZMod 2, sign R (oddInversions σ d) •
    ((PiTensorProduct.reindex R (fun _ => M) σ).toLinearMap ∘ₗ
      PiTensorProduct.map fun i => proj 𝒜 (DirectSum.Decomposition.isInternal 𝒜) (d i))

/-- The permuted factors of a product of homogeneous elements. -/
theorem superPerm_tprod (σ : Perm (Fin m)) {d : Fin m → ZMod 2} {x : Fin m → M}
    (hx : ∀ i, x i ∈ 𝒜 (d i)) : superPerm 𝒜 σ (PiTensorProduct.tprod R x) =
      sign R (oddInversions σ d) • PiTensorProduct.tprod R fun i => x (σ.symm i) := by
  rw [superPerm, LinearMap.sum_apply, Finset.sum_eq_single d]
  · simp [proj_of_mem _ _ (hx _)]
  · intro e _ he
    obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have h0 : PiTensorProduct.tprod R
        (fun i => proj 𝒜 (DirectSum.Decomposition.isInternal 𝒜) (e i) (x i)) = 0 :=
      MultilinearMap.map_coord_zero _ i (proj_of_mem_ne _ _ hi (hx i))
    simp [h0]
  · simp

variable (𝒜 m) in
/-- The action of the symmetric group on a tensor power of a super vector space. -/
def superPermHom : Perm (Fin m) →* Module.End R (⨂[R] _ : Fin m, M) where
  toFun := superPerm 𝒜
  map_one' := tensorPower_ext (𝒜 := 𝒜) fun d x hx => by
    rw [superPerm_tprod 1 hx, oddInversions_one, sign_zero, one_smul]
    rfl
  map_mul' σ τ := tensorPower_ext (𝒜 := 𝒜) fun d x hx => by
    rw [superPerm_tprod _ hx, oddInversions_mul, sign_add, Module.End.mul_apply,
      superPerm_tprod τ hx, map_smul, superPerm_tprod σ (d := d ∘ τ.symm) fun i => hx _, smul_smul]
    rfl

/-- This action exchanges neighbouring factors with the sign of the exchange. -/
theorem exchangesFactors_superPermHom : ExchangesFactors 𝒜 (superPermHom 𝒜 m) := by
  intro i j hij d x hx
  refine (superPerm_tprod (swap i j) hx).trans ?_
  rw [oddInversions_swap hij, sign_mul, symm_swap]

/-- An action is determined by the exchanges of neighbouring factors. -/
theorem ExchangesFactors.eq_superPermHom {ρ : Perm (Fin m) →* Module.End R (⨂[R] _ : Fin m, M)}
    (h : ExchangesFactors 𝒜 ρ) : ρ = superPermHom 𝒜 m := by
  rcases m with _ | m
  · ext1 σ
    rw [Subsingleton.elim σ 1, map_one, map_one]
  · refine MonoidHom.eq_of_eqOn_denseM (Perm.mclosure_swap_castSucc_succ m) ?_
    rintro _ ⟨i, rfl⟩
    exact tensorPower_ext (𝒜 := 𝒜) fun d x hx => (h _ _ (by simp) d x hx).trans
      (exchangesFactors_superPermHom _ _ (by simp) d x hx).symm

variable (𝒜 m) in
/-- **The symmetric group acts on the tensor powers of a super vector space.**  There is exactly
one action in which the transposition of two neighbouring places exchanges the two factors there,
with the sign `-1` if both are odd. -/
theorem existsUnique_exchangesFactors :
    ∃! ρ : Perm (Fin m) →* Module.End R (⨂[R] _ : Fin m, M), ExchangesFactors 𝒜 ρ :=
  ⟨superPermHom 𝒜 m, exchangesFactors_superPermHom, fun _ h => h.eq_superPermHom⟩

end Representation

section WeightSystem

open UniversalEnveloping universalWeightSystem ChordDiagram Jacobi LieSuperalgebraB

/-- **Every chord diagram comes from numbering the ends of its chords**: with `n` chords, the ends
of the chord `a` are the numbers `2 a` and `2 a + 1`, and they stand at the places `σ (2 a)` and
`σ (2 a + 1)` of the circle, in this order. -/
theorem exists_onCircles_mk_eq (D : OnCircles 1) :
    ∃ (n : ℕ) (σ : Perm (Fin (n * 2))) (f : Fin n → ℕ)
      (hc : IsCode fun _ : Fin 1 => List.ofFn fun i => f (finProdFinEquiv.symm (σ.symm i)).1),
      (∀ a, σ (finProdFinEquiv (a, 0)) < σ (finProdFinEquiv (a, 1))) ∧ Function.Injective f ∧
        OnCircles.mk _ hc = D := by
  obtain ⟨w, hw, rfl⟩ : ∃ (w : Fin 1 → List ℕ) (hw : IsCode w), OnCircles.mk w hw = D :=
    ⟨_, (Classical.choose_spec D.2).1, Subtype.ext (Classical.choose_spec D.2).2⟩
  obtain ⟨l, rfl⟩ : ∃ l, w = fun _ => l := ⟨w 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  have h2 : ∀ a ∈ l, l.count a = 2 := count_eq_two_of_isCode hw
  let P : ℕ → Finset (Fin l.length) := fun a => {i | l.get i = a}
  have hP : ∀ a ∈ l, (P a).card = 2 := fun a ha =>
    (Fin.card_filter_univ_eq_vector_get_eq_count a ⟨l, rfl⟩).trans (h2 a ha)
  let e := l.toFinset.equivFin.symm
  have he : ∀ a, (e a : ℕ) ∈ l := fun a => List.mem_toFinset.1 (e a).2
  let F : Fin l.toFinset.card × Fin 2 → Fin l.length := fun x =>
    (P (e x.1)).orderEmbOfFin (hP _ (he x.1)) x.2
  have hF : ∀ x, l.get (F x) = e x.1 := fun x =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (P (e x.1)) (hP _ (he x.1)) x.2)).2
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨a, t⟩ ⟨a', t'⟩ h
      have h3 : a = a' := e.injective (Subtype.ext
        (((hF _).symm.trans (congrArg l.get h)).trans (hF _)))
      subst h3
      exact Prod.ext rfl (((P (e a)).orderEmbOfFin (hP _ (he a))).injective h)
    · intro i
      obtain ⟨a, ha⟩ := e.surjective ⟨l.get i, List.mem_toFinset.2 (l.get_mem i)⟩
      have h3 : i ∈ (P (e a) : Set (Fin l.length)) := by simp [P, ha]
      rw [← Finset.range_orderEmbOfFin (P (e a)) (hP _ (he a))] at h3
      obtain ⟨t, ht⟩ := h3
      exact ⟨(a, t), ht⟩
  have hlen : l.length = l.toFinset.card * 2 := by
    simpa using (Fintype.card_congr (Equiv.ofBijective F hbij)).symm
  let σ : Perm (Fin (l.toFinset.card * 2)) :=
    finProdFinEquiv.symm.trans ((Equiv.ofBijective F hbij).trans (finCongr hlen))
  have hl : (List.ofFn fun i => (e (finProdFinEquiv.symm (σ.symm i)).1 : ℕ)) = l := by
    refine List.ext_get (by simp [hlen]) fun i h3 h4 => ?_
    have h5 := hF ((Equiv.ofBijective F hbij).symm ⟨i, h4⟩)
    rw [Equiv.ofBijective_apply_symm_apply F hbij] at h5
    rw [List.get_ofFn, h5]
    simp only [σ, symm_trans_apply, symm_symm, symm_apply_apply]
    rfl
  refine ⟨_, σ, fun a => e a, ?_, fun a => ?_, fun a a' h => e.injective (Subtype.ext h), ?_⟩
  · rwa [hl]
  · simp only [σ, trans_apply, symm_apply_apply]
    exact ((P (e a)).orderEmbOfFin (hP _ (he a))).strictMono (by decide : (0 : Fin 2) < 1)
  · congr
    exact funext fun _ => hl

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The multiplication in the universal enveloping superalgebra, as a linear map on a tensor power
of the Lie superalgebra. -/
def multiplyOut (g : LieSuperalgebraB K L) (m : ℕ) :
    (⨂[K] _ : Fin m, L) →ₗ[K] UniversalEnveloping g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin K m (UniversalEnveloping g)).compLinearMap fun _ => ι g)

/-- The product of the factors, in their order. -/
theorem multiplyOut_tprod (g : LieSuperalgebraB K L) {m : ℕ} (x : Fin m → L) :
    multiplyOut g m (PiTensorProduct.tprod K x) = (List.ofFn fun i => ι g (x i)).prod := by
  simp [multiplyOut]

variable [FiniteDimensional K L] [CharZero K] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The universal weight system by the action of the symmetric group.**  Let `b` be a homogeneous
basis of a metrized Lie superalgebra and `b*` its dual basis.  For a diagram with `n` chords whose
ends, in the order chord by chord, stand at the places `σ 0, σ 1, …` of the circle, take the tensor
product of `n` copies of `∑ i, b i ⊗ b* i`, permute its factors by `σ`, with the signs of the
exchanges of odd factors, and multiply them in the universal enveloping superalgebra. -/
theorem coe_universalWeightSystem_eq_multiplyOut (h : g.IsMetrized B) (b : Module.Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) {n : ℕ}
    {ρ : Perm (Fin (n * 2)) →* Module.End K (⨂[K] _ : Fin (n * 2), L)}
    (hρ : ExchangesFactors g.part ρ) (σ : Perm (Fin (n * 2)))
    (hσ : ∀ a, σ (finProdFinEquiv (a, 0)) < σ (finProdFinEquiv (a, 1))) {f : Fin n → ℕ}
    (hf : Function.Injective f)
    (hc : IsCode fun _ : Fin 1 => List.ofFn fun i => f (finProdFinEquiv.symm (σ.symm i)).1) :
    (universalWeightSystem g B h (OnCircles.mk _ hc) : UniversalEnveloping g) =
      multiplyOut g (n * 2) (ρ σ (∑ l : Fin n → I, PiTensorProduct.tprod K fun k =>
        ![b (l (finProdFinEquiv.symm k).1),
          B.dualBasis h.nondegenerate b (l (finProdFinEquiv.symm k).1)]
          (finProdFinEquiv.symm k).2)) := by
  classical
  have hlt : ∀ x y : Fin n × Fin 2, finProdFinEquiv x < finProdFinEquiv y ↔
      x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
    intro x y
    rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    simp only [Fin.lt_def, Fin.ext_iff]
    omega
  set c : Fin (n * 2) → Fin n := fun i => (finProdFinEquiv.symm (σ.symm i)).1 with hcdef
  have hend : ∀ i, ∃ a t, i = σ (finProdFinEquiv (a, t)) := fun i =>
    ⟨_, _, by rw [Prod.mk.eta, apply_symm_apply, apply_symm_apply]⟩
  have hfirst : ∀ i, (∃ j, i < j ∧ c j = c i) ↔ (finProdFinEquiv.symm (σ.symm i)).2 = 0 := by
    intro i
    obtain ⟨a, t, rfl⟩ := hend i
    simp only [hcdef, symm_apply_apply]
    constructor
    · rintro ⟨j, hij, hj⟩
      obtain ⟨a', t', rfl⟩ := hend j
      simp only [symm_apply_apply] at hj
      subst hj
      fin_cases t <;> fin_cases t'
      · rfl
      · rfl
      · exact absurd hij (hσ a').not_gt
      · exact absurd hij (lt_irrefl _)
    · rintro rfl
      exact ⟨σ (finProdFinEquiv (a, 1)), hσ a, by simp⟩
  -- the value is the weight of the code
  have h1 : (universalWeightSystem g B h (OnCircles.mk _ hc) : UniversalEnveloping g) =
      codeWeight g B h.nondegenerate (List.ofFn fun i => f (c i)) := by
    have hw := Classical.choose_spec (OnCircles.mk _ hc).2
    have e2 := closedUniversalWeightSystem_ofChordDiagram_mk h hw.1
    rw [show OnCircles.mk _ hw.1 = OnCircles.mk _ hc from Subtype.ext hw.2] at e2
    exact e2.symm.trans (closedUniversalWeightSystem_ofChordDiagram_mk h hc)
  have hcount : ∀ a : Fin n, (List.ofFn c).count a = 2 := by
    intro a
    rw [← List.count_map_of_injective _ _ hf, List.map_ofFn]
    refine count_eq_two_of_isCode hc (f a) ?_
    rw [List.mem_ofFn]
    exact ⟨σ (finProdFinEquiv (a, 0)), by simp⟩
  -- the chords are named by `Fin n`, and the basis is `b`
  have h2 : codeWeight g B h.nondegenerate (List.ofFn fun i => f (c i)) =
      stateSum g b (B.dualBasis h.nondegenerate b) par (List.ofFn c) := by
    have hmap : (List.ofFn fun i => f (c i)) = (List.ofFn c).map f := by
      rw [List.map_ofFn]; rfl
    rw [hmap]
    have hmem : ∀ a : Fin n, f a ∈ (List.ofFn c).map f := fun a =>
      List.mem_map_of_mem (List.count_pos_iff.mp (by rw [hcount a]; norm_num))
    let e : Fin n ≃ {x // x ∈ (List.ofFn c).map f} :=
      Equiv.ofBijective (fun a => ⟨f a, hmem a⟩)
        ⟨fun a a' h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
          exact ⟨a, rfl⟩⟩
    have hatt : ((List.ofFn c).map f).attach = (List.ofFn c).map e := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      rw [List.attach_map_subtype_val, List.map_map]
      rfl
    unfold codeWeight
    rw [hatt]
    exact (wordSum_map_equiv g e (homogeneousBasis g)
      (B.dualBasis h.nondegenerate (homogeneousBasis g)) Sigma.fst _ fun a _ => hcount a).trans
      (wordSum_basis_indep g h b hb (homogeneousBasis g) (homogeneousBasis_mem_part g) _ hcount)
  have := g.isInternal_part.chooseDecomposition
  rw [h1, h2, stateSum_ofFn, hρ.eq_superPermHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : ∀ k, (![b (l (finProdFinEquiv.symm k).1),
      B.dualBasis h.nondegenerate b (l (finProdFinEquiv.symm k).1)] (finProdFinEquiv.symm k).2) ∈
        g.part (par (l (finProdFinEquiv.symm k).1)) := by
    intro k
    generalize finProdFinEquiv.symm k = x
    obtain ⟨a, t⟩ := x
    fin_cases t
    · exact hb _
    · exact dualBasis_mem_part h.nondegenerate b h.even hb _
  rw [show superPermHom g.part (n * 2) σ = superPerm g.part σ from rfl, superPerm_tprod σ hd,
    map_smul, multiplyOut_tprod]
  congr 1
  · have hinv : oddInversions σ (fun k => par (l (finProdFinEquiv.symm k).1)) =
        oddInversions σ⁻¹ fun i => par (l (c i)) := by
      have h3 := oddInversions_mul σ⁻¹ σ fun k => par (l (finProdFinEquiv.symm k).1)
      rw [inv_mul_cancel, oddInversions_one] at h3
      exact CharTwo.add_eq_zero.1 h3.symm
    rw [hinv, koszul_ofFn, oddInversions]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    refine and_congr_right fun hij => ?_
    obtain ⟨a, t, rfl⟩ := hend i
    obtain ⟨a', t', rfl⟩ := hend j
    simp only [hcdef, Perm.inv_def, symm_apply_apply, hlt]
    refine ⟨Or.inl, fun h3 => h3.resolve_right ?_⟩
    rintro ⟨rfl, h4⟩
    fin_cases t <;> fin_cases t'
    · exact absurd h4 (lt_irrefl _)
    · exact absurd h4 (by decide)
    · exact hij.not_gt (hσ a')
    · exact absurd h4 (lt_irrefl _)
  · congr 2
    funext i
    simp only [hfirst]
    obtain ⟨a, t, rfl⟩ := hend i
    simp only [hcdef, symm_apply_apply]
    fin_cases t <;> rfl

end WeightSystem

end Checks.LieSuper

end
