/-
The operators on Laurent polynomials as invertible elements satisfying the algebra relations.
-/
import Canon.Lemmas.DAHA.TypeA.DemazureLusztig
import Canon.DAHA.TypeA.Algebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Module

/-!
# The operators `T_i`, `X_1`, `π` satisfy the relations of the algebra

Multiplication by `X_1`, the shift and the Demazure–Lusztig operators are invertible, and as
invertible endomorphisms they satisfy `DAHA.TypeA.Words.Rels`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- Multiplication by a monomial, as an invertible endomorphism. -/
def monUnit (a : Exponent n) : (Module.End K (Laurent K n))ˣ where
  val := LinearMap.mulLeft K (mon a)
  inv := LinearMap.mulLeft K (mon (-a))
  val_inv := LinearMap.ext fun f => by
    simp [← mul_assoc, mon_mul, mon_zero]
  inv_val := LinearMap.ext fun f => by
    simp [← mul_assoc, mon_mul, mon_zero]

/-- Multiplication by a monomial on an element. -/
theorem monUnit_apply (a : Exponent n) (f : Laurent K n) :
    (monUnit (K := K) a).val f = mon a * f := rfl

/-- The shift as an invertible endomorphism. -/
def shiftUnit (q e : Kˣ) : (Module.End K (Laurent K n))ˣ where
  val := (scaledShift q e).toLinearMap
  inv := (scaledShift q e).symm.toLinearMap
  val_inv := LinearMap.ext fun f => (scaledShift q e).apply_symm_apply f
  inv_val := LinearMap.ext fun f => (scaledShift q e).symm_apply_apply f

/-- The shift on an element. -/
theorem shiftUnit_apply (q e : Kˣ) (f : Laurent K n) :
    (shiftUnit q e).val f = scaledShift q e f := rfl

/-- The quadratic relation of a Demazure–Lusztig operator as endomorphisms. -/
theorem demazureLusztig_end_quadratic (v : Kˣ) (i : Fin n) :
    ((demazureLusztig v i : Module.End K (Laurent K n)) - algebraMap K _ (v : K)) *
      (demazureLusztig v i + algebraMap K _ (↑v⁻¹ : K)) = 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_add, map_smul, LinearMap.zero_apply,
    demazureLusztig_quadratic]
  have h : (v : K) * (↑v⁻¹ : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [smul_sub, smul_smul, mul_comm, h]
  module

/-- The operator `T_(i+1)` as an invertible endomorphism, and `1` outside the range. -/
def heckeUnit (v : Kˣ) (i : ℕ) : (Module.End K (Laurent K n))ˣ :=
  if h : i < n then
    ⟨demazureLusztig v ⟨i, h⟩, _, (hecke_inv (demazureLusztig_end_quadratic v ⟨i, h⟩)).1,
      (hecke_inv (demazureLusztig_end_quadratic v ⟨i, h⟩)).2⟩
  else 1

/-- The operator `T_(i+1)` on an element. -/
theorem heckeUnit_apply (v : Kˣ) {i : ℕ} (h : i < n) (f : Laurent K n) :
    (heckeUnit (n := n) v i).val f = demazureLusztig v ⟨i, h⟩ f := by
  simp [heckeUnit, h]

/-- A scalar endomorphism on an element. -/
theorem scalar_apply (c : Kˣ) (f : Laurent K n) :
    (scalar (Module.End K (Laurent K n)) c).val f = (c : K) • f := rfl

/-- The exponent exchange on a unit vector. -/
theorem swapExponent_eps (i : Fin n) (j : Fin (n + 1)) :
    swapExponent i (eps j) = eps (Equiv.swap i.castSucc i.succ j) := by
  funext k
  by_cases h : k = Equiv.swap i.castSucc i.succ j
  · subst h; simp [swapExponent, eps]
  · have : Equiv.swap i.castSucc i.succ k ≠ j := fun h' => h (by simp [← h'])
    simp [swapExponent, eps, h, this]

/-- The exponent exchanges fix the unit vectors away from their pair. -/
theorem swapExponent_eps_of_ne (i : Fin n) {j : Fin (n + 1)} (h1 : j ≠ i.castSucc)
    (h2 : j ≠ i.succ) : swapExponent i (eps j) = eps j := by
  rw [swapExponent_eps, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The rotation on a unit vector. -/
theorem rotate_eps (j : Fin (n + 1)) : rotate n (eps j) = eps (finRotate (n + 1) j) := by
  funext k
  by_cases h : k = finRotate (n + 1) j
  · subst h; simp [rotate, eps]
  · have : (finRotate (n + 1)).symm k ≠ j := fun h' => h (by simp [← h'])
    show (Pi.single j 1 : Exponent n) ((finRotate (n + 1)).symm k) = _
    rw [eps, Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]

/-- The scalar of a unit vector under the shift. -/
theorem shiftScalar_eps (q e : Kˣ) (j : Fin (n + 1)) :
    shiftScalar q e (eps j) = if j = Fin.last n then e * q⁻¹ else e := by
  split_ifs with h
  · subst h; simp [shiftScalar, eps]
  · simp [shiftScalar, eps, Ne.symm h]

/-- The shift on a monomial. -/
theorem shift_mon (q e : Kˣ) (a : Exponent n) :
    scaledShift q e (mon a : Laurent K n) = (shiftScalar q e a : K) • mon (rotate n a) := by
  simp [scaledShift_single, shiftHom, mon, AddMonoidAlgebra.smul_single]

/-- The rotation carries the exchange at `i` to the exchange at `i + 1`. -/
theorem rotate_swap {i j : Fin n} (hij : (j : ℕ) = i + 1) (a : Exponent n) :
    rotate n (swapExponent i a) = swapExponent j (rotate n a) := by
  funext k
  show a (Equiv.swap i.castSucc i.succ ((finRotate (n + 1)).symm k)) =
    a ((finRotate (n + 1)).symm (Equiv.swap j.castSucc j.succ k))
  rw [← (finRotate (n + 1)).symm.injective.swap_apply]
  have e1 : finRotate (n + 1) i.castSucc = j.castSucc := by
    ext; rw [coe_finRotate]; simp [Fin.ext_iff, hij]; omega
  have e2 : finRotate (n + 1) i.succ = j.succ := by
    ext; rw [coe_finRotate]; simp [Fin.ext_iff, hij]; omega
  rw [← e1, ← e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The shift intertwines the operators at `i` and at `i + 1`. -/
theorem shift_demazureLusztig (q e v : Kˣ) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (f : Laurent K n) :
    scaledShift q e (demazureLusztig v i f) = demazureLusztig v j (scaledShift q e f) := by
  refine intertwine v (scaledShift q e).toAlgHom ?_ ?_ f
  · have h1 : finRotate (n + 1) i.castSucc = j.castSucc := by
      ext; rw [coe_finRotate]; simp [Fin.ext_iff, hij]; omega
    have h2 : finRotate (n + 1) i.succ = j.succ := by
      ext; rw [coe_finRotate]; simp [Fin.ext_iff, hij]; omega
    have hl : i.castSucc ≠ Fin.last n ∧ i.succ ≠ Fin.last n := by
      constructor <;> simp [Fin.ext_iff] <;> omega
    show scaledShift q e (mon (root i)) = mon (root j)
    rw [shift_mon, root, root, map_sub, rotate_eps, rotate_eps, h1, h2]
    have : shiftScalar q e (eps i.castSucc - eps i.succ) = 1 := by
      have h := shiftScalar_add q e (eps i.castSucc - eps i.succ) (eps i.succ)
      rw [sub_add_cancel, shiftScalar_eps, shiftScalar_eps, if_neg hl.1, if_neg hl.2] at h
      exact mul_eq_right.1 h.symm
    rw [this, Units.val_one, one_smul]
  · intro g
    have : (scaledShift q e).toAlgHom.comp (simpleSwap i).toAlgHom =
        ((simpleSwap j).toAlgHom.comp (scaledShift q e).toAlgHom : Laurent K n →ₐ[K] Laurent K n) := by
      refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
      show scaledShift q e (simpleSwap i (mon a)) = simpleSwap j (scaledShift q e (mon a))
      rw [simpleSwap_mon, shift_mon, shift_mon, map_smul, simpleSwap_mon, rotate_swap hij]
      congr 2
      have hne : Fin.last n ≠ i.castSucc ∧ Fin.last n ≠ i.succ := by
        constructor <;> simp [Fin.ext_iff] <;> omega
      simp only [shiftScalar]
      congr 2
      · exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) a
      · show -a (Equiv.swap i.castSucc i.succ (Fin.last n)) = _
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    exact AlgHom.congr_fun this g

/-- The square of the shift carries the last root to the first. -/
theorem shift_sq_demazureLusztig (q e v : Kˣ) {i j : Fin n} (hi : (i : ℕ) + 1 = n)
    (hj : (j : ℕ) = 0) (f : Laurent K n) :
    scaledShift q e (scaledShift q e (demazureLusztig v i f)) =
      demazureLusztig v j (scaledShift q e (scaledShift q e f)) := by
  have r1 : finRotate (n + 1) i.castSucc = Fin.last n := by
    ext; rw [coe_finRotate]; simp [Fin.ext_iff]; (try split_ifs); all_goals omega
  have r2 : finRotate (n + 1) i.succ = j.castSucc := by
    ext; rw [coe_finRotate]; simp [Fin.ext_iff]; (try split_ifs); all_goals omega
  have r3 : finRotate (n + 1) (Fin.last n) = j.castSucc := by
    ext; rw [coe_finRotate]; simp; omega
  have r4 : finRotate (n + 1) j.castSucc = j.succ := by
    ext; rw [coe_finRotate]; simp [Fin.ext_iff]; omega
  have hl : i.succ = Fin.last n := by ext; simp; omega
  refine intertwine v ((scaledShift q e).toAlgHom.comp (scaledShift q e).toAlgHom) ?_ ?_ f
  · show scaledShift q e (scaledShift q e (mon (root i))) = mon (root j)
    rw [shift_mon, map_smul, shift_mon, smul_smul, root, root, map_sub, map_sub, rotate_eps,
      rotate_eps, r1, r2, rotate_eps, rotate_eps, r3, r4, ← Units.val_mul]
    have h1 : i.castSucc ≠ Fin.last n := by simp [Fin.ext_iff]; omega
    have h2 : j.castSucc ≠ Fin.last n := by simp [Fin.ext_iff]; omega
    have a := shiftScalar_add q e (eps i.castSucc - eps i.succ) (eps i.succ)
    have b := shiftScalar_add q e (eps (Fin.last n) - eps j.castSucc) (eps j.castSucc)
    rw [sub_add_cancel, shiftScalar_eps, shiftScalar_eps, if_neg h1, if_pos hl] at a
    rw [sub_add_cancel, shiftScalar_eps, shiftScalar_eps, if_pos rfl, if_neg h2] at b
    rw [eq_mul_inv_of_mul_eq a.symm, eq_mul_inv_of_mul_eq b.symm]
    simp
  · intro g
    have : ((scaledShift q e).toAlgHom.comp (scaledShift q e).toAlgHom).comp (simpleSwap i).toAlgHom =
        ((simpleSwap j).toAlgHom.comp ((scaledShift q e).toAlgHom.comp (scaledShift q e).toAlgHom) :
          Laurent K n →ₐ[K] Laurent K n) := by
      refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
      show scaledShift q e (scaledShift q e (simpleSwap i (mon a))) =
        simpleSwap j (scaledShift q e (scaledShift q e (mon a)))
      rw [simpleSwap_mon, shift_mon, map_smul, shift_mon, smul_smul, shift_mon, map_smul,
        shift_mon, smul_smul, map_smul, simpleSwap_mon]
      have hr : rotate n (rotate n (swapExponent i a)) =
          swapExponent j (rotate n (rotate n a)) := by
        funext k
        show a (Equiv.swap i.castSucc i.succ
            ((finRotate (n + 1)).symm ((finRotate (n + 1)).symm k))) =
          a ((finRotate (n + 1)).symm ((finRotate (n + 1)).symm
            (Equiv.swap j.castSucc j.succ k)))
        have e1 : (finRotate (n + 1)).symm ((finRotate (n + 1)).symm j.castSucc) = i.castSucc := by
          rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, r1, r3]
        have e2 : (finRotate (n + 1)).symm ((finRotate (n + 1)).symm j.succ) = i.succ := by
          rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, r2, r4]
        rw [← (finRotate (n + 1)).symm.injective.swap_apply,
          ← (finRotate (n + 1)).symm.injective.swap_apply, e1, e2]
      have hs : ∀ b : Exponent n, shiftScalar q e b * shiftScalar q e (rotate n b) =
          e ^ (2 * ∑ k, b k) * q ^ (-(b i.succ) + -(b i.castSucc)) := fun b => by
        simp only [shiftScalar]
        have hsum : ∑ k, rotate n b k = ∑ k, b k :=
          Equiv.sum_comp (finRotate (n + 1)).symm b
        have hlast : rotate n b (Fin.last n) = b i.castSucc := by
          show b ((finRotate (n + 1)).symm (Fin.last n)) = _
          rw [show (finRotate (n + 1)).symm (Fin.last n) = i.castSucc from
            Equiv.symm_apply_eq _ |>.2 r1.symm]
        rw [hsum, hlast, ← hl, two_mul, zpow_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _
      rw [← Units.val_mul, ← Units.val_mul, hs, hs, hr]
      congr 3
      · simp only [two_mul]
        exact congrArg (e ^ ·) (congrArg₂ (· + ·) (Equiv.sum_comp _ a) (Equiv.sum_comp _ a))
      · simp [swapExponent, add_comm]
    exact AlgHom.congr_fun this g

/-- Two exchanges far apart. -/
theorem swapExponent_comm {i j : Fin n} (h : (i : ℕ) + 1 < j) (a : Exponent n) :
    swapExponent i (swapExponent j a) = swapExponent j (swapExponent i a) := by
  have ne : i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧
      i.succ ≠ j.succ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := ne
  funext k
  show a (Equiv.swap j.castSucc j.succ (Equiv.swap i.castSucc i.succ k)) =
    a (Equiv.swap i.castSucc i.succ (Equiv.swap j.castSucc j.succ k))
  rw [← (Equiv.swap j.castSucc j.succ).injective.swap_apply,
    Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- The braid relation of two adjacent transpositions. -/
theorem swap_braid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : α) :
    Equiv.swap a b (Equiv.swap b c (Equiv.swap a b k)) =
      Equiv.swap b c (Equiv.swap a b (Equiv.swap b c k)) := by
  rcases eq_or_ne k a with rfl | ha
  · simp [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  rcases eq_or_ne k b with rfl | hb
  · simp [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  rcases eq_or_ne k c with rfl | hc
  · simp [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]

/-- The unit of the lifted element is multiplication by `X_(k+1)`. -/
theorem lift_apply (v : Kˣ) (k : ℕ) (hk : k ≤ n) (f : Laurent K n) :
    (Words.lift (heckeUnit (n := n) v) (monUnit (eps 0)) k :
      (Module.End K (Laurent K n))ˣ).val f = mon (eps ⟨k, by omega⟩) * f := by
  induction k generalizing f with
  | zero => rw [Words.lift_zero]; exact monUnit_apply _ f
  | succ k ih =>
    have hk' : k < n := by omega
    rw [Words.lift_succ, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      ih (by omega), heckeUnit_apply v hk', heckeUnit_apply v hk']
    exact demazureLusztig_eps v ⟨k, hk'⟩ f

/-- The operators satisfy the relations. -/
theorem operator_rels (q e v : Kˣ) :
    Words.Rels n (heckeUnit (n := n) v) (monUnit (eps 0)) (shiftUnit q e)
      (scalar (Module.End K (Laurent K n)) e) (scalar _ (e * q⁻¹)) := by
  have hX : ∀ (k : ℕ) (hk : k ≤ n) (f : Laurent K n),
      (Words.lift (heckeUnit (n := n) v) (monUnit (eps 0)) k :
        (Module.End K (Laurent K n))ˣ).val f = mon (eps ⟨k, by omega⟩) * f := lift_apply v
  refine
    (Words.Rels.mk
     (e_central := scalar_central e)
     (z_central := scalar_central _)
     (braid := fun i h => Units.ext (LinearMap.ext fun f => ?_))
     (far := fun i j h hj => Units.ext (LinearMap.ext fun f => ?_))
     (x_far := fun j h hj => Units.ext (LinearMap.ext fun f => ?_))
     (x_braid := fun h => Units.ext (LinearMap.ext fun f => ?_))
     (p_shift := fun i h => Units.ext (LinearMap.ext fun f => ?_))
     (p_sq := fun m h => Units.ext (LinearMap.ext fun f => ?_))
     (p_x := fun h => Units.ext (LinearMap.ext fun f => ?_))
     (p_last := Units.ext (LinearMap.ext fun f => ?_))) <;>
    simp only [Units.val_mul, Module.End.mul_apply]
  · simp only [heckeUnit_apply v (show i < n by omega), heckeUnit_apply v h]
    refine demazureLusztig_braid v ?_ ?_ (fun a => funext fun k => congrArg a ?_) f
    · rw [root, root, map_sub, swapExponent_eps, swapExponent_eps]
      rw [show (⟨i + 1, h⟩ : Fin n).castSucc = (⟨i, by omega⟩ : Fin n).succ from rfl,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff])]
      abel
    · rw [root, root, map_sub, swapExponent_eps, swapExponent_eps]
      rw [show (⟨i + 1, h⟩ : Fin n).castSucc = (⟨i, by omega⟩ : Fin n).succ from rfl,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]; omega)]
      abel
    · show Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _ k)) =
        Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _ k))
      refine swap_braid ?_ ?_ ?_ k <;> simp [Fin.ext_iff] ; omega
  · simp only [heckeUnit_apply v (show i < n by omega), heckeUnit_apply v hj]
    refine demazureLusztig_far v ?_ ?_ (swapExponent_comm (by simpa using h)) f
    all_goals
      rw [root, map_sub]
      congr 1 <;> refine swapExponent_eps_of_ne _ ?_ ?_ <;> simp [Fin.ext_iff] <;> omega
  · simp only [heckeUnit_apply v hj, monUnit_apply]
    refine (demazureLusztig_mul v _ ?_ f).symm
    rw [simpleSwap_mon, swapExponent_eps_of_ne] <;> simp [Fin.ext_iff] ; omega
  · have := hX 1 h
    simp only [Words.lift_succ, Words.lift_zero, Units.val_mul, Module.End.mul_apply] at this
    simp only [monUnit_apply] at this ⊢
    rw [this, this]
    ring
  · simp only [heckeUnit_apply v (show i < n by omega), heckeUnit_apply v h, shiftUnit_apply]
    exact shift_demazureLusztig q e v rfl f
  · simp only [heckeUnit_apply v (show m < n by omega), heckeUnit_apply v (show 0 < n by omega),
      shiftUnit_apply]
    exact shift_sq_demazureLusztig q e v (h ▸ rfl) rfl f
  · have := hX 1 h (scaledShift q e f)
    simp only [Words.lift_succ, Words.lift_zero, Units.val_mul, Module.End.mul_apply] at this
    rw [shiftUnit_apply, shiftUnit_apply, this, monUnit_apply, scalar_apply, map_mul, shift_mon,
      shiftScalar_eps, rotate_eps, if_neg (by simp [Fin.ext_iff]; omega), smul_mul_assoc]
    congr 4
    ext; rw [coe_finRotate]; simp [Fin.ext_iff]; omega
  · rw [hX n le_rfl, shiftUnit_apply, shiftUnit_apply, monUnit_apply, scalar_apply, map_mul,
      shift_mon, shiftScalar_eps, rotate_eps, if_pos (show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl), smul_mul_assoc]
    congr 4
    exact finRotate_last

end DAHA.TypeA
