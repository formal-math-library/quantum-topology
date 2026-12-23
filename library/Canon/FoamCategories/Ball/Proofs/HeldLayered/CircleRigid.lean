/-
Maps between webs of circles in the lowest degree are told by one pigment.
-/
import Canon.Lemmas.FloerLinks.Sweep.ComponentMatrices
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion
import Mathlib.LinearAlgebra.Lagrange

/-!
# Maps in the lowest degree

A map of classes joins only colourings that give one pigment to each of `K` classes of segments of
the two webs.  Between a row and a column that vanish at no colouring, of such degrees that with
the map they add up to `2 K (1 - N)`, it and monomials in the dots of the classes, each exponent
less than `N`, give symmetric polynomials, which vanish but for the top monomial, where the value
is an integer.  Interpolation makes each entry a factor, not zero, times this integer, so the map
is zero where one entry at one pigment is.

## Main results

* `FloerLinks.LocalMaps.eq_zero_of_classes`: **a map in the lowest degree is zero where it is
  at one pigment.**
-/

noncomputable section

open GlFoam GlFoam.FoamBetween FoamCat MvPolynomial
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.Sweep

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : GlFoam.DrawnDiagram} {r : D.State} {r' : D'.State} {d : ℤ}

/-- A row of one degree is the vector of a class of that degree. -/
theorem exists_mem_part_of_rowPart
    {x : {γ // γ ∈ (D.resolution r).colourings N} → RatFunInt N}
    (hx : x ∈ rowPart N (D.resolution r) d) :
    ∃ v ∈ StateSpace.part N ℤ (D.resolution r) d,
      (fun γ : {γ // γ ∈ (D.resolution r).colourings N} => stateVector N D r v γ.1) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, hd, rfl⟩ := hx
    refine ⟨p • StateSpace.foamClass N ℤ F,
      Submodule.subset_span ⟨p, n, F, hp, hF, hd, rfl⟩, funext fun γ => ?_⟩
    rw [map_smul, stateVector_foamClass, Pi.smul_apply, Algebra.smul_def]
  | zero => exact ⟨0, zero_mem _, funext fun γ => by rw [map_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    exact ⟨v + w, add_mem hv hw, funext fun γ => by rw [map_add]; rfl⟩
  | smul z b _ hb =>
    obtain ⟨v, hv, rfl⟩ := hb
    exact ⟨z • v, Submodule.smul_mem _ z hv, funext fun γ => by rw [map_zsmul]; rfl⟩

/-- The vector of a class of one degree is a row of that degree. -/
theorem mem_rowPart_of_part {v : StateSpace N ℤ (D.resolution r)}
    (hv : v ∈ StateSpace.part N ℤ (D.resolution r) d) :
    (fun γ : {γ // γ ∈ (D.resolution r).colourings N} => stateVector N D r v γ.1) ∈
      rowPart N (D.resolution r) d := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p, n, F, hp, hF, hd, rfl⟩ := hv
    refine Submodule.subset_span ⟨p, n, F, hp, hF, hd, funext fun γ => ?_⟩
    rw [map_smul, stateVector_foamClass, Pi.smul_apply, Algebra.smul_def]
  | zero => convert zero_mem (rowPart N (D.resolution r) d) using 1; funext γ; simp
  | add a b _ _ ha hb => convert add_mem ha hb using 1; funext γ; simp
  | smul z b _ hb => convert Submodule.smul_mem _ z hb using 1; funext γ; simp

/-- A row times the entries of a map that moves degrees by `d`. -/
theorem vecMul_mapEntries_mem_rowPart
    (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r'))
    (hφ : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D'.resolution r') (j + d)) {e : ℤ}
    {x : {γ // γ ∈ (D.resolution r).colourings N} → RatFunInt N}
    (hx : x ∈ rowPart N (D.resolution r) e) :
    Matrix.vecMul x (mapEntries φ) ∈ rowPart N (D'.resolution r') (e + d) := by
  obtain ⟨v, hv, rfl⟩ := exists_mem_part_of_rowPart hx
  convert mem_rowPart_of_part (hφ e v hv) using 1
  funext γ'
  rw [stateVector_map]
  rfl

/-- A dot on a segment raises the degree of a row by two. -/
theorem mul_dot_mem_rowPart {Γ : PlaneWeb}
    {x : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ rowPart N Γ d)
    (i : Fin Γ.numEdges) :
    (fun γ => x γ * algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (∑ a ∈ γ.1 i, X a)) ∈
      rowPart N Γ (d + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    by_cases h : ∀ f, (F.decoration f).1 ≠ 0
    · obtain ⟨hhom, hdeg⟩ := F.withTopDot_degree (N := N) (e := i) (Γ.thickness_pos i).ne' hF h
      refine Submodule.subset_span ⟨p, n, F.withTopDot i, hp, hhom, by rw [hdeg]; ring,
        funext fun γ => ?_⟩
      rw [F.colourVector_withTopDot, mul_assoc]
    · convert zero_mem (rowPart N Γ _) using 1
      funext γ
      simp [colourVector_eq_zero_of_decoration F h]
  | zero => convert zero_mem (rowPart N Γ (d + 2)) using 1; funext γ; simp
  | add a b _ _ ha hb => convert add_mem ha hb using 1; funext γ; simp [add_mul]
  | smul z b _ hb =>
    convert Submodule.smul_mem _ z hb using 1
    funext γ
    simp [mul_assoc]

/-- A function of choices of pigments whose moments below the top one vanish is at each choice
the top moment times the top coefficients of the interpolation polynomials. -/
theorem eq_prod_coeff_basis_mul_of_moments {k : Type*} [Field k] {K : ℕ} (hN : 0 < N)
    {v : Fin N → k} (hv : Set.InjOn v (Finset.univ : Finset (Fin N))) {G : (Fin K → Fin N) → k}
    (h : ∀ e : Fin K → Fin N, e ≠ (fun _ => ⟨N - 1, by omega⟩) →
      ∑ c, G c * ∏ j, v (c j) ^ (e j : ℕ) = 0) (c₀ : Fin K → Fin N) :
    G c₀ = (∏ j, (Lagrange.basis Finset.univ v (c₀ j)).coeff (N - 1)) *
      ∑ c, G c * ∏ j, v (c j) ^ (N - 1) := by
  classical
  have hnat : ∀ b : Fin N, (Lagrange.basis Finset.univ v b).natDegree = N - 1 := fun b => by
    rw [Lagrange.natDegree_basis hv (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have hexp : ∀ c : Fin K → Fin N,
      (∏ j, (Lagrange.basis Finset.univ v (c₀ j)).eval (v (c j))) =
        if c = c₀ then 1 else 0 := fun c => by
    by_cases hc : c = c₀
    · subst hc
      rw [if_pos rfl]
      exact Finset.prod_eq_one fun j _ => Lagrange.eval_basis_self hv (Finset.mem_univ _)
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
      rw [if_neg hc]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Lagrange.eval_basis_of_ne (Ne.symm hj) (Finset.mem_univ _))
  have hsum : G c₀ = ∑ c, G c * ∏ j, (Lagrange.basis Finset.univ v (c₀ j)).eval (v (c j)) := by
    simp [hexp]
  have hev : ∀ (b : Fin N) (x : k), (Lagrange.basis Finset.univ v b).eval x =
      ∑ i : Fin N, (Lagrange.basis Finset.univ v b).coeff i * x ^ (i : ℕ) := fun b x => by
    rw [Polynomial.eval_eq_sum_range' (n := N) (by rw [hnat]; omega), Finset.sum_range]
  simp only [hev, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  rw [hsum, Finset.sum_eq_single fun _ => ⟨N - 1, by omega⟩, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  · intro e _ hne
    simp only [mul_left_comm (G _), ← Finset.mul_sum, h e hne, mul_zero]
  · simp

open Classical in
/-- **A map in the lowest degree is zero where it is at one pigment.**  The segments of the two
webs fall into `K` classes, all met, and colourings with an entry give each class one pigment. -/
theorem eq_zero_of_classes {K : ℕ} {cls : Fin (D.resolution r).numEdges → Fin K}
    {cls' : Fin (D'.resolution r').numEdges → Fin K}
    (hsurj : Function.Surjective (Sum.elim cls cls'))
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')}
    (hφ : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D'.resolution r') (j + d))
    {p q : ℤ} {ω : {γ // γ ∈ (D.resolution r).colourings N} → RatFunInt N}
    (hω : ω ∈ rowPart N (D.resolution r) p) (hω₀ : ∀ γ, ω γ ≠ 0)
    {ω' : {γ // γ ∈ (D'.resolution r').colourings N} → RatFunInt N}
    (hω' : ω' ∈ columnPart N (D'.resolution r') q) (hω'₀ : ∀ γ, ω' γ ≠ 0)
    (hd : p + d + q = 2 * (K : ℤ) * (1 - N))
    (hsupp : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → ∃ c : Fin K → Fin N,
      γ.1 = (fun i => {c (cls i)}) ∧ γ'.1 = fun i => {c (cls' i)})
    (a : Fin N)
    (hmono : ∀ γ γ', γ.1 = (fun _ => {a}) → γ'.1 = (fun _ => {a}) → mapEntries φ γ γ' = 0) :
    φ = 0 := by
  set M := mapEntries φ
  let v : Fin N → RatFunInt N := fun i => algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (X i)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin N)) := fun i _ j _ h =>
    X_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h)
  -- the value at a choice of pigments
  let G : (Fin K → Fin N) → RatFunInt N := fun c => ∑ γ, ∑ γ',
    if γ.1 = (fun i => {c (cls i)}) ∧ γ'.1 = (fun i => {c (cls' i)}) then
      ω γ * M γ γ' * ω' γ' else 0
  have hG : ∀ {γ γ'} {c : Fin K → Fin N}, γ.1 = (fun i => {c (cls i)}) →
      γ'.1 = (fun i => {c (cls' i)}) → G c = ω γ * M γ γ' * ω' γ' := fun {γ γ' c} h h' => by
    show (∑ δ, ∑ δ', _) = _
    rw [Finset.sum_eq_single γ, Finset.sum_eq_single γ', if_pos ⟨h, h'⟩]
    · exact fun δ _ hne => if_neg fun hδ => hne (Subtype.ext (hδ.2.trans h'.symm))
    · simp
    · exact fun δ _ hne => Finset.sum_eq_zero fun δ' _ =>
        if_neg fun hδ => hne (Subtype.ext (hδ.1.trans h.symm))
    · simp
  -- monomials in the dots
  let val : Fin (D.resolution r).numEdges ⊕ Fin (D'.resolution r').numEdges →
      {γ // γ ∈ (D.resolution r).colourings N} → {γ // γ ∈ (D'.resolution r').colourings N} →
        RatFunInt N := fun i γ γ' => algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
          (∑ b ∈ Sum.elim γ.1 γ'.1 i, X b)
  let Dotted : ({γ // γ ∈ (D.resolution r).colourings N} →
      {γ // γ ∈ (D'.resolution r').colourings N} → RatFunInt N) → ℤ → Prop := fun g n =>
    ∀ (s : ℤ), ∀ x ∈ rowPart N (D.resolution r) s,
      (fun γ' => ∑ γ, x γ * g γ γ' * M γ γ') ∈ rowPart N (D'.resolution r') (s + d + n)
  have h₁ : Dotted 1 0 := fun s x hx => by
    rw [add_zero]
    convert vecMul_mapEntries_mem_rowPart φ hφ hx using 1
    funext γ'
    simp [Matrix.vecMul, dotProduct, M]
  have hmul : ∀ i g n, Dotted g n → Dotted (g * val i) (n + 2) := by
    rintro (i | i) g n hg s x hx
    · rw [show s + d + (n + 2) = s + 2 + d + n by ring]
      convert hg _ _ (mul_dot_mem_rowPart hx i) using 1
      funext γ'
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Pi.mul_apply, val, Sum.elim_inl]
      ring
    · rw [← add_assoc]
      convert mul_dot_mem_rowPart (hg s x hx) i using 1
      funext γ'
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Pi.mul_apply, val, Sum.elim_inr]
      ring
  choose rep hrep using hsurj
  have hdots : ∀ (e : Fin K → ℕ) (J : Finset (Fin K)),
      Dotted (∏ j ∈ J, val (rep j) ^ e j) (2 * ∑ j ∈ J, (e j : ℤ)) := by
    intro e J
    induction J using Finset.induction_on with
    | empty => simpa using h₁
    | insert j J hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_comm]
      suffices h : ∀ n : ℕ, Dotted ((∏ i ∈ J, val (rep i) ^ e i) * val (rep j) ^ n)
          (2 * ((n : ℤ) + ∑ i ∈ J, (e i : ℤ))) from h (e j)
      intro n
      induction n with
      | zero => simpa using ih
      | succ n ihn =>
        rw [pow_succ, ← mul_assoc,
          show (2 : ℤ) * (((n + 1 : ℕ) : ℤ) + ∑ i ∈ J, (e i : ℤ)) =
            2 * ((n : ℤ) + ∑ i ∈ J, (e i : ℤ)) + 2 by push_cast; ring]
        exact hmul _ _ _ ihn
  -- the sums against them
  have hS : ∀ e : Fin K → ℕ, ∃ t : SymPoly N ℤ,
      IsSymDegree t (2 * (K : ℤ) * (1 - N) + 2 * ∑ j, (e j : ℤ)) ∧
        algebraMap (SymPoly N ℤ) (RatFunInt N) t = ∑ c, G c * ∏ j, v (c j) ^ e j := by
    intro e
    obtain ⟨t, ht, hte⟩ := exists_dotProduct_eq_isSymDegree (hdots e Finset.univ p ω hω) hω'
    refine ⟨t, by convert ht using 1; rw [← hd]; exact add_right_comm _ _ _, hte.trans ?_⟩
    simp only [dotProduct, Finset.sum_mul, G]
    rw [Finset.sum_comm (γ := Fin K → Fin N)]
    conv_rhs => enter [2, γ]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
    by_cases hM : M γ γ' = 0
    · simp [hM]
    obtain ⟨c, hc, hc'⟩ := hsupp γ γ' hM
    have hval : ∀ j, val (rep j) γ γ' = v (c j) := fun j => by
      have h := hrep j
      rcases hj : rep j with i | i <;> rw [hj] at h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        simp [val, v, hc, hc', h]
    rw [Finset.sum_eq_single c, if_pos ⟨hc, hc'⟩]
    · simp only [Finset.prod_apply, Pi.pow_apply, hval]
      ring
    · intro c' _ hne
      rw [if_neg, zero_mul]
      rintro ⟨h, h'⟩
      refine hne (funext fun j => ?_)
      have hj := hrep j
      rcases hi : rep j with i | i <;> rw [hi] at hj <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hj
      · have := congrFun (h.symm.trans hc) i
        rw [hj] at this
        exact Finset.singleton_injective this
      · have := congrFun (h'.symm.trans hc') i
        rw [hj] at this
        exact Finset.singleton_injective this
    · simp
  -- the moments
  have hNc : ((N - 1 : ℕ) : ℤ) = N - 1 := by have := a.pos; omega
  have hlow : ∀ e : Fin K → Fin N, e ≠ (fun _ => ⟨N - 1, by have := a.pos; omega⟩) →
      ∑ c, G c * ∏ j, v (c j) ^ (e j : ℕ) = 0 := fun e hne => by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
    have hlt : ∑ j, ((e j : ℕ) : ℤ) < ∑ _j : Fin K, ((N - 1 : ℕ) : ℤ) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
      · have := (e j).isLt
        omega
      · have := (e j₀).isLt
        have : (e j₀ : ℕ) ≠ N - 1 := fun h => hj₀ (Fin.ext h)
        omega
    obtain ⟨t, ht, hte⟩ := hS fun j => e j
    rw [← hte, ht.eq_zero_of_neg ?_, map_zero]
    simp [hNc] at hlt
    linarith
  have key := eq_prod_coeff_basis_mul_of_moments a.pos hv hlow
  set z := ∑ c, G c * ∏ j, v (c j) ^ (N - 1)
  have hlead : ∀ b, (Lagrange.basis Finset.univ v b).coeff (N - 1) ≠ 0 := fun b => by
    have hnat : (Lagrange.basis Finset.univ v b).natDegree = N - 1 := by
      rw [Lagrange.natDegree_basis hv (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    rw [← hnat]
    exact Polynomial.leadingCoeff_ne_zero.2 (Lagrange.basis_ne_zero hv (Finset.mem_univ b))
  have hz₀ : z = 0 := by
    have h0 : G (fun _ => a) = 0 := Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun γ' _ => by
      split_ifs with h
      · rw [show M γ γ' = 0 from hmono γ γ' h.1 h.2, mul_zero, zero_mul]
      · rfl
    clear_value G
    have h1 := (key fun _ => a).symm.trans h0
    exact (mul_eq_zero.1 h1).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => hlead _)
  refine LinearMap.ext fun x => stateVector_injective (funext fun γ' => ?_)
  rw [LinearMap.zero_apply, map_zero]
  by_cases hγ : γ' ∈ (D'.resolution r').colourings N
  · rw [stateVector_map φ x ⟨γ', hγ⟩]
    refine Finset.sum_eq_zero fun γ _ => ?_
    suffices h : M γ ⟨γ', hγ⟩ = 0 from mul_eq_zero_of_right _ h
    by_contra hM
    obtain ⟨c, hc, hc'⟩ := hsupp γ _ hM
    have h0 : G c = 0 := (key c).trans (mul_eq_zero_of_right _ hz₀)
    rw [hG hc hc'] at h0
    exact mul_ne_zero (mul_ne_zero (hω₀ γ) hM) (hω'₀ _) h0
  · exact eq_zero_of_mem_colourLattice (stateVector_mem _) fun h =>
      hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

end FloerLinks.LocalMaps

end
