/-
A covector times a product of forms which degenerates along one vector in the limit.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.GroupTheory.Perm.Fin

/-!
# Wedges with a degenerating direction

If forms converge to forms killing one vector of a frame, then against bounded covectors their
product on the frame only sees, in the limit, the value of the covectors on that vector.

* `BVBFV.wedgeValue_cons_of_kills`: a covector killing all vectors of a frame but the first.
* `BVBFV.tendsto_wedgeValue_cons_radial`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set Equiv
open scoped Topology Manifold

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A covector with value one on the first vector of a frame and zero on the others times forms
gives the product of the forms on the others. -/
theorem wedgeValue_cons_of_kills (a : V [⋀^Fin 1]→L[ℝ] ℝ) (l : List (HomForm V)) {d : ℕ}
    (hd : degreeSum l = d) (w : Fin (1 + d) → V) (h0 : a (fun _ => w 0) = 1)
    (h : ∀ i, i ≠ 0 → a (fun _ => w i) = 0) :
    wedgeValue (⟨1, a⟩ :: l) w = wedgeValue l fun i => w (Fin.natAdd 1 i) := by
  classical
  have hfix : ∀ σ : Perm (Fin (1 + d)), σ 0 = 0 →
      ((Perm.sign σ : ℤ) : ℝ) * wedgeValue l (w ∘ σ ∘ Fin.natAdd 1) =
        wedgeValue l fun i => w (Fin.natAdd 1 i) := by
    intro σ hσ
    have hne : ∀ i : Fin d, σ (Fin.natAdd 1 i) ≠ 0 := fun i hi =>
      absurd (σ.injective (hi.trans hσ.symm)) (by simp [Fin.ext_iff])
    have hex : ∀ i, ∃ i', σ (Fin.natAdd 1 i) = Fin.natAdd 1 i' := fun i => by
      have hi := hne i
      induction hx : σ (Fin.natAdd 1 i) using Fin.addCases with
      | left i' =>
        rw [hx, Subsingleton.elim i' 0] at hi
        exact absurd (Fin.ext rfl) hi
      | right i' => exact ⟨i', rfl⟩
    choose f hf using hex
    have hinj : Injective f := fun i i' hii => by
      have := (hf i).trans ((congrArg (Fin.natAdd 1) hii).trans (hf i').symm)
      exact Fin.natAdd_injective _ _ (σ.injective this)
    let τ : Perm (Fin d) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
    have hτ : σ = finSumFinEquiv.permCongr (Perm.sumCongr (1 : Perm (Fin 1)) τ) := by
      refine Equiv.ext fun i => ?_
      induction i using Fin.addCases with
      | left i =>
        rw [Subsingleton.elim i 0]
        simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Perm.sumCongr_apply,
          Sum.map_inl, Perm.coe_one, id_eq, finSumFinEquiv_apply_left]
        rw [show Fin.castAdd d (0 : Fin 1) = 0 from Fin.ext rfl, hσ]
      | right i =>
        simp [Equiv.permCongr_apply, hf i, τ]
        rfl
    have hsign : Perm.sign σ = Perm.sign τ := by
      rw [hτ, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, one_mul]
    have hw : w ∘ σ ∘ Fin.natAdd 1 = (fun i => w (Fin.natAdd 1 i)) ∘ τ :=
      funext fun i => congrArg w (hf i)
    rw [hw, ← wedgeForm_apply, ← wedgeForm_apply, hsign]
    have h1 := (wedgeForm d l).toAlternatingMap.map_perm (fun i => w (Fin.natAdd 1 i)) τ
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at h1
    rw [h1, Units.smul_def, zsmul_eq_mul, ← mul_assoc]
    norm_cast
    rw [Int.units_mul_self]
    simp
  rw [wedgeValue_cons (⟨1, a⟩ : HomForm V) l hd rfl w]
  have hterm : ∀ σ : Perm (Fin (1 + d)),
      ((Perm.sign σ : ℤ) : ℝ) * (a (w ∘ Fin.cast rfl ∘ σ ∘ Fin.castAdd d) *
        wedgeValue l (w ∘ Fin.cast rfl ∘ σ ∘ Fin.natAdd 1)) =
      if σ 0 = 0 then wedgeValue l fun i => w (Fin.natAdd 1 i) else 0 := by
    intro σ
    have hc : w ∘ Fin.cast rfl ∘ σ ∘ Fin.castAdd d = fun _ : Fin 1 => w (σ 0) :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hc]
    split_ifs with hσ
    · rw [hσ, h0, one_mul]
      exact hfix σ hσ
    · rw [h _ hσ, zero_mul, mul_zero]
  have hcard : (Finset.univ.filter fun σ : Perm (Fin (1 + d)) => σ 0 = 0).card = d.factorial := by
    have e : (Finset.univ.filter fun σ : Perm (Fin (1 + d)) => σ 0 = 0).card =
        Fintype.card {σ : Perm (Fin (1 + d)) // ∀ x, ¬ x ≠ 0 → σ x = x} := by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (Finset.filter_congr fun σ _ => by simp)
    rw [e, ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm fun x : Fin (1 + d) => x ≠ 0),
      Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hcard, nsmul_eq_mul]
  simp [Nat.factorial_ne_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Degeneration along a vector.** Bounded covectors times forms tending to pull-backs by a
map killing the vector `B i₀` of a basis: on the basis only the values at that vector count. -/
theorem tendsto_wedgeValue_cons_radial [FiniteDimensional ℝ V] {γ J : Type*} {l : Filter γ} (L : List J) (q : J → ℕ)
    {D : ℕ} (B : Basis (Fin D) ℝ V) (i₀ : Fin D) {β : γ → V →L[ℝ] ℝ} {R c : ℝ}
    (hbound : ∀ᶠ t in l, ∀ i, |β t (B i)| ≤ R)
    (hβ : Tendsto (fun t => β t (B i₀)) l (𝓝 c))
    {a : γ → ∀ j, V [⋀^Fin (q j)]→L[ℝ] ℝ} {b : ∀ j, W [⋀^Fin (q j)]→L[ℝ] ℝ} {A : V →L[ℝ] W}
    (hA : A (B i₀) = 0)
    (ha : ∀ j ∈ L, Tendsto (fun t => a t j) l (𝓝 ((b j).compContinuousLinearMap A))) :
    Tendsto (fun t => wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
        (β t)⟩ :: L.map fun j => (⟨q j, a t j⟩ : HomForm V)) B) l
      (𝓝 (c * wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (B.coord i₀))⟩ ::
          L.map fun j => (⟨q j, (b j).compContinuousLinearMap A⟩ : HomForm V)) B)) := by
  classical
  let e : Fin D → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (𝕜 := ℝ) (B.coord i)
  let T : Fin D → (∀ j, V [⋀^Fin (q j)]→L[ℝ] ℝ) → ℝ := fun i a' =>
    wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i)⟩ ::
      L.map fun j => (⟨q j, a' j⟩ : HomForm V)) B
  have hexp : ∀ (φ : V →L[ℝ] ℝ) a', wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ
      (0 : Fin 1) φ⟩ :: L.map fun j => (⟨q j, a' j⟩ : HomForm V)) B =
        ∑ i, φ (B i) * T i a' := by
    intro φ a'
    have hφ : ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) φ =
        ∑ i, φ (B i) • ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i) := by
      ext v
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul, e,
        LinearMap.coe_toContinuousLinearMap']
      refine (congrArg φ (B.sum_repr (v 0))).symm.trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, Basis.coord_apply, smul_eq_mul, mul_comm]
    rw [hφ]
    suffices key : ∀ s : Finset (Fin D), wedgeValue
        (⟨1, ∑ i ∈ s, φ (B i) • ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i)⟩ ::
          L.map fun j => (⟨q j, a' j⟩ : HomForm V)) B = ∑ i ∈ s, φ (B i) * T i a' from key _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact wedgeValue_eq_zero_of_mem (List.mem_cons_self ..) _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      refine (wedgeValue_add [] _ (φ (B i) • _) _ _).trans ?_
      exact congrArg (· + _) (wedgeValue_smul [] _ (φ (B i)) _ _)
  have hT : ∀ i, Tendsto (fun t => T i (a t)) l
      (𝓝 (T i fun j => (b j).compContinuousLinearMap A)) := by
    intro i
    let q' : Option J → ℕ := fun o => o.elim 1 q
    let f : (∀ j, V [⋀^Fin (q j)]→L[ℝ] ℝ) → ∀ o : Option J, V [⋀^Fin (q' o)]→L[ℝ] ℝ :=
      fun a' o => match o with
        | none => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i)
        | some j => a' j
    have hcont := continuousOn_univ.1 (continuousOn_wedgeValue (s := univ) (none :: L.map some)
      q' f (fun o _ => match o with
        | none => continuousOn_const
        | some j => (continuous_apply j).continuousOn) (fun _ => ⇑B) continuousOn_const)
    have hlist : ∀ a', T i a' =
        wedgeValue ((none :: L.map some).map fun o => (⟨q' o, f a' o⟩ : HomForm V)) B :=
      fun a' => by
        simp only [T, List.map_cons, List.map_map]
        rfl
    let a' : γ → ∀ j, V [⋀^Fin (q j)]→L[ℝ] ℝ := fun t j =>
      if j ∈ L then a t j else (b j).compContinuousLinearMap A
    have ha' : Tendsto a' l (𝓝 fun j => (b j).compContinuousLinearMap A) :=
      tendsto_pi_nhds.2 fun j => by
        by_cases hj : j ∈ L
        · simpa [a', hj] using ha j hj
        · simpa [a', hj] using tendsto_const_nhds
    have heq : ∀ t, T i (a t) = T i (a' t) := fun t => by
      simp only [T]
      exact congrArg (fun l' : List (HomForm V) => wedgeValue
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i)⟩ :: l') B)
        (List.map_congr_left fun j hj => by simp [a', hj])
    simp only [heq, hlist]
    exact (hcont.tendsto _).comp ha'
  have hkill : ∀ i, i ≠ i₀ → T i (fun j => (b j).compContinuousLinearMap A) = 0 := by
    intro i hi
    let C : V →L[ℝ] W × ℝ := A.prod (e i)
    have hC : C (B i₀) = 0 := by
      simp [C, hA, e, Ne.symm hi]
    have hlist : ((⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (e i)⟩ :
        HomForm V) :: L.map fun j => (⟨q j, (b j).compContinuousLinearMap A⟩ : HomForm V)) =
        ((⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (W × ℝ) ℝ (0 : Fin 1)
            (ContinuousLinearMap.snd ℝ W ℝ)⟩ : HomForm (W × ℝ)) :: L.map fun j =>
          (⟨q j, (b j).compContinuousLinearMap (ContinuousLinearMap.fst ℝ W ℝ)⟩ :
            HomForm (W × ℝ))).map (HomForm.comp · C) := by
      rw [List.map_cons, List.map_map]
      rfl
    simp only [T]
    rw [hlist, wedgeValue_map_comp, ← wedgeForm_apply]
    exact (wedgeForm D _).map_coord_zero i₀ hC
  simp only [hexp]
  have hcoord : ∀ i, LinearMap.toContinuousLinearMap (𝕜 := ℝ) (B.coord i₀) (B i) =
      if i = i₀ then 1 else 0 := fun i => by
    simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hlimit : (c * ∑ i, LinearMap.toContinuousLinearMap (𝕜 := ℝ) (B.coord i₀) (B i) *
      T i fun j => (b j).compContinuousLinearMap A) =
      ∑ i, if i = i₀ then c * T i₀ (fun j => (b j).compContinuousLinearMap A) else 0 := by
    simp only [hcoord, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hlimit]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi
    rw [if_pos rfl]
    exact hβ.mul (hT i)
  · rw [if_neg hi]
    have h0 : Tendsto (fun t => R * T i (a t)) l (𝓝 0) := by
      have h := (hT i).const_mul R
      rwa [hkill i hi, mul_zero] at h
    refine squeeze_zero_norm' ?_ (by simpa using h0.abs : Tendsto (fun t => |R * T i (a t)|) l
      (𝓝 0))
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((ht i).trans (le_abs_self R)) (abs_nonneg _)

end BVBFV
