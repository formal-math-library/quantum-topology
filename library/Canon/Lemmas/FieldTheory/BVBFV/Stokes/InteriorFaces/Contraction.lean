/-
Products of forms of two groups of variables, evaluated on a frame of the second group.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Integrating a product over the fibre

A form that vanishes on the last arguments passes a contraction of the other factor of a product.
So on vectors of a base followed by a frame of a fibre, a product of forms of the base and of
forms of a point of the base and the fibre is the product of the former with the contraction of
the latter, and it is linear in this contraction.

## Main definitions

* `BVBFV.fibreContraction q f A`: the contraction of a product with a frame of the fibre.

## Main results

* `BVBFV.wedgeAt_append_frame`: contraction of the second factor of a product.
* `BVBFV.wedgeValue_append_frame`, `BVBFV.wedgeValue_append_frame_eq_zero`: the two cases.
* `BVBFV.exists_coefficients`: a linear function of a form as a combination of its values.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Manifold.WedgeAlgebra Equiv Module

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q a : ℕ}

/-- A product vanishes if more vectors are killed by the first factor than the second one can
take. -/
theorem wedgeAt_eq_zero_of_card_lt (β : V [⋀^Fin p]→L[ℝ] ℝ) (α : V [⋀^Fin a]→L[ℝ] ℝ)
    (u : Fin (p + a) → V) (S : Finset (Fin (p + a))) (hS : a < S.card)
    (h : ∀ i ∈ S, ∀ (z : Fin p → V) (j : Fin p), z j = u i → β z = 0) :
    wedgeAt β α u = 0 := by
  rw [wedgeAt_apply, altSum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  obtain ⟨i, hi⟩ : ∃ i : Fin p, σ (Fin.castAdd a i) ∈ S := by
    by_contra hc
    push Not at hc
    have hsub : S ⊆ Finset.univ.image fun i : Fin a => σ (Fin.natAdd p i) := fun s hs => by
      obtain ⟨r, rfl⟩ := σ.surjective s
      induction r using Fin.addCases with
      | left b => exact absurd hs (hc b)
      | right b => exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at this
    omega
  show _ * (β ((u ∘ ⇑σ) ∘ Fin.castAdd a) * _) = (0 : ℝ)
  rw [h _ hi ((u ∘ ⇑σ) ∘ Fin.castAdd a) i rfl, zero_mul, mul_zero]

/-- The permutations fixing the last point are those of the others. -/
theorem sum_perm_fix_last {m : ℕ} {R : Type*} [AddCommMonoid R] (T : Perm (Fin (m + 1)) → R) :
    (∑ σ, if σ (Fin.last m) = Fin.last m then T σ else 0) =
      ∑ π : Perm (Fin m), T (finSuccEquivLast.symm.permCongr (optionCongr π)) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun π _ => finSuccEquivLast.symm.permCongr (optionCongr π))
    (fun π _ => by simp) (fun π _ π' _ h => ?_) (fun σ hσ => ?_) (fun _ _ => rfl)
  · exact optionCongr_injective ((finSuccEquivLast.symm.permCongr).injective h)
  · set e := (finSuccEquivLast (n := m)).permCongr σ with he
    have h0 : e none = none := by simpa [he] using congrArg finSuccEquivLast (Finset.mem_filter.1 hσ).2
    refine ⟨(Perm.decomposeOption e).2, Finset.mem_univ _, ?_⟩
    have h1 := Perm.decomposeOption.symm_apply_apply e
    rw [Perm.decomposeOption_symm_apply, Perm.decomposeOption_apply] at h1
    simp only [h0, swap_self] at h1
    have h2 : optionCongr (Perm.decomposeOption e).2 = e := by
      rw [Perm.decomposeOption_apply]
      exact h1
    rw [h2, he]
    ext i
    simp

/-- **A last vector killed by the first factor** is an argument of the second one. -/
theorem wedgeAt_snoc (β : V [⋀^Fin p]→L[ℝ] ℝ) (α : V [⋀^Fin (q + 1)]→L[ℝ] ℝ) (v : Fin (p + q) → V)
    {x : V} (hx : ∀ (z : Fin p → V) (i : Fin p), z i = x → β z = 0) :
    wedgeAt β α (Fin.snoc v x) =
      wedgeAt β (frameContraction (fun _ : Fin 1 => x) α) v := by
  classical
  have hu : ∀ i : Fin (q + 1), (Fin.natAdd p i).cast (rfl : p + (q + 1) = (p + q) + 1) =
      Fin.natAdd p i := fun i => rfl
  rw [wedgeAt_apply, wedgeAt_apply, altSum, altSum]
  let u : Fin (p + (q + 1)) → V := Fin.snoc v x
  let top : Fin (p + (q + 1)) := Fin.natAdd p (Fin.last q)
  have htop : top = Fin.last (p + q) := Fin.ext rfl
  let T : Perm (Fin (p + (q + 1))) → ℝ := fun σ => ((Perm.sign σ : ℤ) : ℝ) *
    (β ((u ∘ ⇑σ) ∘ Fin.castAdd (q + 1)) * α ((u ∘ ⇑σ) ∘ Fin.natAdd p))
  have hsplit : ∑ σ, T σ = ∑ k, ∑ σ, if σ k = top then T σ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ.symm top) (fun b _ hb => if_neg fun e => hb ?_) (by simp),
      if_pos (σ.apply_symm_apply top)]
    rw [← e, σ.symm_apply_apply]
  have hleft : ∀ i : Fin p, (∑ σ, if σ (Fin.castAdd (q + 1) i) = top then T σ else 0) = 0 :=
    fun i => Finset.sum_eq_zero fun σ _ => by
      split_ifs with he
      · have : β ((u ∘ ⇑σ) ∘ Fin.castAdd (q + 1)) = 0 := hx _ i (by
          simp only [Function.comp_apply, he, htop, u]
          exact Fin.snoc_last (α := fun _ => V) x v)
        simp [T, this]
      · rfl
  have hright : ∀ i : Fin (q + 1), (∑ σ, if σ (Fin.natAdd p i) = top then T σ else 0) =
      ∑ σ, if σ top = top then T σ else 0 := fun i => by
    rcases eq_or_ne i (Fin.last q) with rfl | hi
    · rfl
    have hne : Fin.natAdd p i ≠ top := fun h => hi (Fin.natAdd_injective _ p h)
    refine Fintype.sum_equiv (Equiv.mulRight (swap (Fin.natAdd p i) top)) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Perm.mul_apply, swap_apply_right]
    refine if_congr Iff.rfl ?_ rfl
    have h1 : ((u ∘ ⇑(σ * swap (Fin.natAdd p i) top)) ∘ Fin.castAdd (q + 1)) =
        (u ∘ ⇑σ) ∘ Fin.castAdd (q + 1) := funext fun b => by
      simp only [Function.comp_apply, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne] <;> simp [top, Fin.ext_iff] <;> omega
    have h2 : ((u ∘ ⇑(σ * swap (Fin.natAdd p i) top)) ∘ Fin.natAdd p) =
        ((u ∘ ⇑σ) ∘ Fin.natAdd p) ∘ ⇑(swap i (Fin.last q)) := funext fun b => by
      simp only [Function.comp_apply, Perm.mul_apply, top,
        (Fin.natAdd_injective (q + 1) p).swap_apply]
    have h3 := α.toAlternatingMap.map_swap ((u ∘ ⇑σ) ∘ Fin.natAdd p) hi
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at h3
    simp only [T, h1, h2, h3, map_mul, Perm.sign_swap hne]
    simp
  have hT : ∀ π : Perm (Fin (p + q)), T (finSuccEquivLast.symm.permCongr (optionCongr π)) =
      ((Perm.sign π : ℤ) : ℝ) * (β ((v ∘ ⇑π) ∘ Fin.castAdd q) *
        frameContraction (fun _ : Fin 1 => x) α ((v ∘ ⇑π) ∘ Fin.natAdd p)) := fun π => by
    set σ : Perm (Fin (p + q + 1)) := finSuccEquivLast.symm.permCongr (optionCongr π)
    have hc : ∀ b : Fin (p + q), σ b.castSucc = (π b).castSucc := fun b => by simp [σ]
    have hl : σ (Fin.last (p + q)) = Fin.last (p + q) := by simp [σ]
    have h1 : (u ∘ ⇑σ) ∘ Fin.castAdd (q + 1) = (v ∘ ⇑π) ∘ Fin.castAdd q := funext fun b => by
      show u (σ _) = v (π _)
      rw [show (Fin.castAdd (q + 1) b : Fin (p + q + 1)) = (Fin.castAdd q b).castSucc from
        Fin.ext rfl, hc]
      exact Fin.snoc_castSucc (α := fun _ => V) x v _
    have h2 : (u ∘ ⇑σ) ∘ Fin.natAdd p =
        Fin.append ((v ∘ ⇑π) ∘ Fin.natAdd p) (fun _ : Fin 1 => x) := funext fun b => by
      rw [Fin.append_right_eq_snoc]
      refine Fin.lastCases ?_ (fun c => ?_) b
      · show u (σ _) = _
        rw [show (Fin.natAdd p (Fin.last q) : Fin (p + q + 1)) = Fin.last (p + q) from Fin.ext rfl,
          hl, Fin.snoc_last]
        exact Fin.snoc_last (α := fun _ => V) x v
      · show u (σ _) = _
        rw [show (Fin.natAdd p c.castSucc : Fin (p + q + 1)) = (Fin.natAdd p c).castSucc from
          Fin.ext rfl, hc, Fin.snoc_castSucc]
        exact Fin.snoc_castSucc (α := fun _ => V) x v _
    simp only [T, frameContraction_apply, ← h1, ← h2]
    rw [show Perm.sign σ = Perm.sign π by simp [σ]]
  show _ • ∑ σ, T σ = _
  rw [hsplit, Fin.sum_univ_add, Finset.sum_eq_zero fun i _ => hleft i, zero_add,
    Finset.sum_congr rfl fun i _ => hright i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    show (∑ σ, if σ top = top then T σ else 0) =
      ∑ π, T (finSuccEquivLast.symm.permCongr (optionCongr π)) by
        rw [htop]; exact sum_perm_fix_last T,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp only [hT]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A last vector and a change of the number of the others. -/
theorem snoc_comp_cast {b c : ℕ} (h : b = c) (g : Fin c → V) (x : V) :
    Fin.snoc g x ∘ Fin.cast (congrArg (· + 1) h) = Fin.snoc (g ∘ Fin.cast h) x := by
  subst h; rfl

/-- **Frame vectors killed by the first factor** are arguments of the second one. -/
theorem wedgeAt_append_frame {N : ℕ} (β : V [⋀^Fin p]→L[ℝ] ℝ)
    (α : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (w : Fin (p + q) → V) (f : Fin N → V)
    (hf : ∀ k (z : Fin p → V) (i : Fin p), z i = f k → β z = 0) :
    wedgeAt β α (Fin.append w f ∘ Fin.cast (Nat.add_assoc p q N).symm) =
      wedgeAt β (frameContraction f α) w := by
  induction N with
  | zero =>
    have : frameContraction f α = α := by
      ext u
      rw [frameContraction_apply, Subsingleton.elim f Fin.elim0, Fin.append_elim0]
      rfl
    rw [this, Subsingleton.elim f Fin.elim0, Fin.append_elim0]
    rfl
  | succ N ih =>
    have hs : Fin.append w f ∘ Fin.cast (Nat.add_assoc p q (N + 1)).symm =
        Fin.snoc (Fin.append w (Fin.init f) ∘ Fin.cast (Nat.add_assoc p q N).symm)
          (f (Fin.last N)) := by
      conv_lhs => rw [← Fin.snoc_init_self f, Fin.append_snoc]
      exact snoc_comp_cast (Nat.add_assoc p q N).symm _ _
    rw [hs, wedgeAt_snoc β (q := q + N) α _ (hf (Fin.last N)),
      ih (frameContraction (fun _ : Fin 1 => f (Fin.last N)) α) (Fin.init f)
        fun k => hf k.castSucc]
    congr 2
    ext u
    rw [frameContraction_apply, frameContraction_apply, frameContraction_apply]
    exact congrArg α (by rw [Fin.append_right_eq_snoc, ← Fin.append_snoc, Fin.snoc_init_self])

variable {X E U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] {N D : ℕ}

/-- The contraction of the product `A` with the frame `f` of the fibre, as a form of degree `q` on
the base. -/
def fibreContraction (q : ℕ) (f : Fin N → U) (A : List (HomForm (E × U))) :
    E [⋀^Fin q]→L[ℝ] ℝ :=
  (frameContraction (fun i => ((0 : E), f i)) (wedgeForm (q + N) A)).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ E U)

/-- The values of the contraction. -/
theorem fibreContraction_apply (f : Fin N → U) (A : List (HomForm (E × U))) (v : Fin q → E) :
    fibreContraction q f A v =
      wedgeValue A (Fin.append (fun i => (v i, (0 : U))) fun i => ((0 : E), f i)) :=
  wedgeForm_apply _ _

/-- Pulling back keeps the degree of a product. -/
theorem degreeSum_map_comp (l : List (HomForm V)) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : W →L[ℝ] V) : degreeSum (l.map (·.comp A)) = degreeSum l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, degreeSum, ih]; rfl

/-- **A product on vectors of the base followed by a frame of the fibre**: the factors of the base
times the contraction of the others. -/
theorem wedgeValue_append_frame (B : List (HomForm X)) (A : List (HomForm (E × U)))
    (pr : X →L[ℝ] E) (hq : degreeSum B + q = D) (w : Fin D → X) (f : Fin N → U) :
    wedgeValue (B.map (·.comp (ContinuousLinearMap.fst ℝ X U)) ++
        A.map (·.comp ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod
          (ContinuousLinearMap.snd ℝ X U))))
        (Fin.append (fun i => (w i, (0 : U))) fun i => ((0 : X), f i)) =
      wedgeAt (wedgeForm (degreeSum B) B) ((fibreContraction q f A).compContinuousLinearMap pr)
        (w ∘ Fin.cast hq) := by
  subst hq
  set L := (pr.comp (ContinuousLinearMap.fst ℝ X U)).prod (ContinuousLinearMap.snd ℝ X U)
  by_cases hA : degreeSum A = q + N
  · have hB' : degreeSum (B.map (·.comp (ContinuousLinearMap.fst ℝ X U))) = degreeSum B := by
      simp [degreeSum_map_comp]
    have hA' : degreeSum (A.map (·.comp L)) = q + N := by
      simp [← hA, degreeSum_map_comp]
    rw [wedgeValue_congr_cast _ (Nat.add_assoc (degreeSum B) q N).symm, ← wedgeForm_apply,
      wedgeForm_append _ _ hB' hA']
    have hb : wedgeForm (degreeSum B) (B.map (·.comp (ContinuousLinearMap.fst ℝ X U))) =
        (wedgeForm (degreeSum B) B).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X U) :=
      ContinuousAlternatingMap.ext fun z => by
        rw [wedgeForm_apply, wedgeValue_map_comp, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          wedgeForm_apply]
    rw [hb]
    refine (wedgeAt_append_frame _ _ (fun i => (w i, (0 : U))) (fun i => ((0 : X), f i))
      fun k z i hz => (wedgeForm (degreeSum B) B).map_coord_zero i (by simp [hz])).trans ?_
    have hw : (fun i => (w i, (0 : U))) = ⇑(ContinuousLinearMap.inl ℝ X U) ∘ w := rfl
    rw [hw, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← wedgeAt_compContinuousLinearMap]
    show wedgeAt _ _ w = wedgeAt _ _ w
    congr 2
    ext z
    · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, frameContraction_apply]
      refine Eq.trans ?_ (fibreContraction_apply f A _).symm
      rw [wedgeForm_apply]
      refine (wedgeValue_map_comp A L _).trans (congrArg (wedgeValue A) (funext fun i => ?_))
      refine Fin.addCases (fun c => ?_) (fun c => ?_) i <;> simp [L]
  · rw [wedgeValue_of_degreeSum_ne (by
      rw [degreeSum_append, show degreeSum (A.map (·.comp L)) = degreeSum A by
        simp [degreeSum_map_comp],
        show degreeSum (B.map (·.comp (ContinuousLinearMap.fst ℝ X U))) = degreeSum B by
        simp [degreeSum_map_comp]]
      omega)]
    have : fibreContraction q f A = 0 := ContinuousAlternatingMap.ext fun v => by
      rw [fibreContraction_apply, wedgeValue_of_degreeSum_ne hA]; rfl
    rw [this]
    simp [wedgeAt_apply, altSum]

/-- The product vanishes if the factors of the base have a degree above that of the base
vectors. -/
theorem wedgeValue_append_frame_eq_zero (B : List (HomForm X)) (A : List (HomForm (X × U)))
    (hD : D < degreeSum B) (w : Fin D → X) (f : Fin N → U) :
    wedgeValue (B.map (·.comp (ContinuousLinearMap.fst ℝ X U)) ++ A)
        (Fin.append (fun i => (w i, (0 : U))) fun i => ((0 : X), f i)) = 0 := by
  have hB' : degreeSum (B.map (·.comp (ContinuousLinearMap.fst ℝ X U))) = degreeSum B := by
    simp [degreeSum_map_comp]
  by_cases hA : degreeSum B + degreeSum A = D + N
  · rw [wedgeValue_congr_cast _ hA, ← wedgeForm_apply, wedgeForm_append _ _ hB' rfl]
    refine wedgeAt_eq_zero_of_card_lt _ _ _
      ((Finset.univ : Finset (Fin N)).image fun k => (Fin.natAdd D k).cast hA.symm) ?_ ?_
    · rw [Finset.card_image_of_injective _ fun a b h => Fin.natAdd_injective N D (Fin.cast_injective _ h),
        Finset.card_univ, Fintype.card_fin]
      omega
    · intro i hi z j hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      rw [wedgeForm_apply, wedgeValue_map_comp, ← wedgeForm_apply]
      exact (wedgeForm (degreeSum B) B).map_coord_zero j (by simp [hz])
  · exact wedgeValue_of_degreeSum_ne (by rw [degreeSum_append, hB']; exact hA) _

/-- **A linear function of a form** is a combination of its values on lists of basis vectors. -/
theorem exists_coefficients {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)
    (Λ : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : (Fin q → κ) → ℝ, ∀ θ, Λ θ = ∑ i, c i * θ (b ∘ i) := by
  classical
  let T : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin q → κ) → ℝ) :=
    { toFun := fun θ i => θ (b ∘ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : LinearMap.ker T = ⊥ := (Submodule.eq_bot_iff _).2 fun θ hθ =>
    ContinuousAlternatingMap.toAlternatingMap_injective
      (Module.Basis.ext_alternating b fun i _ => congrFun (LinearMap.mem_ker.1 hθ) i)
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨fun i => Λ (R (Pi.single i 1)), fun θ => ?_⟩
  conv_lhs => rw [show θ = R (T θ) from (LinearMap.congr_fun hR θ).symm, pi_eq_sum_univ' (T θ)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The product of forms of the base with a form of the fibre contraction is linear in it. -/
def baseProduct (β : X [⋀^Fin p]→L[ℝ] ℝ) (pr : X →L[ℝ] E) (w : Fin (p + q) → X) :
    (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun θ := wedgeAt β (θ.compContinuousLinearMap pr) w
  map_add' θ θ' := by
    rw [show (θ + θ').compContinuousLinearMap pr =
      θ.compContinuousLinearMap pr + θ'.compContinuousLinearMap pr from rfl, wedgeAt_add_right]
    rfl
  map_smul' c θ := by
    rw [show (c • θ).compContinuousLinearMap pr = c • θ.compContinuousLinearMap pr from rfl,
      wedgeAt_smul_right]
    rfl

end BVBFV
