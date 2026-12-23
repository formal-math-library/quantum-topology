/-
The homology over the integers of a transposed differential.
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The transpose of a square-zero map

A square-zero endomorphism of a free module of finite rank over the integers is conjugate to its
transpose: in Smith normal form it carries some basis vectors to multiples of others, and pairing
these with each other and the remaining ones with themselves gives a symmetric unimodular form for
which it is self-adjoint.  So a transposed differential has the same homology, also when it is
twisted by signs of the basis vectors that change along the differential.

## Main results

* `FarFloer.Signs.exists_linearEquiv_transpose`: conjugacy to the transpose.
* `FarFloer.Signs.nonempty_homology_addEquiv_of_transpose`: the homology.
-/

open Finsupp Module Submodule

namespace FarFloer.Signs

variable {ι : Type*}

/-- **A square-zero map is conjugate to its transpose.** -/
theorem exists_linearEquiv_transpose [Finite ι] (d t : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ))
    (hd : ∀ v, d (d v) = 0) (ht : ∀ x y, t (single y 1) x = d (single x 1) y) :
    ∃ e : (ι →₀ ℤ) ≃ₗ[ℤ] (ι →₀ ℤ), ∀ v, e (d v) = t (e v) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, bM, bN, f, a, hsnf⟩ := (LinearMap.range d).smithNormalForm Finsupp.basisSingleOne
  set s : Fin k → (ι →₀ ℤ) := fun i => bM (f i)
  set S : Fin k → (ι →₀ ℤ) →ₗ[ℤ] ℤ := fun i => bM.coord (f i)
  set φ : Fin k → (ι →₀ ℤ) →ₗ[ℤ] ℤ := fun i => bN.coord i ∘ₗ d.rangeRestrict
  have hSs : ∀ i j, S i (s j) = if j = i then 1 else 0 := fun i j => by
    simp [S, s, Basis.coord_apply, Basis.repr_self, single_apply, f.injective.eq_iff]
  have ha : ∀ i, a i ≠ 0 := fun i hi => bN.ne_zero i (Subtype.ext (by simp [hsnf, hi]))
  have hds : ∀ i, d (s i) = 0 := fun i => by
    obtain ⟨w, hw⟩ := (bN i).2
    have h := hd w
    rw [hw, hsnf, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (ha i)
  choose w hw using fun i => (bN i).2
  set w' : Fin k → (ι →₀ ℤ) := fun i => w i - ∑ j, S j (w i) • s j
  have hdw : ∀ i, d (w' i) = (bN i : ι →₀ ℤ) := fun i => by simp [w', map_sum, hds, hw]
  have hφw : ∀ i j, φ i (w' j) = if j = i then 1 else 0 := fun i j => by
    have : d.rangeRestrict (w' j) = bN j := Subtype.ext (hdw j)
    simp [φ, this, Basis.coord_apply, Basis.repr_self, single_apply]
  have hφs : ∀ i j, φ i (s j) = 0 := fun i j => by
    have : d.rangeRestrict (s j) = 0 := Subtype.ext (hds j)
    simp [φ, this]
  have hSw : ∀ i j, S i (w' j) = 0 := fun i j => by
    simp [w', map_sum, hSs, Finset.sum_ite_eq']
  have hdφ : ∀ v, d v = ∑ i, φ i v • a i • s i := fun v => by
    have h := congrArg Subtype.val (bN.sum_repr (d.rangeRestrict v))
    simp only [AddSubmonoidClass.coe_finsetSum, coe_smul_of_tower, hsnf] at h
    exact h.symm
  -- the part that is left
  set p : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) :=
    LinearMap.id - ∑ i, (S i).smulRight (s i) - ∑ i, (φ i).smulRight (w' i)
  have hp : ∀ v, p v = v - ∑ i, S i v • s i - ∑ i, φ i v • w' i := fun v => by simp [p]
  have hps : ∀ j, p (s j) = 0 := fun j => by simp [hp, hSs, hφs, Finset.sum_ite_eq]
  have hpw : ∀ j, p (w' j) = 0 := fun j => by simp [hp, hSw, hφw, Finset.sum_ite_eq]
  have hSp : ∀ i v, S i (p v) = 0 := fun i v => by
    simp [hp, map_sum, hSs, hSw, Finset.sum_ite_eq']
  have hφp : ∀ i v, φ i (p v) = 0 := fun i v => by
    simp [hp, map_sum, hφs, hφw, Finset.sum_ite_eq']
  set u := Module.Free.chooseBasis ℤ ↥(LinearMap.range p)
  set P : _ → (ι →₀ ℤ) →ₗ[ℤ] ℤ := fun l => u.coord l ∘ₗ p.rangeRestrict
  have hPu : ∀ l l', P l (u l') = if l' = l then 1 else 0 := fun l l' => by
    obtain ⟨v, hv⟩ := (u l').2
    have : p.rangeRestrict (u l' : ι →₀ ℤ) = u l' := Subtype.ext (by
      show p (u l') = u l'
      rw [← hv, hp (p v)]
      simp [hSp, hφp])
    simp [P, this, Basis.coord_apply, Basis.repr_self, single_apply]
  have hP0 : ∀ l v, p v = 0 → P l v = 0 := fun l v hv => by
    have : p.rangeRestrict v = 0 := Subtype.ext hv
    simp [P, this]
  have hSu : ∀ i l, S i (u l) = 0 ∧ φ i (u l) = 0 := fun i l => by
    obtain ⟨v, hv⟩ := (u l).2
    exact ⟨hv ▸ hSp i v, hv ▸ hφp i v⟩
  have hdecomp : ∀ v, v = (∑ i, S i v • s i) + (∑ i, φ i v • w' i) + ∑ l, P l v • (u l : ι →₀ ℤ) :=
    fun v => by
      have h := congrArg Subtype.val (u.sum_repr (p.rangeRestrict v))
      simp only [AddSubmonoidClass.coe_finsetSum, coe_smul_of_tower] at h
      have h' : ∑ l, P l v • (u l : ι →₀ ℤ) = p v := h
      rw [h', hp]
      abel
  -- the form
  let B : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) →ₗ[ℤ] ℤ :=
    ∑ i, ((S i).smulRight (φ i) + (φ i).smulRight (S i)) + ∑ l, (P l).smulRight (P l)
  have hB : ∀ v v', B v v' = ∑ i, (S i v * φ i v' + φ i v * S i v') + ∑ l, P l v * P l v' :=
    fun v v' => by simp [B]
  have hBd : ∀ v v', B (d v) v' = B v (d v') := fun v v' => by
    have h0 : ∀ j i, φ j (s i) = 0 ∧ S j (s i) = if i = j then 1 else 0 := fun j i =>
      ⟨hφs j i, hSs j i⟩
    simp only [hB, hdφ v, hdφ v', map_sum, map_smul, smul_eq_mul, h0, mul_zero,
      Finset.sum_const_zero, hP0 _ _ (hps _), mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_zero, zero_add, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [ite_mul, Finset.sum_ite_eq, mul_comm (a i)]
  let E : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) :=
    (linearEquivFunOnFinite ℤ ℤ ι).symm.toLinearMap ∘ₗ
      LinearMap.pi fun x => B.flip (single x 1)
  have hE : ∀ v x, E v x = B v (single x 1) := fun v x => rfl
  have hsum : ∀ v : ι →₀ ℤ, v = ∑ x, v x • single x (1 : ℤ) := fun v => by
    simp
  have hEB : ∀ v v', B v v' = ∑ x, v' x * E v x := fun v v' => by
    conv_lhs => rw [hsum v', map_sum]
    exact Finset.sum_congr rfl fun x _ => map_smul _ _ _
  have hsurj : Function.Surjective E := fun τ => by
    let ξ : (ι →₀ ℤ) →ₗ[ℤ] ℤ := linearCombination ℤ τ
    refine ⟨(∑ i, ξ (w' i) • s i) + (∑ i, ξ (s i) • w' i) + ∑ l, ξ (u l) • (u l : ι →₀ ℤ),
      Finsupp.ext fun x => ?_⟩
    have hx : τ x = ξ (single x 1) := by simp [ξ]
    rw [hx]
    conv_rhs => rw [hdecomp (single x 1)]
    rw [hE, hB]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hSs, hSw, (hSu _ _).1, (hSu _ _).2, hφs,
      hφw, hP0 _ _ (hps _), hP0 _ _ (hpw _), hPu, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero, zero_add,
      Finset.sum_add_distrib]
    simp only [mul_comm (ξ _)]
    abel
  refine ⟨LinearEquiv.ofBijective E ⟨OrzechProperty.injective_of_surjective_endomorphism E hsurj,
    hsurj⟩, fun v => Finsupp.ext fun x => ?_⟩
  show E (d v) x = t (E v) x
  rw [hE, hBd, hEB]
  conv_rhs => rw [hsum (E v), map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Finsupp.smul_apply, ht, smul_eq_mul, mul_comm]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {d : M →ₗ[ℤ] M} {d' : N →ₗ[ℤ] N}

/-- An equivalence that carries cycles and boundaries to cycles and boundaries gives one of the
homologies. -/
theorem nonempty_homology_addEquiv_of_map (e : M ≃ₗ[ℤ] N)
    (hker : (LinearMap.ker d).map (e : M →ₗ[ℤ] N) = LinearMap.ker d')
    (hrange : (LinearMap.range d).map (e : M →ₗ[ℤ] N) = LinearMap.range d') :
    Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
      (↥(LinearMap.ker d') ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d'))) := by
  refine ⟨(Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hker) ?_).toAddEquiv⟩
  ext ⟨w, hw⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap]
  constructor
  · rintro ⟨v, hv, hvw⟩
    exact hrange ▸ ⟨_, hv, congrArg Subtype.val hvw⟩
  · intro h
    obtain ⟨v, hv, hvw⟩ := hrange.symm ▸ h
    obtain ⟨u, hu, huw⟩ := hker.symm ▸ hw
    obtain rfl : u = v := e.injective (huw.trans hvw.symm)
    exact ⟨⟨u, hu⟩, hv, Subtype.ext hvw⟩

variable {κ : Type*}

/-- **The transposed differential has the same homology**, also twisted by signs that change
along the differential. -/
theorem nonempty_homology_addEquiv_of_transpose [Finite ι] (g : κ ≃ ι) (s : ι → ℤˣ)
    {d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)} {d' : (κ →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ)} (hd : ∀ v, d (d v) = 0)
    (hs : ∀ x y, d (single x 1) y ≠ 0 → s y = -s x)
    (h : ∀ x y, d' (single y 1) x = (s (g x) : ℤ) * d (single (g x) 1) (g y)) :
    Nonempty ((↥(LinearMap.ker d') ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')) ≃+
      (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))) := by
  classical
  let σ : (ι →₀ ℤ) ≃ₗ[ℤ] (ι →₀ ℤ) := LinearEquiv.ofInvolutive
    (linearCombination ℤ fun x => single x (s x : ℤ)) fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single x a => simp [mul_assoc, ← Units.val_mul, Int.units_mul_self]
  have hσ₀ : ∀ v, σ v = linearCombination ℤ (fun x => single x (s x : ℤ)) v := fun _ => rfl
  have hσ : ∀ v y, σ v y = (s y : ℤ) * v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, mul_add]
    | single x a =>
      rcases eq_or_ne x y with rfl | hxy <;> simp [mul_comm, *]
  have hσσ : ∀ v, σ (σ v) = v := fun v => σ.left_inv v
  have hanti : ∀ v, σ (d v) = -d (σ v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, neg_add]
    | single x a =>
      have hx : σ (single x 1) = (s x : ℤ) • single x 1 := by
        simp [hσ₀]
      rw [← smul_single_one x a, map_smul, map_smul, map_smul, map_smul, hx, map_smul, ← smul_neg]
      refine congrArg (a • ·) (Finsupp.ext fun y => ?_)
      rw [hσ, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases eq_or_ne (d (single x 1) y) 0 with h0 | h0
      · simp [h0]
      · simp [hs x y h0]
  -- the twisted differential and its transpose
  let dσ := d ∘ₗ σ.toLinearMap
  obtain ⟨e, he⟩ := exists_linearEquiv_transpose dσ
    ((Finsupp.domLCongr g).toLinearMap ∘ₗ d' ∘ₗ (Finsupp.domLCongr g).symm.toLinearMap)
    (fun v => by
      show d (σ (d (σ v))) = 0
      rw [hanti, hσσ, map_neg, hd, neg_zero])
    (fun x y => by
      have hx : σ (single x 1) = (s x : ℤ) • single x 1 := by
        simp [hσ₀]
      obtain ⟨x, rfl⟩ := g.surjective x
      obtain ⟨y, rfl⟩ := g.surjective y
      show (equivMapDomain g (d' (equivMapDomain g.symm (single (g y) 1)))) (g x) =
        d (σ (single (g x) 1)) (g y)
      rw [hx, map_smul]
      simp [h])
  let E := e.trans (Finsupp.domLCongr g).symm
  have hE : ∀ v, E (dσ v) = d' (E v) := fun v => by
    show (Finsupp.domLCongr g).symm (e (dσ v)) = _
    rw [he]
    exact (Finsupp.domLCongr g).symm_apply_apply _
  obtain ⟨h₁⟩ := nonempty_homology_addEquiv_of_map (d := dσ) (d' := d') E (by
      ext w
      obtain ⟨v, rfl⟩ := E.surjective w
      rw [Submodule.mem_map_equiv, E.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker, ← hE]
      exact E.map_eq_zero_iff.symm) (by
      rw [← LinearMap.range_comp, show E.toLinearMap ∘ₗ dσ = d' ∘ₗ E.toLinearMap from
        LinearMap.ext hE, LinearMap.range_comp_of_range_eq_top _ E.range])
  obtain ⟨h₂⟩ := nonempty_homology_addEquiv_of_map (d := dσ) (d' := d) σ (by
      ext w
      obtain ⟨v, rfl⟩ := σ.surjective w
      rw [Submodule.mem_map_equiv, σ.symm_apply_apply]
      exact Iff.rfl) (by
      rw [← LinearMap.range_comp, show σ.toLinearMap ∘ₗ dσ = -d from LinearMap.ext fun v => by
        show σ (d (σ v)) = -d v
        rw [hanti, hσσ], LinearMap.range_neg])
  exact ⟨h₁.symm.trans h₂⟩

end FarFloer.Signs
