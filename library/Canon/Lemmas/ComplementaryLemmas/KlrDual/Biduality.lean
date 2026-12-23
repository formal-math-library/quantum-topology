import Canon.Lemmas.KLR.Duality

/-!
# The double dual of a graded module

For a graded ring `A` with a degree-preserving antiinvolution `φ`, a graded module maps to its
double dual `GradedModuleCatB.dual φ hφ (GradedModuleCatB.dual φ hφ P)` by evaluation,
`p ↦ (f ↦ φ(f(p)))`. The map is natural in `P`, and it is an isomorphism when `P` is finitely
generated and projective.
-/

universe u w

open CategoryTheory GradedModuleCatB

namespace ComplementaryLemmas.GradedDual

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] (φ : A →+* Aᵐᵒᵖ)
  (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m) (hφφ : ∀ a, (φ (φ a).unop).unop = a)

section

variable {P Q : GradedModuleCatB 𝒜}

include hφφ in
/-- Evaluation at an element `p` of a graded module, a linear map on the dual:
`f ↦ φ(f(p))`. -/
def evalAt (p : P) : dual φ hφ P →ₗ[A] A where
  toFun f := (φ (dualVal φ hφ f p)).unop
  map_add' f g := by
    rw [dualVal_add, LinearMap.add_apply, map_add, MulOpposite.unop_add]
  map_smul' a f := by
    rw [dualVal_smul_apply, map_mul, MulOpposite.unop_mul, hφφ, RingHom.id_apply, smul_eq_mul]

theorem evalAt_apply (p : P) (f : dual φ hφ P) :
    evalAt φ hφ hφφ p f = (φ (dualVal φ hφ f p)).unop := rfl

theorem evalAt_mem_homDeg {n : ℤ} {p : P} (hp : p ∈ P.deg n) :
    evalAt φ hφ hφφ p ∈ homDeg (dual φ hφ P) n := fun d f hf => by
  rw [evalAt_apply, add_comm]
  exact hφ _ _ (hf n p hp)

theorem evalAt_add (p q : P) : evalAt φ hφ hφφ (p + q) = evalAt φ hφ hφφ p + evalAt φ hφ hφφ q :=
  LinearMap.ext fun f => by
    rw [LinearMap.add_apply, evalAt_apply, evalAt_apply, evalAt_apply, map_add, map_add,
      MulOpposite.unop_add]

theorem evalAt_mem (p : P) : evalAt φ hφ hφφ p ∈ ⨆ d, homDeg (dual φ hφ P) d := by
  have hp : p ∈ ⨆ n, P.deg n := by rw [iSup_deg]; exact AddSubgroup.mem_top p
  refine AddSubgroup.iSup_induction P.deg
    (C := fun p => evalAt φ hφ hφφ p ∈ ⨆ d, homDeg (dual φ hφ P) d) hp (fun n x hx => ?_) ?_ ?_
  · exact AddSubgroup.mem_iSup_of_mem n (evalAt_mem_homDeg φ hφ hφφ hx)
  · have h : evalAt φ hφ hφφ (0 : P) = 0 := LinearMap.ext fun f => by
      rw [evalAt_apply, map_zero, map_zero]; rfl
    rw [h]
    exact zero_mem _
  · intro x y hx hy
    rw [evalAt_add]
    exact add_mem hx hy

/-- The map from a graded module to its double dual: `p ↦ (f ↦ φ(f(p)))`. -/
def toBidual (P : GradedModuleCatB 𝒜) : P ⟶ dual φ hφ (dual φ hφ P) :=
  ofLinearMap
    { toFun := fun p => dualMk φ hφ (evalAt φ hφ hφφ p) (evalAt_mem φ hφ hφφ p)
      map_add' := fun p q => dualVal_injective φ hφ (evalAt_add φ hφ hφφ p q)
      map_smul' := fun a p => dualVal_injective φ hφ (LinearMap.ext fun f => by
        rw [RingHom.id_apply, dualVal_smul_apply, dualVal_dualMk, dualVal_dualMk, evalAt_apply,
          evalAt_apply, map_smul, smul_eq_mul, map_mul, MulOpposite.unop_mul]) }
    fun _ _ hp => evalAt_mem_homDeg φ hφ hφφ hp

theorem toBidual_apply (p : P) (f : dual φ hφ P) :
    dualVal φ hφ ((toBidual φ hφ hφφ P).1 p) f = (φ (dualVal φ hφ f p)).unop := rfl

/-- The map to the double dual is natural. -/
theorem toBidual_naturality (g : P ⟶ Q) :
    g ≫ toBidual φ hφ hφφ Q =
      toBidual φ hφ hφφ P ≫ dualMap φ hφ (dualMap φ hφ g) :=
  hom_ext_apply fun _ => dualVal_injective φ hφ (LinearMap.ext fun _ => rfl)

/-- A finitely generated graded projective module is its double dual. -/
theorem toBidual_bijective (hP : isFGProjective 𝒜 P) :
    Function.Bijective (toBidual φ hφ hφφ P).1 := by
  obtain ⟨hfin, hproj⟩ := hP
  obtain ⟨n, u, v, -, -, huv⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  let x (i : Fin n) : P := u fun j => if i = j then 1 else 0
  let g (i : Fin n) : dual φ hφ P :=
    dualMk φ hφ ((LinearMap.proj i).comp v) (mem_iSup_homDeg_of_finite P _)
  have hx (p : P) : ∑ i, dualVal φ hφ (g i) p • x i = p :=
    (u.pi_apply_eq_sum_univ (v p)).symm.trans (LinearMap.congr_fun huv p)
  have hg (f : dual φ hφ P) : ∑ i, (φ (dualVal φ hφ f (x i))).unop • g i = f := by
    let val : dual φ hφ P →+ P →ₗ[A] A := AddMonoidHom.mk' (dualVal φ hφ) (dualVal_add φ hφ)
    refine dualVal_injective φ hφ (LinearMap.ext fun p => ?_)
    change val (∑ i, _) p = _
    conv_rhs => rw [← hx p, map_sum]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(dualVal φ hφ f).map_smul, smul_eq_mul]
    exact (dualVal_smul_apply φ hφ _ _ p).trans (by rw [hφφ])
  constructor
  · intro p q hpq
    rw [← hx p, ← hx q]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun F => (φ (dualVal φ hφ F (g i))).unop) hpq
    simp only [toBidual_apply, hφφ] at h
    rw [h]
  · intro F
    refine ⟨∑ i, (φ (dualVal φ hφ F (g i))).unop • x i,
      dualVal_injective φ hφ (LinearMap.ext fun f => ?_)⟩
    rw [toBidual_apply, map_sum, map_sum]
    conv_rhs => rw [← hg f, map_sum]
    rw [Finset.unop_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(dualVal φ hφ f).map_smul, (dualVal φ hφ F).map_smul, smul_eq_mul, smul_eq_mul, map_mul,
      MulOpposite.unop_mul, hφφ]

/-- The isomorphism of a finitely generated graded projective module with its double dual. -/
noncomputable def bidualIso (hP : isFGProjective 𝒜 P) : P ≅ dual φ hφ (dual φ hφ P) :=
  isoOfLinearEquiv
    (LinearEquiv.ofBijective (toBidual φ hφ hφφ P).1 (toBidual_bijective φ hφ hφφ hP))
    fun n x => ⟨fun hx => (toBidual φ hφ hφφ P).2 n x hx, fun hx => by
      obtain ⟨y, hy, hyx⟩ := exists_mem_deg_of_surjective (toBidual φ hφ hφφ P)
        (toBidual_bijective φ hφ hφφ hP).2 hx
      rwa [← (toBidual_bijective φ hφ hφφ hP).1 hyx]⟩

end

end ComplementaryLemmas.GradedDual
