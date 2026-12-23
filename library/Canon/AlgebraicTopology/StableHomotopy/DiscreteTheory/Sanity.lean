import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity
import Canon.AlgebraicTopology.StableHomotopy.TrivialAction.Sanity
import Canon.AlgebraicTopology.StableHomotopy.TypeP.Sanity
import Canon.Lemmas.StableHomotopy.EquivariantFiberExact
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.SpherePinch
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for discrete invertible theories with reflection structure

The inclusion `ℤ(1) → ℂ` with complex conjugation is a period inclusion; the trivial involution,
the whole of `ℂ`, a constant map, a map with a kernel and the integers on the real axis are not.
The real exponential inclusion exists on a model of `I_{ℤ(1)}` in every isomorphism class and in
every degree, its fibre has `ℂˣ = ℂ/ℤ(1)` with conjugation in the degree below, as has the spectrum
of every exponential sequence, and the continuous theories that come from discrete ones are those
that become zero in `Σᵈ Hℂ`.
-/

noncomputable section

namespace Complex.IsPeriodInclusion

open CategoryTheory

/-- The inclusion of `ℤ(1)` in `ℂ` with complex conjugation is a period inclusion. -/
theorem periodHom_conj : Complex.IsPeriodInclusion
    (fun x : Multiplicative ℂ =>
      Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x))) Complex.periodHom :=
  ⟨MonoidHom.id _, Function.bijective_id, fun _ => rfl, Complex.periodHom_injective,
    Complex.range_periodHom⟩

variable {K M : Type*} [Group K] [Group M] {θ : M → M} {f : K →* M}

/-- On the included periods the involution is the inversion. -/
theorem apply_eq_inv (h : Complex.IsPeriodInclusion θ f) (a : K) : θ (f a) = (f a)⁻¹ := by
  obtain ⟨ι, hι, hconj, -, hr⟩ := h
  refine hι.1 (Multiplicative.toAdd.injective ?_)
  rw [hconj, map_inv, toAdd_inv]
  exact Complex.conj_eq_neg_of_exp_eq_one ((Set.ext_iff.1 hr (ι (f a))).1 ⟨a, rfl⟩)

/-- Some included period is not the identity element. -/
theorem exists_ne_one (h : Complex.IsPeriodInclusion θ f) : ∃ a, f a ≠ 1 := by
  obtain ⟨ι, -, -, -, hr⟩ := h
  obtain ⟨a, ha⟩ := (Set.ext_iff.1 hr (Multiplicative.ofAdd (2 * Real.pi * Complex.I))).2
    Complex.exp_two_pi_mul_I
  refine ⟨a, fun h1 => Complex.two_pi_I_ne_zero (Multiplicative.ofAdd.injective
    (ha.symm.trans ?_))⟩
  show ι (f a) = 1
  rw [h1, map_one]

/-- The trivial involution is not complex conjugation, under any identification with `ℂ`. -/
theorem not_id (f : K →* M) : ¬ Complex.IsPeriodInclusion (fun x : M => x) f := by
  rintro ⟨ι, hι, hconj, -, -⟩
  obtain ⟨x, hx⟩ := hι.2 (Multiplicative.ofAdd Complex.I)
  have h := hconj x
  rw [hx, toAdd_ofAdd, Complex.conj_I] at h
  exact Complex.I_ne_zero (self_eq_neg.1 h)

/-- The whole of `ℂ` is not included as the periods. -/
theorem not_monoidHomId (θ : Multiplicative ℂ → Multiplicative ℂ) :
    ¬ Complex.IsPeriodInclusion θ (MonoidHom.id (Multiplicative ℂ)) := by
  rintro ⟨ι, hι, -, -, hr⟩
  obtain ⟨x, hx⟩ := hι.2 (Multiplicative.ofAdd (Real.pi * Complex.I))
  have h : Complex.exp (Multiplicative.toAdd (Multiplicative.ofAdd (Real.pi * Complex.I))) = 1 :=
    (Set.ext_iff.1 hr _).1 ⟨x, hx⟩
  rw [toAdd_ofAdd, Complex.exp_pi_mul_I] at h
  norm_num at h

/-- The constant homomorphism is not a period inclusion. -/
theorem not_one (θ : M → M) : ¬ Complex.IsPeriodInclusion θ (1 : K →* M) := fun h => by
  obtain ⟨a, ha⟩ := h.exists_ne_one
  exact ha rfl

/-- A homomorphism with a kernel is not a period inclusion, though its image is `ℤ(1)`. -/
theorem not_comp_fst : ¬ Complex.IsPeriodInclusion
    (fun x : Multiplicative ℂ =>
      Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
    (Complex.periodHom.comp (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) := by
  rintro ⟨ι, -, -, hinj, -⟩
  exact absurd (@hinj (1, 1) (1, Multiplicative.ofAdd 1) rfl) (by decide)

/-- The integers on the real axis are fixed by conjugation, so they are not the periods. -/
theorem not_intCast : ¬ Complex.IsPeriodInclusion
    (fun x : Multiplicative ℂ =>
      Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
    (AddMonoidHom.toMultiplicative (Int.castAddHom ℂ)) := by
  intro h
  have h1 : (starRingEnd ℂ) ((1 : ℤ) : ℂ) = -((1 : ℤ) : ℂ) :=
    congrArg Multiplicative.toAdd (h.apply_eq_inv (Multiplicative.ofAdd 1))
  norm_num at h1

/-- An additive identification of `ℂ × ℂ`, with the involution `(a, b) ↦ (a, -b)`, with `ℂ` and
complex conjugation, that is the identity on the periods in the second factor. -/
theorem exists_split : ∃ e : ℂ × ℂ ≃+ ℂ,
    (∀ a b, e (a, -b) = (starRingEnd ℂ) (e (a, b))) ∧
      ∀ z, Complex.exp z = 1 → e (0, z) = z := by
  let L : ℂ ≃+ ℝ := (LinearEquiv.ofRankEq (R := ℚ) ℂ ℝ
    (Complex.rank_rat_complex.trans Real.rank_rat_real.symm)).toAddEquiv
  have hL : L (2 * Real.pi * Complex.I) ≠ 0 := fun h =>
    Complex.two_pi_I_ne_zero (L.injective (h.trans (map_zero L).symm))
  let r : ℝ := 2 * Real.pi / L (2 * Real.pi * Complex.I)
  have hr : r ≠ 0 := div_ne_zero (by positivity) hL
  refine ⟨{ toFun := fun p => ⟨L p.1, r * L p.2⟩
            invFun := fun z => (L.symm z.re, L.symm (r⁻¹ * z.im))
            left_inv := fun p => by simp [hr]
            right_inv := fun z => Complex.ext (by simp) (by simp [hr])
            map_add' := fun p q => Complex.ext (by simp) (by simp [mul_add]) },
    fun a b => Complex.ext (by simp) (by simp), fun z hz => ?_⟩
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hz
  have hn : L ((n : ℂ) * (2 * Real.pi * Complex.I)) = n * L (2 * Real.pi * Complex.I) := by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  refine Complex.ext (by simp) ?_
  show r * L ((n : ℂ) * (2 * Real.pi * Complex.I)) = _
  rw [hn]
  simp only [r, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

end Complex.IsPeriodInclusion

namespace GSpectrum

open CategoryTheory

section Fiber

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : GSpectrum.{0} G} (f : X ⟶ Y)

/-- The underlying spectrum of the equivariant homotopy fibre is the homotopy fibre. -/
theorem fiber_toSequentialSpectrum :
    (fiber f).toSequentialSpectrum = SequentialSpectrum.fiber f.hom := rfl

/-- A group element moves the point and each value of the path of a point of the fibre. -/
theorem fiber_act_apply (n : ℕ) (g : G) (q : (SequentialSpectrum.fiber f.hom).space n)
    (r : unitInterval) :
    ((show (SequentialSpectrum.fiber f.hom).space n from (fiber f).act n g q).1.1 =
        X.act n g q.1.1) ∧
      (show (SequentialSpectrum.fiber f.hom).space n from (fiber f).act n g q).1.2 r =
        Y.act n g (q.1.2 r) := ⟨rfl, rfl⟩

/-- The projection of the fibre is the projection of the underlying fibre. -/
theorem fiberProjection_hom : (fiberProjection f).hom = SequentialSpectrum.fiberProj f.hom := rfl

/-- A group element acts on the fibre by the map of fibres that its actions induce. -/
theorem fiber_actMap (g : G) : (fiber f).actMap g = f.fiberAct g :=
  SequentialSpectrum.hom_ext fun _ _ => rfl

/-- The connecting homomorphism commutes with the action of the group. -/
theorem homotopyGroupMap_fiber_actMap_fiberBoundary (g : G) (k : ℤ)
    (w : Y.toSequentialSpectrum.homotopyGroup (k + 1)) :
    SequentialSpectrum.Hom.homotopyGroupMap ((fiber f).actMap g) k
        (SequentialSpectrum.fiberBoundary f.hom k w) =
      SequentialSpectrum.fiberBoundary f.hom k
        (SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap g) (k + 1) w) := by
  rw [fiber_actMap]
  exact SequentialSpectrum.homotopyGroupMap_fiberMap_fiberBoundary k _ _ _ w

end Fiber

/-- The twist by `γ` of a spectrum with the trivial involution has its homotopy groups. -/
theorem bijective_homotopyGroupMap_loopUnit_gammaTwist (K : SequentialSpectrum.{0}) (k : ℤ) :
    Function.Bijective (SequentialSpectrum.Hom.homotopyGroupMap
      (Y := (gammaTwist ((trivial ℤˣ).obj K)).toSequentialSpectrum) K.loopUnit k) :=
  K.weakEquivalences_loopUnit k

namespace IsRealExponentialInclusion

variable {J : SequentialSpectrum.{0}} {d : ℕ} {C : GSpectrum.{0} ℤˣ}
  {i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C}

/-- The inclusion of periods passes along the iterated suspension: on a model `fiber f` of
`I_{ℤ(1)}`, its projection to `Hℂ` suspends to a map that is in degree `d` the inclusion of
`ℤ(1)`, into a spectrum with homotopy in that degree alone. -/
theorem exists_suspended_periods {J H : SequentialSpectrum.{0}} (p : J ⟶ H)
    (θ : H.homotopyGroup 0 →* Multiplicative ℂ) (hθ : Function.Bijective θ)
    (hH : ∀ k : ℤ, k ≠ 0 → Subsingleton (H.homotopyGroup k))
    (hinj : Function.Injective (θ.comp (p.homotopyGroupMap 0)))
    (hr : Set.range (θ.comp (p.homotopyGroupMap 0)) =
      {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) (d : ℕ) :
    ∃ (q : SequentialSpectrum.suspension^[d] J ⟶ SequentialSpectrum.suspension^[d] H)
      (θ' : (SequentialSpectrum.suspension^[d] H).homotopyGroup d →* Multiplicative ℂ),
      Function.Bijective θ' ∧
        (∀ k : ℤ, k ≠ d → Subsingleton ((SequentialSpectrum.suspension^[d] H).homotopyGroup k)) ∧
        Function.Injective (θ'.comp (q.homotopyGroupMap d)) ∧
        Set.range (θ'.comp (q.homotopyGroupMap d)) =
          {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} := by
  induction d with
  | zero => exact ⟨p, θ, hθ, hH, hinj, hr⟩
  | succ d ih =>
    obtain ⟨q, θ', hθ', hH', hinj', hr'⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
    generalize SequentialSpectrum.suspension^[d] J = J' at q hinj' hr' ⊢
    generalize SequentialSpectrum.suspension^[d] H = H' at q θ' hθ' hH' hinj' hr' ⊢
    let e := H'.suspensionHomotopyGroupEquiv d
    let c := J'.suspensionHomotopyGroupEquiv d
    have key : (θ'.comp e.symm.toMonoidHom).comp
        ((SequentialSpectrum.suspensionMap q).homotopyGroupMap (d + 1)) =
        (θ'.comp (q.homotopyGroupMap d)).comp c.symm.toMonoidHom := by
      refine MonoidHom.ext fun x => ?_
      obtain ⟨y, rfl⟩ := c.surjective x
      show θ' (e.symm _) = θ' (q.homotopyGroupMap d (c.symm (c y)))
      rw [c.symm_apply_apply]
      refine congrArg θ' ?_
      rw [SequentialSpectrum.Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv]
      exact e.symm_apply_apply _
    refine ⟨SequentialSpectrum.suspensionMap q, θ'.comp e.symm.toMonoidHom,
      hθ'.comp e.symm.bijective, fun k hk => ?_, ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by ring⟩
      have := hH' j (fun h => hk (by rw [h]))
      exact (H'.suspensionHomotopyGroupEquiv j).symm.toEquiv.subsingleton
    · rw [key]
      exact hinj'.comp c.symm.injective
    · rw [key, ← hr']
      exact c.symm.surjective.range_comp ⇑(θ'.comp (q.homotopyGroupMap d))

/-- Real exponential inclusions exist: every isomorphism class of `I_{ℤ(1)}` has a model that
carries one in every degree, with target the product of `Σᵈ Hℂ` with the trivial involution and
of its twist by `γ`, whose homotopy is `ℂ = ℝ ⊕ √-1 ℝ`. -/
theorem exists_model {J₀ : SequentialSpectrum.{0}} (hJ₀ : J₀.IsAndersonDual 0) (d : ℕ) :
    ∃ J : SequentialSpectrum.{0},
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj J₀ ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧
      ∃ (C : GSpectrum.{0} ℤˣ)
        (i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C),
        IsRealExponentialInclusion J d i := by
  obtain ⟨H, I, θ, ε, f, hH, hR, hI, hf, hiso⟩ := hJ₀
  refine ⟨SequentialSpectrum.fiber f, hiso, ?_⟩
  obtain ⟨q, θ', hθ', hH', hinj, hr⟩ := exists_suspended_periods (SequentialSpectrum.fiberProj f)
    θ hH.1 hH.2 (SequentialSpectrum.injective_comp_fiberProj f hH hI)
    (Set.ext fun a => ⟨by rintro ⟨z, rfl⟩; exact SequentialSpectrum.exp_comp_fiberProj f hf z,
      fun ha => SequentialSpectrum.exists_comp_fiberProj_eq f hH hI hf
        (Multiplicative.toAdd a) ha⟩) d
  let H' := SequentialSpectrum.suspension^[d] H
  let A : GSpectrum.{0} ℤˣ := (trivial ℤˣ).obj H'
  let B : GSpectrum.{0} ℤˣ := gammaTwist A
  let b : gammaTwist ((trivial ℤˣ).obj
      (SequentialSpectrum.suspension^[d] (SequentialSpectrum.fiber f))) ⟶ B :=
    signLoopMap (suspensionMap ((trivial ℤˣ).map q))
  let eB : H'.homotopyGroup d ≃* B.toSequentialSpectrum.homotopyGroup d :=
    MulEquiv.ofBijective _ (bijective_homotopyGroupMap_loopUnit_gammaTwist H' d)
  let φ : B.toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ :=
    θ'.comp eB.symm.toMonoidHom
  let pfst := SequentialSpectrum.prodFst A.toSequentialSpectrum B.toSequentialSpectrum
  let psnd := SequentialSpectrum.prodSnd A.toSequentialSpectrum B.toSequentialSpectrum
  obtain ⟨e, heconj, heper⟩ := Complex.IsPeriodInclusion.exists_split
  let π₁ : (prod A B).toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ :=
    MonoidHom.comp θ' (pfst.homotopyGroupMap d)
  let π₂ : (prod A B).toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ :=
    φ.comp (psnd.homotopyGroupMap d)
  let ι : (prod A B).toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ :=
    { toFun := fun z =>
        Multiplicative.ofAdd (e (Multiplicative.toAdd (π₁ z), Multiplicative.toAdd (π₂ z)))
      map_one' := by
        rw [π₁.map_one, π₂.map_one, toAdd_one, ← Prod.zero_eq_mk, map_zero, ofAdd_zero]
      map_mul' := fun z w => by
        rw [π₁.map_mul, π₂.map_mul, toAdd_mul, toAdd_mul, ← Prod.mk_add_mk, map_add, ofAdd_add] }
  refine ⟨prod A B, prodLift 0 b, SequentialSpectrum.isAndersonDual_fiber f hH hR hI hf,
    fun k hk => ?_, ι, ⟨fun z w h => ?_, fun ζ => ?_⟩, fun z => ?_, ?_⟩
  · have hA : Subsingleton (A.toSequentialSpectrum.homotopyGroup k) := hH' k hk
    have : Subsingleton (H'.homotopyGroup k) := hH' k hk
    have hB : Subsingleton (B.toSequentialSpectrum.homotopyGroup k) :=
      (Equiv.ofBijective _ (bijective_homotopyGroupMap_loopUnit_gammaTwist H' k)).symm.subsingleton
    exact ⟨fun z w => SequentialSpectrum.homotopyGroupMap_prod_injective k
      (hA.elim _ _) (hB.elim _ _)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (e.injective (Multiplicative.ofAdd.injective h))
    exact SequentialSpectrum.homotopyGroupMap_prod_injective _
      (hθ'.1 (Multiplicative.toAdd.injective h₁))
      ((hθ'.comp eB.symm.bijective).1 (Multiplicative.toAdd.injective h₂))
  · obtain ⟨u, hu⟩ : ∃ u : A.toSequentialSpectrum.homotopyGroup d,
        θ' u = Multiplicative.ofAdd (e.symm (Multiplicative.toAdd ζ)).1 := hθ'.2 _
    obtain ⟨v, hv⟩ := (hθ'.comp eB.symm.bijective).2
      (Multiplicative.ofAdd (e.symm (Multiplicative.toAdd ζ)).2)
    let jA : A.toSequentialSpectrum ⟶ SequentialSpectrum.prod A.toSequentialSpectrum
        B.toSequentialSpectrum := SequentialSpectrum.prodLift (𝟙 _) 0
    let jB : B.toSequentialSpectrum ⟶ SequentialSpectrum.prod A.toSequentialSpectrum
        B.toSequentialSpectrum := SequentialSpectrum.prodLift 0 (𝟙 _)
    refine ⟨jA.homotopyGroupMap d u * jB.homotopyGroupMap d v, ?_⟩
    have h₁ : pfst.homotopyGroupMap d (jA.homotopyGroupMap d u * jB.homotopyGroupMap d v) = u := by
      rw [map_mul, ← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.prodLift_fst,
        SequentialSpectrum.prodLift_fst, SequentialSpectrum.Hom.homotopyGroupMap_id,
        SequentialSpectrum.homotopyGroupMap_zero_apply, mul_one]
    have h₂ : psnd.homotopyGroupMap d (jA.homotopyGroupMap d u * jB.homotopyGroupMap d v) = v := by
      rw [map_mul, ← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.prodLift_snd,
        SequentialSpectrum.prodLift_snd, SequentialSpectrum.Hom.homotopyGroupMap_id,
        SequentialSpectrum.homotopyGroupMap_zero_apply, one_mul]
    show Multiplicative.ofAdd (e (Multiplicative.toAdd (π₁ _), Multiplicative.toAdd (π₂ _))) = ζ
    have e₁ : π₁ (jA.homotopyGroupMap d u * jB.homotopyGroupMap d v) = _ :=
      (congrArg θ' h₁).trans hu
    have e₂ : π₂ (jA.homotopyGroupMap d u * jB.homotopyGroupMap d v) = _ :=
      (congrArg φ h₂).trans hv
    rw [e₁, e₂]
    exact congrArg Multiplicative.ofAdd (e.apply_symm_apply (Multiplicative.toAdd ζ))
  · have h₁ : pfst.homotopyGroupMap d
        (SequentialSpectrum.Hom.homotopyGroupMap ((prod A B).actMap (-1)) d z) =
        pfst.homotopyGroupMap d z := by
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      rfl
    have h₂ : psnd.homotopyGroupMap d
        (SequentialSpectrum.Hom.homotopyGroupMap ((prod A B).actMap (-1)) d z) =
        (psnd.homotopyGroupMap d z)⁻¹ := by
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      refine Eq.trans ?_ (homotopyGroupMap_actHom_gammaTwist_trivial H' d
        (psnd.homotopyGroupMap d z))
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      rfl
    have e₁ : π₁ (SequentialSpectrum.Hom.homotopyGroupMap ((prod A B).actMap (-1)) d z) = π₁ z :=
      congrArg θ' h₁
    have e₂ : π₂ (SequentialSpectrum.Hom.homotopyGroupMap ((prod A B).actMap (-1)) d z) =
        (π₂ z)⁻¹ :=
      (congrArg φ h₂).trans (φ.map_inv _)
    show e _ = (starRingEnd ℂ) (e _)
    rw [e₁, e₂, toAdd_inv, heconj]
  · let lu : SequentialSpectrum.suspension^[d] (SequentialSpectrum.fiber f) ⟶
        (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d]
          (SequentialSpectrum.fiber f)))).toSequentialSpectrum :=
      (SequentialSpectrum.suspension^[d] (SequentialSpectrum.fiber f)).loopUnit
    let m := (prodLift (0 : _ ⟶ A) b).hom
    have key : ∀ x, ι (m.homotopyGroupMap d (lu.homotopyGroupMap d x)) =
        (θ'.comp (q.homotopyGroupMap d)) x := by
      intro x
      have h₂ : π₂ (m.homotopyGroupMap d (lu.homotopyGroupMap d x)) =
          (θ'.comp (q.homotopyGroupMap d)) x := by
        refine (congrArg φ (?_ : psnd.homotopyGroupMap d (m.homotopyGroupMap d
          (lu.homotopyGroupMap d x)) = eB (q.homotopyGroupMap d x))).trans
            (congrArg θ' (eB.symm_apply_apply (q.homotopyGroupMap d x)))
        refine ((congrArg _ (SequentialSpectrum.Hom.homotopyGroupMap_comp lu m _ x).symm).trans
          (SequentialSpectrum.Hom.homotopyGroupMap_comp (lu ≫ m) psnd _ x).symm).trans ?_
        exact SequentialSpectrum.Hom.homotopyGroupMap_comp q H'.loopUnit _ x
      have h₁ : π₁ (m.homotopyGroupMap d (lu.homotopyGroupMap d x)) = 1 :=
        (congrArg θ' (((congrArg _
          (SequentialSpectrum.Hom.homotopyGroupMap_comp lu m _ x).symm).trans
            (SequentialSpectrum.Hom.homotopyGroupMap_comp (lu ≫ m) pfst _ x).symm).trans
              (SequentialSpectrum.homotopyGroupMap_zero_apply (d : ℤ) x))).trans θ'.map_one
      show Multiplicative.ofAdd (e (Multiplicative.toAdd (π₁ _), Multiplicative.toAdd (π₂ _))) = _
      rw [h₁, h₂, toAdd_one, heper _ ((Set.ext_iff.1 hr _).1 ⟨x, rfl⟩)]
      rfl
    have hu : Function.Bijective (lu.homotopyGroupMap d) :=
      bijective_homotopyGroupMap_loopUnit_gammaTwist _ (d : ℤ)
    refine ⟨fun a a' h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hu.2 a
      obtain ⟨x', rfl⟩ := hu.2 a'
      exact congrArg _ (hinj ((key x).symm.trans ((congrArg ι h).trans (key x'))))
    · rw [← hr]
      exact (hu.2.range_comp _).symm.trans (congrArg Set.range (funext key))

/-- The reflection of the source inverts its homotopy: `γ` is a nontrivial real structure. -/
theorem source_actMap_eq_inv (k : ℤ)
    (z : (gammaTwist ((trivial ℤˣ).obj
      (SequentialSpectrum.suspension^[d] J))).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap
      ((gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J))).actMap (-1)) k z =
      z⁻¹ :=
  homotopyGroupMap_actHom_gammaTwist_trivial _ k z

/-- The inclusion is injective in degree `d`. -/
theorem injective (h : IsRealExponentialInclusion J d i) :
    Function.Injective (SequentialSpectrum.Hom.homotopyGroupMap i.hom (d : ℤ)) := by
  obtain ⟨-, -, -, -, -, hinj, -⟩ := h
  exact hinj

/-- The inclusion is not zero in degree `d`. -/
theorem exists_ne_one (h : IsRealExponentialInclusion J d i) :
    ∃ z, SequentialSpectrum.Hom.homotopyGroupMap i.hom (d : ℤ) z ≠ 1 :=
  h.2.2.exists_ne_one

/-- The zero map is no real exponential inclusion. -/
theorem not_zero (C : GSpectrum.{0} ℤˣ) : ¬ IsRealExponentialInclusion J d
    (0 : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C) := fun h => by
  obtain ⟨z, hz⟩ := h.exists_ne_one
  exact hz (SequentialSpectrum.homotopyGroupMap_zero_apply (d : ℤ) z)

/-- The identity is no real exponential inclusion: `π i` would have to be a period. -/
theorem not_id : ¬ IsRealExponentialInclusion J d
    (𝟙 (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))) := by
  rintro ⟨-, -, ι, hι, -, -, hr⟩
  obtain ⟨x, hx⟩ := hι.2 (Multiplicative.ofAdd (Real.pi * Complex.I))
  have h : Complex.exp (Multiplicative.toAdd (Multiplicative.ofAdd (Real.pi * Complex.I))) = 1 :=
    (Set.ext_iff.1 hr _).1 ⟨x, (congrArg ι (SequentialSpectrum.Hom.homotopyGroupMap_id _ _)).trans hx⟩
  rw [toAdd_ofAdd, Complex.exp_pi_mul_I] at h
  norm_num at h

/-- The fibre has no homotopy in degree `d`. -/
theorem subsingleton_fiber (h : IsRealExponentialInclusion J d i) :
    Subsingleton ((fiber i).toSequentialSpectrum.homotopyGroup d) := by
  refine ⟨fun a b => ?_⟩
  have hp := SequentialSpectrum.injective_homotopyGroupMap_fiberProj i.hom (d : ℤ)
    (h.2.1 _ (by omega))
  exact hp (h.injective ((SequentialSpectrum.homotopyGroupMap_fiberProj_comp i.hom _ a).trans
    (SequentialSpectrum.homotopyGroupMap_fiberProj_comp i.hom _ b).symm))

/-- The next map of the sequence is the exponential: the connecting homomorphism
`ℂ → π_{d-1} (fiber i)` is onto, its kernel is `ℤ(1)`, and it carries the conjugation of `ℂ` to
the reflection of the fibre. So the fibre has `ℂˣ` with complex conjugation in degree `d - 1`. -/
theorem fiber_units {k : ℕ} {C : GSpectrum.{0} ℤˣ}
    {i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[k + 1] J)) ⟶ C}
    (h : IsRealExponentialInclusion J (k + 1) i) :
    ∃ ι : C.toSequentialSpectrum.homotopyGroup ((k : ℤ) + 1) →* Multiplicative ℂ,
      Function.Bijective ι ∧
      Function.Surjective (SequentialSpectrum.fiberBoundary i.hom (k : ℤ)) ∧
      (∀ w, SequentialSpectrum.fiberBoundary i.hom (k : ℤ) w = 1 ↔
        Complex.exp (Multiplicative.toAdd (ι w)) = 1) ∧
      ∀ w w', Multiplicative.toAdd (ι w') = (starRingEnd ℂ) (Multiplicative.toAdd (ι w)) →
        SequentialSpectrum.Hom.homotopyGroupMap ((fiber i).actMap (-1)) (k : ℤ)
            (SequentialSpectrum.fiberBoundary i.hom (k : ℤ) w) =
          SequentialSpectrum.fiberBoundary i.hom (k : ℤ) w' := by
  have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
  obtain ⟨hJ, -, hP⟩ := h
  rw [hk] at hP
  obtain ⟨ι, hι, hconj, -, hr⟩ := hP
  have hs : Subsingleton ((gammaTwist ((trivial ℤˣ).obj
      (SequentialSpectrum.suspension^[k + 1] J))).toSequentialSpectrum.homotopyGroup (k : ℤ)) := by
    have h0 := (hJ.iterate_suspension (k + 1)).subsingleton_homotopyGroup_sub_one
    rw [show (0 : ℤ) + ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at h0
    exact (Equiv.ofBijective _ (bijective_homotopyGroupMap_loopUnit_gammaTwist
      (SequentialSpectrum.suspension^[k + 1] J) (k : ℤ))).symm.subsingleton
  refine ⟨ι, hι, fun z => SequentialSpectrum.exists_fiberBoundary_eq i.hom _ z (hs.elim _ _),
    fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun w w' hw => ?_⟩
  · obtain ⟨v, rfl⟩ := SequentialSpectrum.exists_homotopyGroupMap_eq_of_fiberBoundary i.hom _ w hw
    exact (Set.ext_iff.1 hr _).1 ⟨v, rfl⟩
  · obtain ⟨v, hv⟩ := (Set.ext_iff.1 hr _).2 hw
    rw [← hι.1 hv]
    exact SequentialSpectrum.fiberBoundary_homotopyGroupMap i.hom _ v
  · rw [homotopyGroupMap_fiber_actMap_fiberBoundary]
    refine congrArg _ (hι.1 (Multiplicative.toAdd.injective ?_))
    rw [hconj, hw]

end IsRealExponentialInclusion

section Classes

variable (X : GSpectrum.{0} ℤˣ) {Y C : GSpectrum.{0} ℤˣ} (i : Y ⟶ C)

/-- The classes that lift to the fibre are exactly those that become zero after composition with
the map. -/
theorem range_comp_fiberProjection :
    Set.range (fun F : BorelHomotopyClasses X (fiber i) =>
        F ≫ (toBorelHomotopyCategory ℤˣ).map (fiberProjection i)) =
      {F | F ≫ (toBorelHomotopyCategory ℤˣ).map i = 0} :=
  Set.ext fun F => exists_comp_fiberProjection_eq_iff i F

/-- For the zero map every class lifts to the fibre. -/
theorem surjective_comp_fiberProjection_zero :
    Function.Surjective fun F : BorelHomotopyClasses X (fiber (0 : Y ⟶ C)) =>
      F ≫ (toBorelHomotopyCategory ℤˣ).map (fiberProjection (0 : Y ⟶ C)) := fun F => by
  have h := range_comp_fiberProjection X (0 : Y ⟶ C)
  exact (Set.ext_iff.1 h F).2 (by rw [Set.mem_ofPred_eq, Functor.map_zero, Limits.comp_zero])

end Classes

namespace RealExponentialSequence

variable {J : SequentialSpectrum.{0}} {d : ℕ} (E : RealExponentialSequence J d)

/-- The homotopy fibre of a real exponential inclusion with its projection is such a sequence. -/
def ofInclusion {C : GSpectrum.{0} ℤˣ}
    {i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C}
    (h : IsRealExponentialInclusion J d i) : RealExponentialSequence J d where
  unitsDual := fiber i
  toContinuous := (toBorelHomotopyCategory ℤˣ).map (fiberProjection i)
  realComplex := C
  inclusion := i
  isRealExponentialInclusion := h
  exists_iso_fiber := ⟨Iso.refl _, (Category.id_comp _).symm⟩

/-- Sequences exist on some model in every isomorphism class of `I_{ℤ(1)}`. -/
theorem exists_model {J₀ : SequentialSpectrum.{0}} (hJ₀ : J₀.IsAndersonDual 0) (d : ℕ) :
    ∃ J : SequentialSpectrum.{0},
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj J₀ ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧
      Nonempty (RealExponentialSequence J d) := by
  obtain ⟨J, hJ, C, i, hi⟩ := IsRealExponentialInclusion.exists_model hJ₀ d
  exact ⟨J, hJ, ⟨ofInclusion hi⟩⟩

/-- In degree `0` the sequence is (6.35) rotated by one step: it exists on a model of every
`I_{ℤ(1)}`, its middle map starts at `I_{ℤ(1)}^γ` with no suspension, its end has homotopy only in degree `0`, and
there the map is the inclusion of the periods with complex conjugation. -/
theorem degree_zero {J₀ : SequentialSpectrum.{0}} (hJ₀ : J₀.IsAndersonDual 0) :
    ∃ J : SequentialSpectrum.{0},
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj J₀ ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧
      Nonempty (RealExponentialSequence J 0) ∧
      ∀ E : RealExponentialSequence J 0,
        ∃ i : gammaTwist ((trivial ℤˣ).obj J) ⟶ E.realComplex,
          (∀ k : ℤ, k ≠ 0 → Subsingleton (E.realComplex.toSequentialSpectrum.homotopyGroup k)) ∧
            Complex.IsPeriodInclusion
              (SequentialSpectrum.Hom.homotopyGroupMap (E.realComplex.actMap (-1)) (0 : ℤ))
              (SequentialSpectrum.Hom.homotopyGroupMap i.hom (0 : ℤ)) := by
  obtain ⟨J, hJ, hE⟩ := exists_model hJ₀ 0
  exact ⟨J, hJ, hE, fun E => ⟨E.inclusion,
    fun k hk => E.isRealExponentialInclusion.2.1 k (by simpa using hk),
    E.isRealExponentialInclusion.2.2⟩⟩

/-- A spectrum that is not `I_{ℤ(1)}` has no exponential sequence: the point has none. -/
theorem isEmpty_point : IsEmpty (RealExponentialSequence SequentialSpectrum.point.{0} d) :=
  ⟨fun E => by
    obtain ⟨C, i, hi, -⟩ := E.exists_inclusion
    exact SequentialSpectrum.not_isAndersonDual_point 0 hi.1⟩

/-- Only a spectrum `I_{ℤ(1)}` has an exponential sequence, so there is none on a spectrum with
homotopy above degree `0`. -/
theorem subsingleton_homotopyGroup_of_pos (E : RealExponentialSequence J d) {k : ℤ} (hk : 0 < k) :
    Subsingleton (J.homotopyGroup k) :=
  E.isRealExponentialInclusion.1.subsingleton_homotopyGroup_of_lt k hk

/-- The spectrum `Σᵈ⁻¹ I_{ℂˣ}` has no homotopy in degree `d`. -/
theorem subsingleton :
    Subsingleton ((SequentialSpectrum.hoHomotopyGroup (d : ℤ)).obj
      ((GSpectrumTrivialSanity.hoForget ℤˣ).obj
        ((toBorelHomotopyCategory ℤˣ).obj E.unitsDual))) := by
  obtain ⟨C, i, hi, e, -⟩ := E.exists_inclusion
  have : Subsingleton ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
      SequentialSpectrum.hoHomotopyGroup (d : ℤ)).obj
        ((toBorelHomotopyCategory ℤˣ).obj (fiber i))) := hi.subsingleton_fiber
  exact ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
    SequentialSpectrum.hoHomotopyGroup (d : ℤ)).mapIso e).toEquiv.subsingleton

/-- The spectrum of the sequence is not `Σᵈ I_{ℤ(1)}^γ` itself. -/
theorem isEmpty_iso : IsEmpty ((toBorelHomotopyCategory ℤˣ).obj E.unitsDual ≅
    (toBorelHomotopyCategory ℤˣ).obj
      (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))) := by
  refine ⟨fun e => ?_⟩
  have hs := E.subsingleton
  have h1 : Subsingleton ((gammaTwist ((trivial ℤˣ).obj
      (SequentialSpectrum.suspension^[d] J))).toSequentialSpectrum.homotopyGroup d) :=
    ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
      SequentialSpectrum.hoHomotopyGroup (d : ℤ)).mapIso e).symm.toEquiv.subsingleton
  obtain ⟨C, i, hi, -⟩ := E.exists_inclusion
  obtain ⟨z, hz⟩ := hi.exists_ne_one
  exact hz ((congrArg _ (h1.elim z 1)).trans (map_one _))

/-- The continuous classes in the image are the kernel of composition with the inclusion. -/
theorem exists_range_eq (X : GSpectrum.{0} ℤˣ) :
    ∃ (C : GSpectrum.{0} ℤˣ)
      (i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C),
      IsRealExponentialInclusion J d i ∧
        Set.range (fun F : BorelHomotopyClasses X E.unitsDual => F ≫ E.toContinuous) =
          {F | F ≫ (toBorelHomotopyCategory ℤˣ).map i = 0} := by
  obtain ⟨C, i, hi, e, he⟩ := E.exists_inclusion
  refine ⟨C, i, hi, (Set.ext fun G => ⟨?_, ?_⟩).trans (range_comp_fiberProjection X i)⟩
  · rintro ⟨F, rfl⟩
    exact ⟨F ≫ e.hom, (Category.assoc _ _ _).trans (congrArg (F ≫ ·) he.symm)⟩
  · rintro ⟨F, rfl⟩
    exact ⟨F ≫ e.inv, (congrArg ((F ≫ e.inv) ≫ ·) he).trans
      ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (e.inv_hom_id_assoc _)))⟩

/-- The tautological class on `Σᵈ I_{ℤ(1)}^γ` does not come from a discrete one. -/
theorem id_notMem_range :
    𝟙 ((toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj
      (SequentialSpectrum.suspension^[d] J)))) ∉
      Set.range (fun F : BorelHomotopyClasses _ E.unitsDual => F ≫ E.toContinuous) := by
  obtain ⟨C, i, hi, hr⟩ := E.exists_range_eq
    (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))
  rw [hr]
  intro h0
  rw [Set.mem_ofPred_eq, Category.id_comp] at h0
  obtain ⟨z, hz⟩ := hi.exists_ne_one
  refine hz ?_
  let F := GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup (d : ℤ)
  have e : F.map ((toBorelHomotopyCategory ℤˣ).map i) =
      F.map ((toBorelHomotopyCategory ℤˣ).map (0 : gammaTwist ((trivial ℤˣ).obj
        (SequentialSpectrum.suspension^[d] J)) ⟶ C)) :=
    congrArg F.map (h0.trans ((toBorelHomotopyCategory ℤˣ).map_zero _ _).symm)
  exact (ConcreteCategory.congr_hom e z).trans
    (SequentialSpectrum.homotopyGroupMap_zero_apply (d : ℤ) z)

/-- The reflections induce a natural transformation of the homotopy groups on `ho Sh_{ℤ/2}`. -/
theorem exists_natTrans_actMap (k : ℤ) :
    ∃ τ : GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup k ⟶
        GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup k,
      ∀ (X : GSpectrum.{0} ℤˣ) (z : X.toSequentialSpectrum.homotopyGroup k),
        τ.app ((toBorelHomotopyCategory ℤˣ).obj X) z =
          SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) k z := by
  let F := GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup k
  let σ : toBorelHomotopyCategory ℤˣ ⋙ F ⟶ toBorelHomotopyCategory ℤˣ ⋙ F :=
    { app := fun X => ↾(fun z : X.toSequentialSpectrum.homotopyGroup k =>
        SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) k z)
      naturality := fun X Y f => by
        have h : f.hom ≫ Y.actMap (-1) = X.actMap (-1) ≫ f.hom :=
          SequentialSpectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
            (f.hom_act n (-1) x).symm)
        ext z
        exact (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k z).symm.trans
          ((congrArg (fun g => SequentialSpectrum.Hom.homotopyGroupMap g k z) h).trans
            (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k z)) }
  refine ⟨Localization.Construction.natTransExtension σ, fun X z => ?_⟩
  exact ConcreteCategory.congr_hom
    (congr_app (Localization.Construction.whiskerLeft_natTransExtension σ) X) z

/-- The homotopy of `Σᵈ⁻¹ I_{ℂˣ}` in degree `d - 1` is `ℂ / ℤ(1) = ℂˣ`, and the reflection `ν'₀`
acts on it as complex conjugation. -/
theorem exists_units {J : SequentialSpectrum.{0}} {k : ℕ}
    (E : RealExponentialSequence J (k + 1)) :
    ∃ f : ℂ → E.unitsDual.toSequentialSpectrum.homotopyGroup (k : ℤ),
      Function.Surjective f ∧ (∀ a b, f a = f b ↔ Complex.exp a = Complex.exp b) ∧
      ∀ a, SequentialSpectrum.Hom.homotopyGroupMap (E.unitsDual.actMap (-1)) (k : ℤ) (f a) =
        f ((starRingEnd ℂ) a) := by
  obtain ⟨C, i, hi, e, -⟩ := E.exists_inclusion
  obtain ⟨ι, hι, hs, hker, hact⟩ := hi.fiber_units
  obtain ⟨τ, hτ⟩ := exists_natTrans_actMap (k : ℤ)
  let F := GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroup (k : ℤ)
  let Φ := (F.mapIso e.symm).toEquiv
  let inv := (Equiv.ofBijective ι hι).symm
  have hinv : ∀ a, Multiplicative.toAdd (ι (inv (Multiplicative.ofAdd a))) = a := fun a =>
    congrArg Multiplicative.toAdd ((Equiv.ofBijective ι hι).apply_symm_apply _)
  refine ⟨fun a => Φ (SequentialSpectrum.fiberBoundary i.hom (k : ℤ)
    (inv (Multiplicative.ofAdd a))), ?_, fun a b => ?_, fun a => ?_⟩
  · intro z
    obtain ⟨w, hw⟩ := hs (Φ.symm z)
    refine ⟨Multiplicative.toAdd (ι w), ?_⟩
    have h : inv (Multiplicative.ofAdd (Multiplicative.toAdd (ι w))) = w :=
      (Equiv.ofBijective ι hι).symm_apply_apply w
    exact (congrArg (fun v => Φ (SequentialSpectrum.fiberBoundary i.hom (k : ℤ) v)) h).trans
      ((congrArg Φ hw).trans (Φ.apply_symm_apply z))
  · refine Φ.injective.eq_iff.trans ?_
    show SequentialSpectrum.fiberBoundary i.hom (k : ℤ) (inv (Multiplicative.ofAdd a)) =
      SequentialSpectrum.fiberBoundary i.hom (k : ℤ) (inv (Multiplicative.ofAdd b)) ↔ _
    rw [← div_eq_one, ← map_div, hker, map_div, toAdd_div, hinv, hinv, Complex.exp_sub,
      div_eq_one_iff_eq (Complex.exp_ne_zero b)]
  · refine Eq.trans ?_ (congrArg Φ (hact (inv (Multiplicative.ofAdd a))
      (inv (Multiplicative.ofAdd ((starRingEnd ℂ) a))) (by rw [hinv, hinv])))
    exact (hτ _ _).symm.trans ((ConcreteCategory.congr_hom (τ.naturality e.inv) _).trans
      (congrArg Φ (hτ _ _)))

end RealExponentialSequence

end GSpectrum

end

namespace GSpectrum.RealExponentialSequence

open CategoryTheory

/-- A spectrum which is not `I_{ℤ(1)}` has no exponential sequence, and the two halves of such a
sequence are those of the source: the periods with complex conjugation are an inclusion of `ℤ(1)`,
a map with a kernel or with too small an image is none, and the fibre of the zero map lifts every
class to its source. -/
theorem periods_and_fibre :
    (∀ d : ℕ, IsEmpty (GSpectrum.RealExponentialSequence SequentialSpectrum.point.{0} d)) ∧
      Complex.IsPeriodInclusion
        (fun x : Multiplicative ℂ =>
          Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x))) Complex.periodHom ∧
      (¬ Complex.IsPeriodInclusion
        (fun x : Multiplicative ℂ =>
          Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
        (Complex.periodHom.comp (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))) ∧
      (∀ {K M : Type} [Group K] [Group M] (θ : M → M),
        ¬ Complex.IsPeriodInclusion θ (1 : K →* M)) ∧
      ∀ (X : GSpectrum.{0} ℤˣ) {Y C : GSpectrum.{0} ℤˣ},
        Function.Surjective fun F :
            GSpectrum.BorelHomotopyClasses X (GSpectrum.fiber (0 : Y ⟶ C)) =>
          F ≫ (GSpectrum.toBorelHomotopyCategory ℤˣ).map (GSpectrum.fiberProjection (0 : Y ⟶ C)) :=
  ⟨fun _ => GSpectrum.RealExponentialSequence.isEmpty_point,
    Complex.IsPeriodInclusion.periodHom_conj, Complex.IsPeriodInclusion.not_comp_fst,
    fun θ => Complex.IsPeriodInclusion.not_one θ,
    fun X _ _ => GSpectrum.surjective_comp_fiberProjection_zero X⟩

end GSpectrum.RealExponentialSequence
