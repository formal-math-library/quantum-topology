import Canon.Lemmas.ComplementaryLemmas.Satake.ConstantTerm
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Unramified tori
-/

noncomputable section

namespace ComplementaryLemmas

section Characters

variable (X : Type*) [AddCommGroup X] [Module.Free ℤ X]

variable {X} in
/-- The points of the dual torus separate the cocharacters. -/
theorem exists_apply_ne_one {μ : X} (h : μ ≠ 0) :
    ∃ t : Multiplicative X →* ℂˣ, t (.ofAdd μ) ≠ 1 := by
  let b := Module.Free.chooseBasis ℤ X
  obtain ⟨i, hi⟩ : ∃ i, b.repr μ i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (b.repr.map_eq_zero_iff.1 (Finsupp.ext h'))
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨(zpowersHom ℂˣ (Units.mk0 2 h2)).comp (AddMonoidHom.toMultiplicative
    (b.coord i).toAddMonoidHom), fun e => hi ?_⟩
  have e' : (2 : ℂ) ^ (b.repr μ i) = 1 := by
    have := congrArg Units.val e
    simpa [zpowersHom_apply] using this
  have e'' : (2 : ℝ) ^ (b.repr μ i) = 1 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_zpow, Complex.ofReal_ofNat, e', Complex.ofReal_one]
  exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 e''

/-- The cocharacters are linearly independent functions on the dual torus. -/
theorem linearIndependent_cocharacter : LinearIndependent ℂ fun (μ : X)
    (t : Multiplicative X →* ℂˣ) => (t (.ofAdd μ) : ℂ) := by
  refine (linearIndependent_monoidHom (Multiplicative X →* ℂˣ) ℂ).comp
    (fun μ => (Units.coeHom ℂ).comp (MonoidHom.eval (.ofAdd μ))) fun μ ν h => ?_
  by_contra hne
  obtain ⟨t, ht⟩ := exists_apply_ne_one (sub_ne_zero.2 hne)
  refine ht ?_
  have e : t (.ofAdd μ) = t (.ofAdd ν) := Units.ext (DFunLike.congr_fun h t)
  rw [ofAdd_sub, map_div, e, div_self']

variable {X} in
/-- A finite sum of cocharacters that vanishes on the dual torus is zero. -/
theorem eq_zero_of_finsum_eq_zero {A : AddSubgroup X} {c : A → ℂ} (hc : (Function.support c).Finite)
    (h : ∀ t : Multiplicative X →* ℂˣ, ∑ᶠ μ : A, c μ * t (.ofAdd μ.1) = 0) : c = 0 := by
  have hA : LinearIndependent ℂ fun (μ : A) (t : Multiplicative X →* ℂˣ) =>
      (t (.ofAdd μ.1) : ℂ) := (linearIndependent_cocharacter X).comp _ Subtype.val_injective
  funext μ
  by_contra hμ
  refine hμ (linearIndependent_iff'.1 hA hc.toFinset c (funext fun t => ?_) μ
    (hc.mem_toFinset.2 hμ))
  rw [Finset.sum_apply, Pi.zero_apply, ← h t,
    finsum_eq_sum_of_support_subset (s := hc.toFinset) _ fun μ hμ => by
      rw [Set.Finite.coe_toFinset]
      exact left_ne_zero_of_mul hμ]
  rfl

end Characters

namespace SatakeDatum

section Torus

variable {T : Type*} [CommGroup T] [TopologicalSpace T] {K : Subgroup T}
  (hc : IsCompact (K : Set T)) (ho : IsOpen (K : Set T)) {X : Type} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (frob : X ≃+ X) {A : AddSubgroup X}
  (hA : ∀ μ, μ ∈ A ↔ frob μ = μ) (value : Multiplicative A →* T) (position : T →* Multiplicative A)
  (hv : ∀ μ, position (value μ) = μ) (hK : ∀ g, position g = 1 ↔ g ∈ K)

variable {Ghat : Type*} [CommGroup Ghat] (e : (Multiplicative X →* ℂˣ) ≃* Ghat) (θ : MulAut Ghat)
  (hθ : ∀ t, θ (e t) = e (t.comp (AddMonoidHom.toMultiplicative frob.symm.toAddMonoidHom)))

/-- An unramified torus `T` with the cocharacters `X` over the unramified extension and `A` over the
base field, the map `T → A` whose kernel is the maximal compact subgroup, and the dual torus `Ĝ`. -/
abbrev ofTorus : SatakeDatum K θ where
  isCompact_K := hc
  isOpen_K := ho
  X := X
  frob := frob
  A := A
  mem_A := hA
  N := ⊥
  value := value
  conj_mem μ n hn := by
    rw [Subgroup.mem_bot] at hn ⊢
    rw [hn, mul_one, mul_inv_cancel]
  position := position
  position_mul μ n hn k hk := by
    rw [Subgroup.mem_bot.1 hn, one_mul, map_mul, hv, (hK k).2 hk, mul_one]
  exists_eq_mul g := ⟨1, one_mem _, (value (position g))⁻¹ * g,
    (hK _).1 (by rw [map_mul, map_inv, hv, inv_mul_cancel]), by
      rw [one_mul, mul_inv_cancel_left]⟩
  torus := (e : (Multiplicative X →* ℂˣ) →* Ghat)
  torus_injective := e.injective
  torus_frob := hθ

/-- The modulus of a torus is trivial. -/
theorem modulus_ofTorus (μ : Multiplicative A) :
    (ofTorus hc ho frob hA value position hv hK e θ hθ).modulus μ = 1 := by
  show ((K ⊓ ⊥ : Subgroup T).relIndex _ / Subgroup.relIndex _ (K ⊓ ⊥ : Subgroup T) : ℝ) = 1
  rw [inf_bot_eq, Subgroup.map_bot, Subgroup.relIndex_self, Nat.cast_one, div_one]

variable [IsTopologicalGroup T]

/-- The Satake transform of a torus is the Fourier transform. -/
theorem satake_ofTorus {f : T → ℂ} (hf : f ∈ K.sphericalHeckeAlgebra ℂ)
    (t : Multiplicative X →* ℂˣ) : (ofTorus hc ho frob hA value position hv hK e θ hθ).satake f t =
      ∑ᶠ μ : A, f (value (.ofAdd μ)) * t (.ofAdd μ.1) := by
  rw [satake_eq_finsum _ hf, ← finsum_comp_equiv Multiplicative.ofAdd]
  refine finsum_congr fun μ => ?_
  rw [modulus_ofTorus, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_comm]
  congr 1
  have : Subsingleton ((⊥ : Subgroup T) ⧸ K.subgroupOf ⊥) := Quotient.instSubsingletonQuotient _
  show ∑ᶠ n : (⊥ : Subgroup T) ⧸ K.subgroupOf ⊥, f (value (.ofAdd μ) * (n.out : T)) = _
  rw [finsum_eq_single _ (QuotientGroup.mk 1) fun n hn => absurd (Subsingleton.elim n _) hn,
    Subgroup.mem_bot.1 (QuotientGroup.mk (s := K.subgroupOf ⊥) (1 : (⊥ : Subgroup T))).out.2,
    mul_one]

/-- The Satake transform of a torus determines the values at the uniformiser. -/
theorem apply_value_of_satake_eq {f : T → ℂ} (hf : f ∈ K.sphericalHeckeAlgebra ℂ) {c : A →₀ ℂ}
    (h : ∀ t, (ofTorus hc ho frob hA value position hv hK e θ hθ).satake f t =
      c.sum fun μ a => a * t (.ofAdd μ.1)) (μ : A) : f (value (.ofAdd μ)) = c μ := by
  have hsupp : (Function.support fun μ : A => f (value (.ofAdd μ))).Finite := by
    refine ((finite_support_out ho hf.1.1).preimage
      (f := fun μ : A => (QuotientGroup.mk (value (.ofAdd μ)) : T ⧸ K))
      fun μ _ ν _ e => ?_).subset fun μ hμ => ?_
    · have e' := (hK _).2 (QuotientGroup.eq.1 e)
      rw [map_mul, map_inv, hv, hv, inv_mul_eq_one] at e'
      exact Multiplicative.ofAdd.injective e'
    · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (value (.ofAdd μ))
      show f (Quotient.out _) ≠ 0
      rw [hk, hf.2.2 _ k.2]
      exact hμ
  have hc' (t : Multiplicative X →* ℂˣ) : (Function.support fun μ : A => c μ * t (.ofAdd μ.1)) ⊆
      c.support := fun μ hμ => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hμ)
  refine sub_eq_zero.1 (congrFun (eq_zero_of_finsum_eq_zero
    (c := fun μ : A => f (value (.ofAdd μ)) - c μ)
    ((hsupp.union c.hasFiniteSupport).subset (Function.support_sub _ _)) fun t => ?_) μ)
  rw [finsum_congr fun μ => sub_mul _ _ _, finsum_sub_distrib
    (hsupp.subset fun μ hμ => left_ne_zero_of_mul hμ) (c.support.finite_toSet.subset (hc' t)),
    ← satake_ofTorus hc ho frob hA value position hv hK e θ hθ hf, h t,
    finsum_eq_sum_of_support_subset _ (hc' t), Finsupp.sum, sub_self]

/-- Satake's theorem for an unramified torus. -/
theorem isDual_ofTorus : (ofTorus hc ho frob hA value position hv hK e θ hθ).IsDual where
  satake_congr f hf t t' h := by
    obtain ⟨g, hg⟩ := h
    obtain ⟨s, rfl⟩ := e.surjective g
    have hg' : e s * e t * (θ (e s))⁻¹ = e t' := hg
    rw [hθ, ← map_inv, ← map_mul, ← map_mul] at hg'
    rw [satake_ofTorus hc ho frob hA value position hv hK e θ hθ hf,
      satake_ofTorus hc ho frob hA value position hv hK e θ hθ hf, ← e.injective hg']
    refine finsum_congr fun μ => ?_
    have h' : s.comp (AddMonoidHom.toMultiplicative frob.symm.toAddMonoidHom) (.ofAdd μ.1) =
        s (.ofAdd μ.1) := by
      show s (.ofAdd (frob.symm μ.1)) = s (.ofAdd μ.1)
      rw [frob.symm_apply_eq.2 ((hA μ.1).1 μ.2).symm]
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, h', mul_comm (s _),
      mul_inv_cancel_right]
  satake_injective f hf h := by
    have h0 := apply_value_of_satake_eq hc ho frob hA value position hv hK e θ hθ hf (c := 0)
      fun t => (h t).trans Finsupp.sum_zero_index.symm
    funext g
    have hg : (value (position g))⁻¹ * g ∈ K :=
      (hK _).1 (by rw [map_mul, map_inv, hv, inv_mul_cancel])
    have h' := hf.2.2 _ hg (value (position g))
    rw [mul_inv_cancel_left] at h'
    rw [h']
    exact h0 _
  satake_surjective c _ := by
    have hpos : ∀ g, ∀ k ∈ K, position (g * k) = position g := fun g k hk => by
      rw [map_mul, (hK k).2 hk, mul_one]
    have hf : (fun g => c (position g).toAdd) ∈ K.sphericalHeckeAlgebra ℂ := by
      refine ⟨⟨HasCompactSupport.intro'
        (K := ⋃ μ ∈ c.support, (value (.ofAdd μ) * ·) '' (K : Set T))
        (c.support.isCompact_biUnion fun μ _ => hc.image (continuous_const_mul _))
        (isClosed_biUnion_finset fun μ _ => (Homeomorph.mulLeft (value (.ofAdd μ))).isClosedMap _
          (K.isClosed_of_isOpen ho)) fun g hg => ?_, K, ho, fun g k hk => by
            show c (position (g * k)).toAdd = c (position g).toAdd
            rw [hpos g k hk]⟩,
        fun k hk g => by
          show c (position (k * g)).toAdd = c (position g).toAdd
          rw [mul_comm, hpos g k hk],
        fun k hk g => by
          show c (position (g * k)).toAdd = c (position g).toAdd
          rw [hpos g k hk]⟩
      by_contra hne
      refine hg (Set.mem_biUnion (Finsupp.mem_support_iff.2 hne) ⟨(value (position g))⁻¹ * g,
        (hK _).1 (by rw [map_mul, map_inv, hv, inv_mul_cancel]), mul_inv_cancel_left _ _⟩)
    refine ⟨_, hf, fun t => ?_⟩
    rw [satake_ofTorus hc ho frob hA value position hv hK e θ hθ hf, Finsupp.sum,
      finsum_eq_sum_of_support_subset (s := c.support) _ fun μ hμ => ?_]
    · exact Finset.sum_congr rfl fun μ _ => by rw [hv]; rfl
    · have := left_ne_zero_of_mul hμ
      rw [hv] at this
      exact Finsupp.mem_support_iff.2 this

end Torus

end SatakeDatum

end ComplementaryLemmas
