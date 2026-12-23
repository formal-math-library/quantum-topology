/-
An isotropic subspace bounds the signature on each pair of conjugate primitive characters.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.SignatureBound
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Signature.FixedPart

/-!
# The signature bound on each primitive character

Let a cyclic group act by isometries of a rational symmetric form, let `A` be an invariant
subspace on which a generator is primitive and `I ≤ A` an invariant isotropic subspace containing
the radical.  Then `A` is the orthogonal sum of the radical, of planes with an isotropic half in
`I` and of at most `m` lines over the cyclotomic field, `m` the excess of the dimension of `A` over
twice that of `I`.  A weight negative on one pair of conjugate characters changes the signature of
a line by at most four, so it changes that of `A` by at most `4 m`: on the pair itself the
signature is at most `2 m` in absolute value.

## Main definitions

* `CassonGordon.cyclicSpan ρ x`: the span of the translates of a vector.

## Main results

* `CassonGordon.finrank_cyclicSpan`: its dimension at a primitive vector.
* `CassonGordon.natAbs_signatureOn_weighted_sub_le`: the bound.
-/

open Finset Module MonoidAlgebra Polynomial LinearMap.BilinForm

noncomputable section

namespace CassonGordon

variable {G : Type*} [CommGroup G] {H : Type*} [AddCommGroup H] [Module ℚ H]
  {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H}

/-- The span of the translates of a vector. -/
def cyclicSpan (ρ : Representation ℚ G H) (x : H) : Submodule ℚ H :=
  Submodule.span ℚ (Set.range fun g => ρ g x)

/-- A vector lies in the span of its translates. -/
theorem self_mem_cyclicSpan (x : H) : x ∈ cyclicSpan ρ x :=
  Submodule.subset_span ⟨1, by simp⟩

/-- The span of the translates is invariant. -/
theorem apply_mem_cyclicSpan (g : G) {x y : H} (hy : y ∈ cyclicSpan ρ x) :
    ρ g y ∈ cyclicSpan ρ x := by
  suffices h : (cyclicSpan ρ x).map (ρ g) ≤ cyclicSpan ρ x from h ⟨y, hy, rfl⟩
  rw [cyclicSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨g * k, show ρ (g * k) x = ρ g (ρ k x) by rw [map_mul]; rfl⟩

/-- An invariant subspace contains the translates of its members. -/
theorem cyclicSpan_le {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) {x : H} (hx : x ∈ A) :
    cyclicSpan ρ x ≤ A :=
  Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hA g x hx)

/-- A vector orthogonal to an invariant subspace is so together with its translates. -/
theorem apply_eq_zero_of_mem_cyclicSpan (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) {x : H} (h : ∀ y ∈ A, B y x = 0) :
    ∀ z ∈ cyclicSpan ρ x, ∀ y ∈ A, B y z = 0 := by
  intro z hz y hy
  suffices h' : cyclicSpan ρ x ≤ LinearMap.ker (B y) from h' hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  show B y (ρ g x) = 0
  rw [apply_rep_eq_inv hρ]
  exact h _ (hA _ y hy)

variable [Fintype G] {g : G} (hgen : ∀ x, x ∈ Subgroup.zpowers g)

include hgen in
/-- The span of the translates of a nonzero primitive vector has the degree of the cyclotomic
polynomial as dimension. -/
theorem finrank_cyclicSpan {x : H} (hx : x ∈ primitivePart (Fintype.card G) (ρ g))
    (hx0 : x ≠ 0) : finrank ℚ (cyclicSpan ρ x) = (Fintype.card G).totient := by
  set Φ := cyclotomic (Fintype.card G) ℚ
  have hΦx : aeval (ρ g) Φ x = 0 := hx
  have hΦd : Φ.natDegree = (Fintype.card G).totient := natDegree_cyclotomic _ _
  let L : degreeLT ℚ (Fintype.card G).totient →ₗ[ℚ] H :=
    (LinearMap.applyₗ x ∘ₗ (aeval (R := ℚ) (ρ g)).toLinearMap) ∘ₗ Submodule.subtype _
  have hL : ∀ p, L p = aeval (ρ g) (p : ℚ[X]) x := fun _ => rfl
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [hL] at hp
    by_contra hne
    have hne' : (p : ℚ[X]) ≠ 0 := fun h => hne (Subtype.ext h)
    have hcop : IsCoprime (p : ℚ[X]) Φ := by
      refine ((Prime.coprime_iff_not_dvd (cyclotomic.irreducible_rat Fintype.card_pos).prime).2
        fun h => ?_).symm
      have h1 := natDegree_le_of_dvd h hne'
      have h2 := (natDegree_lt_iff_degree_lt hne').2 (mem_degreeLT.1 p.2)
      rw [hΦd] at h1
      omega
    obtain ⟨a, b, hab⟩ := hcop
    refine hx0 ?_
    have h := congrArg (fun q : ℚ[X] => aeval (ρ g) q x) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, hp, hΦx,
      map_zero, add_zero, Module.End.one_apply] at h
    exact h.symm
  have hrange : LinearMap.range L = cyclicSpan ρ x := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨p, rfl⟩
      rw [hL, aeval_eq_sum_range, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨g ^ i, show ρ (g ^ i) x = (ρ g ^ i) x by rw [map_pow]⟩)
    · rintro _ ⟨k, rfl⟩
      obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers (x := g)).2 (hgen k)
      have hm : Φ.Monic := cyclotomic.monic _ _
      refine ⟨⟨X ^ n %ₘ Φ, mem_degreeLT.2 ?_⟩, ?_⟩
      · exact lt_of_lt_of_eq (degree_modByMonic_lt _ hm)
          ((degree_eq_natDegree hm.ne_zero).trans (congrArg _ hΦd))
      · rw [hL]
        show aeval (ρ g) (X ^ n %ₘ Φ) x = ρ (g ^ n) x
        rw [modByMonic_eq_sub_mul_div, map_sub, LinearMap.sub_apply,
          mul_comm Φ, map_mul (aeval (ρ g)) _ Φ, Module.End.mul_apply, hΦx, map_zero, sub_zero,
          map_pow, aeval_X]
        exact (congrArg (fun f : Module.End ℚ H => f x) (map_pow ρ g n)).symm
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  exact (degreeLTEquiv ℚ _).finrank_eq.trans (finrank_fin_fun ℚ)

variable [FiniteDimensional ℚ H]

include hgen in
/-- A nonzero primitive vector of the span of the translates of another has the same span. -/
theorem cyclicSpan_eq {x z : H} (hx : x ∈ primitivePart (Fintype.card G) (ρ g))
    (hz : z ∈ cyclicSpan ρ x) (hzP : z ∈ primitivePart (Fintype.card G) (ρ g)) (hz0 : z ≠ 0) :
    cyclicSpan ρ z = cyclicSpan ρ x := by
  refine Submodule.eq_of_le_of_finrank_eq
    (cyclicSpan_le (fun k y hy => apply_mem_cyclicSpan k hy) hz) ?_
  have hx0 : x ≠ 0 := fun h => hz0 <| (Submodule.mem_bot ℚ).1 <| by
    have h' : cyclicSpan ρ (0 : H) ≤ ⊥ := cyclicSpan_le (by simp) (zero_mem _)
    exact h' (h ▸ hz)
  rw [finrank_cyclicSpan hgen hx hx0, finrank_cyclicSpan hgen hzP hz0]

omit [Fintype G] in
/-- An invariant nondegenerate part of an invariant subspace splits off orthogonally, with the
same radical left. -/
theorem exists_orthogonal_split (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    {A P : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
    (hPA : P ≤ A) (hnd : ∀ x ∈ P, (∀ y ∈ P, B x y = 0) → x = 0) :
    (∀ g, ∀ x ∈ A ⊓ B.orthogonal P, ρ g x ∈ A ⊓ B.orthogonal P) ∧
      finrank ℚ ↥(A ⊓ B.orthogonal P) + finrank ℚ P = finrank ℚ A ∧
      A ⊓ B.orthogonal P ⊓ B.orthogonal (A ⊓ B.orthogonal P) = A ⊓ B.orthogonal A ∧
      ∀ w : ℚ[G], w.mapDomain (·⁻¹) = w → (B.weighted ρ w).signatureOn A =
        (B.weighted ρ w).signatureOn P +
          (B.weighted ρ w).signatureOn (A ⊓ B.orthogonal P) := by
  set C := A ⊓ B.orthogonal P
  have hC : ∀ g, ∀ x ∈ C, ρ g x ∈ C := fun k x hx => ⟨hA k x hx.1, fun y hy => by
    show B y (ρ k x) = 0
    rw [apply_rep_eq_inv hρ]
    exact hx.2 _ (hP _ y hy)⟩
  have hinf : P ⊓ C = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => hnd x hx.1 fun y hy => by
    rw [hB.eq]
    exact hx.2.2 y hy
  have hCA : C ≤ A := inf_le_left
  have hdim : finrank ℚ C + finrank ℚ P = finrank ℚ A := by
    refine le_antisymm ?_ ?_
    · have h := Submodule.finrank_sup_add_finrank_inf_eq P C
      rw [hinf, finrank_bot, add_zero] at h
      have h' := Submodule.finrank_mono (sup_le hPA hCA)
      omega
    · exact finrank_le_add_of_orthogonal_le B fun x hx h => ⟨hx, fun y hy => by
        show B y x = 0
        rw [hB.eq]
        exact h y hy⟩
  have hsup : P ⊔ C = A := Submodule.eq_of_le_of_finrank_eq (sup_le hPA hCA) (by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P C
    rw [hinf, finrank_bot, add_zero] at h
    omega)
  refine ⟨hC, hdim, le_antisymm ?_ fun x hx => ⟨⟨hx.1, fun y hy => hx.2 y (hPA hy)⟩,
    fun y hy => hx.2 y hy.1⟩, fun w hw => ?_⟩
  · refine fun x hx => ⟨hx.1.1, fun y hy => ?_⟩
    rw [← hsup] at hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    show B (a + c) x = 0
    rw [map_add, LinearMap.add_apply, show B a x = 0 from hx.1.2 a ha,
      show B c x = 0 from hx.2 c hc, add_zero]
  · conv_lhs => rw [← hsup]
    exact signatureOn_sup (weighted_isSymm hB hρ hw) fun x hx y hy =>
      (ρ.asAlgebraHom_mem_of_invariant hC w hy).2 x hx

omit [Fintype G] in
/-- A weight does not give signature to a subspace orthogonal to itself. -/
theorem signatureOn_weighted_eq_zero {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (h : A ≤ B.orthogonal A) (w : ℚ[G]) : (B.weighted ρ w).signatureOn A = 0 := by
  refine (signatureOn_eq_of_pullback _ (0 : LinearMap.BilinForm ℚ H) (p := A.subtype) (p' := 0)
    A.range_subtype LinearMap.range_zero fun x => ?_).trans (signatureOn_bot _)
  show B (x : H) (ρ.asAlgebraHom w x) = _
  rw [h (ρ.asAlgebraHom_mem_of_invariant hA w x.2) x x.2]
  simp

include hgen in
/-- A plane spanned by the translates of an isotropic vector and of one pairing with it is
nondegenerate of twice the dimension of a line, and has no signature for any weight. -/
theorem exists_hyperbolic (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    {e f : H} (he : e ∈ primitivePart (Fintype.card G) (ρ g))
    (hf : f ∈ primitivePart (Fintype.card G) (ρ g))
    (hinv : ∀ k, ∀ x ∈ primitivePart (Fintype.card G) (ρ g),
      ρ k x ∈ primitivePart (Fintype.card G) (ρ g))
    (hiso : ∀ y ∈ cyclicSpan ρ e, B y e = 0) (hef : B e f ≠ 0) :
    finrank ℚ ↥(cyclicSpan ρ e ⊔ cyclicSpan ρ f) = 2 * (Fintype.card G).totient ∧
      (∀ x ∈ cyclicSpan ρ e ⊔ cyclicSpan ρ f,
        (∀ y ∈ cyclicSpan ρ e ⊔ cyclicSpan ρ f, B x y = 0) → x = 0) ∧
      ∀ w : ℚ[G], IsUnit w → w.mapDomain (·⁻¹) = w →
        (B.weighted ρ w).signatureOn (cyclicSpan ρ e ⊔ cyclicSpan ρ f) = 0 := by
  set E := cyclicSpan ρ e
  set F := cyclicSpan ρ f
  have hEi : ∀ k, ∀ x ∈ E, ρ k x ∈ E := fun k x => apply_mem_cyclicSpan k
  have hFi : ∀ k, ∀ x ∈ F, ρ k x ∈ F := fun k x => apply_mem_cyclicSpan k
  have hEP : E ≤ primitivePart (Fintype.card G) (ρ g) := cyclicSpan_le hinv he
  have hFP : F ≤ primitivePart (Fintype.card G) (ρ g) := cyclicSpan_le hinv hf
  have hEE : ∀ z ∈ E, ∀ y ∈ E, B y z = 0 := apply_eq_zero_of_mem_cyclicSpan hρ hEi hiso
  have he0 : e ≠ 0 := fun h => hef (by simp [h])
  have hf0 : f ≠ 0 := fun h => hef (by simp [h])
  -- a vector of one line orthogonal to the other vanishes
  have hFz : ∀ b ∈ F, (∀ y ∈ E, B y b = 0) → b = 0 := fun b hb h => by
    by_contra hb0
    refine hef ?_
    exact apply_eq_zero_of_mem_cyclicSpan hρ hEi h f
      (by rw [cyclicSpan_eq hgen hf hb (hFP hb) hb0]; exact self_mem_cyclicSpan f) e
      (self_mem_cyclicSpan e)
  have hEz : ∀ a ∈ E, (∀ y ∈ F, B y a = 0) → a = 0 := fun a ha h => by
    by_contra ha0
    refine hef ?_
    rw [hB.eq]
    exact apply_eq_zero_of_mem_cyclicSpan hρ hFi h e
      (by rw [cyclicSpan_eq hgen he ha (hEP ha) ha0]; exact self_mem_cyclicSpan e) f
      (self_mem_cyclicSpan f)
  have hdisj : E ⊓ F = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => hFz x hx.2 (hEE x hx.1)
  have hdim : finrank ℚ ↥(E ⊔ F) = 2 * (Fintype.card G).totient := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E F
    rw [hdisj, finrank_bot, add_zero, finrank_cyclicSpan hgen he he0,
      finrank_cyclicSpan hgen hf hf0] at h
    omega
  have hnd : ∀ x ∈ E ⊔ F, (∀ y ∈ E ⊔ F, B x y = 0) → x = 0 := by
    intro x hx h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain rfl : b = 0 := hFz b hb fun y hy => by
      have := h y (Submodule.mem_sup_left hy)
      rw [hB.eq, map_add, hEE a ha y hy, zero_add] at this
      exact this
    rw [add_zero] at h ⊢
    exact hEz a ha fun y hy => by rw [hB.eq]; exact h y (Submodule.mem_sup_right hy)
  refine ⟨hdim, hnd, fun w hu hw => ?_⟩
  have hPi : ∀ k, ∀ x ∈ E ⊔ F, ρ k x ∈ E ⊔ F := fun k x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hEi k a ha) (hFi k b hb)
  have hndw : ∀ x ∈ E ⊔ F, (∀ y ∈ E ⊔ F, B.weighted ρ w x y = 0) → x = 0 := fun x hx h => by
    refine hnd x hx fun y hy => ?_
    rw [hB.eq]
    have hmem : x ∈ (B.weighted ρ w).orthogonal (E ⊔ F) := fun z hz => by
      show B.weighted ρ w z x = 0
      rw [(weighted_isSymm hB hρ hw).eq]
      exact h z hz
    rw [orthogonal_weighted hρ hu hw hPi] at hmem
    exact hmem y hy
  have h := natAbs_signatureOn_le_of_isotropic (B.weighted ρ w) (weighted_isSymm hB hρ hw) hndw
    (I := E) le_sup_left (fun x hx => hEE _ (ρ.asAlgebraHom_mem_of_invariant hEi w hx) x hx)
    (m := 0) (by rw [hdim, finrank_cyclicSpan hgen he he0, zero_add])
  omega

/-- The signature of a weighted form on the span of the translates of a vector is that of a
circulant form. -/
theorem signatureOn_weighted_cyclicSpan (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x : H)
    {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) :
    (B.weighted ρ w).signatureOn (cyclicSpan ρ x) =
      (circulantForm (w * ∑ k, MonoidAlgebra.single k (B x (ρ k x)))).signatureOn ⊤ := by
  classical
  set c : ℚ[G] := ∑ k, MonoidAlgebra.single k (B x (ρ k x))
  have hc : ∀ k, c.coeff k = B x (ρ k x) := fun k => by
    simp [c, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hwe : ∀ k, w.coeff k⁻¹ = w.coeff k := fun k => by
    conv_lhs => rw [← hw]
    exact Finsupp.mapDomain_apply inv_injective w.coeff k
  let p : (G → ℚ) →ₗ[ℚ] H := Fintype.linearCombination ℚ fun k => ρ k x
  refine signatureOn_eq_of_pullback _ _ (p := p) (p' := LinearMap.id)
    (Fintype.range_linearCombination ℚ fun k => ρ k x) LinearMap.range_id fun a => ?_
  have hmul : ∀ k, (w * c).coeff k = ∑ u, w.coeff u * c.coeff (u⁻¹ * k) := fun k => by
    conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
    simp [Finset.sum_mul, MonoidAlgebra.coeff_sum]
  simp only [p, Fintype.linearCombination_apply, LinearMap.id_coe, id_eq, circulantForm_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have key : B.weighted ρ w (ρ i x) (ρ k x) = (w * c).coeff (i⁻¹ * k) := by
    rw [hmul, weighted_apply]
    conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
    simp only [map_sum, LinearMap.sum_apply, ρ.asAlgebraHom_single, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun u => ?_
    rw [Equiv.inv_apply, hwe, inv_inv, hc, ← Module.End.mul_apply (ρ u), ← map_mul,
      ← hρ i⁻¹ (ρ i x) (ρ (u * k) x), ρ.inv_self_apply, ← Module.End.mul_apply, ← map_mul,
      mul_left_comm]
  rw [key]
  ring

variable (χ : G →* Circle)

/-- Two weights whose signs differ at one pair of characters give forms on a line whose
signatures differ by at most four. -/
theorem natAbs_signatureOn_weighted_sub_line_le (hχ : Function.Injective χ)
    (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x : H) {w : ℚ[G]}
    (hw : w.mapDomain (·⁻¹) = w) {j : ℕ} (hj : j < Fintype.card G)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i) :
    ((B.weighted ρ w).signatureOn (cyclicSpan ρ x) -
      B.signatureOn (cyclicSpan ρ x)).natAbs ≤ 4 := by
  classical
  set c : ℚ[G] := ∑ k, MonoidAlgebra.single k (B x (ρ k x))
  have hce : c.mapDomain (·⁻¹) = c := by
    ext k
    show Finsupp.mapDomain (·⁻¹) c.coeff k = _
    conv_lhs => rw [← inv_inv k]
    rw [Finsupp.mapDomain_apply inv_injective]
    simp only [c, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [apply_rep_eq_inv hρ, inv_inv, hB.eq]
  have hone : (1 : ℚ[G]).mapDomain (·⁻¹) = 1 := by simp [MonoidAlgebra.one_def]
  have hR : ∀ {u : ℚ[G]}, u.mapDomain (·⁻¹) = u →
      (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) u).mapDomain (·⁻¹) =
        MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) u := fun {u} hu => by
    ext k
    show Finsupp.mapDomain (·⁻¹) _ k = _
    conv_lhs => rw [← inv_inv k]
    rw [Finsupp.mapDomain_apply inv_injective]
    simp only [MonoidAlgebra.coeff_mapRingHom]
    exact congrArg _ (by conv_lhs => rw [← hu]
                         exact Finsupp.mapDomain_apply inv_injective u.coeff k)
  have hwc : (w * c).mapDomain (·⁻¹) = w * c := by
    have h := MonoidAlgebra.mapDomain_mul (M := G) (N := G) (invMonoidHom : G →* G) w c
    exact h.trans (congrArg₂ (· * ·) hw hce)
  let mult : ℝ[G] → ℕ := fun P =>
    if h : ∃ i, eigenIdempotent χ i = P then eigenMultiplicity χ h.choose else 0
  have hmult : ∀ i, mult (eigenIdempotent χ i) = eigenMultiplicity χ i := fun i => by
    have h : ∃ k, eigenIdempotent χ k = eigenIdempotent χ i := ⟨i, rfl⟩
    simp only [mult, dif_pos h]
    exact eigenMultiplicity_congr χ h.choose_spec
  set cR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) c
  set wR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w
  let sc : ℝ[G] → ℤ := fun P => if h : ∃ i, eigenIdempotent χ i = P then
    ((SignType.sign (fourierValue χ cR h.choose) : SignType) : ℤ) else 0
  have hsc : ∀ i, sc (eigenIdempotent χ i) =
      ((SignType.sign (fourierValue χ cR i) : SignType) : ℤ) := fun i => by
    have h : ∃ k, eigenIdempotent χ k = eigenIdempotent χ i := ⟨i, rfl⟩
    simp only [sc, dif_pos h]
    rw [fourierValue_congr χ (hR hce) h.choose_spec]
  have hprod : ∀ i, fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (w * c)) i =
      fourierValue χ wR i * fourierValue χ cR i := fun i => by
    refine smul_left_injective ℝ (eigenIdempotent_ne_zero χ i) ?_
    show fourierValue χ _ i • eigenIdempotent χ i = _ • eigenIdempotent χ i
    rw [← mul_eigenIdempotent χ (hR hwc), map_mul, mul_assoc, mul_eigenIdempotent χ (hR hce),
      mul_smul_comm, mul_eigenIdempotent χ (hR hw), smul_smul, mul_comm]
  have h1 := signatureOn_circulantForm_eq_sum χ hχ hce sc hsc mult hmult
  have h2 := signatureOn_circulantForm_eq_sum χ hχ hwc
    (fun P => if P = eigenIdempotent χ j then -sc P else sc P) (fun i => by
      rw [hprod, hsc, sign_mul]
      split_ifs with he
      · rw [sign_neg (hneg i he)]; simp
      · rw [sign_pos (hpos i he), one_mul]) mult hmult
  have e1 := signatureOn_weighted_cyclicSpan (B := B) hρ x hone
  rw [weighted_one, one_mul] at e1
  rw [e1, signatureOn_weighted_cyclicSpan hρ x hw, h1, h2,
    ← Finset.add_sum_erase _ _ (eigenIdempotent_mem χ hj),
    ← Finset.add_sum_erase _ (fun P => sc P * (mult P : ℤ)) (eigenIdempotent_mem χ hj), if_pos rfl,
    Finset.sum_congr rfl fun P hP => by rw [if_neg (Finset.ne_of_mem_erase hP)], hmult, hsc]
  have hle : eigenMultiplicity χ j ≤ 2 := by unfold eigenMultiplicity; split_ifs <;> norm_num
  rcases SignType.sign (fourierValue χ cR j) with _ | _ | _ <;> simp <;> omega

include hgen in
/-- **The bound on each pair of primitive characters.**  See the module docstring. -/
theorem natAbs_signatureOn_weighted_sub_le (hχ : Function.Injective χ) (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hu : IsUnit w)
    (hw : w.mapDomain (·⁻¹) = w) {j : ℕ} (hj : j < Fintype.card G)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i)
    {A I : Submodule ℚ H} (hAP : A ≤ primitivePart (Fintype.card G) (ρ g))
    (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (hI : ∀ g, ∀ x ∈ I, ρ g x ∈ I) (hIA : I ≤ A)
    (hiso : I ≤ B.orthogonal I) (hrad : A ⊓ B.orthogonal A ≤ I) {m : ℕ}
    (hm : finrank ℚ A + finrank ℚ ↥(A ⊓ B.orthogonal A) ≤
      m * (Fintype.card G).totient + 2 * finrank ℚ I) :
    ((B.weighted ρ w).signatureOn A - B.signatureOn A).natAbs ≤ 4 * m := by
  suffices key : ∀ (n : ℕ) (A I : Submodule ℚ H) (m : ℕ), finrank ℚ A = n →
      A ≤ primitivePart (Fintype.card G) (ρ g) → (∀ g, ∀ x ∈ A, ρ g x ∈ A) →
      (∀ g, ∀ x ∈ I, ρ g x ∈ I) → I ≤ A → I ≤ B.orthogonal I → A ⊓ B.orthogonal A ≤ I →
      finrank ℚ A + finrank ℚ ↥(A ⊓ B.orthogonal A) ≤
        m * (Fintype.card G).totient + 2 * finrank ℚ I →
      ((B.weighted ρ w).signatureOn A - B.signatureOn A).natAbs ≤ 4 * m from
    key _ A I m rfl hAP hA hI hIA hiso hrad hm
  clear hAP hA hI hIA hiso hrad hm A I m
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A I m hn hAP hA hI hIA hiso hrad hm
  have hone : (1 : ℚ[G]).mapDomain (·⁻¹) = 1 := by simp [MonoidAlgebra.one_def]
  have hsplit : ∀ {P : Submodule ℚ H}, (∀ g, ∀ x ∈ P, ρ g x ∈ P) → P ≤ A →
      (∀ x ∈ P, (∀ y ∈ P, B x y = 0) → x = 0) →
      B.signatureOn A = B.signatureOn P + B.signatureOn (A ⊓ B.orthogonal P) := by
    intro P hPi hPA hnd
    have := (exists_orthogonal_split hB hρ hA hPi hPA hnd).2.2.2 1 hone
    rwa [weighted_one] at this
  have hinv : ∀ k, ∀ x ∈ primitivePart (Fintype.card G) (ρ g),
      ρ k x ∈ primitivePart (Fintype.card G) (ρ g) := fun k x hx =>
    apply_mem_primitivePart (ρ k) (fun y => by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]) hx
  have hφ : 0 < (Fintype.card G).totient := Nat.totient_pos.2 Fintype.card_pos
  by_cases hdeg : A ≤ B.orthogonal A
  · rw [signatureOn_weighted_eq_zero hA hdeg, ← weighted_one (B := B) (ρ := ρ),
      signatureOn_weighted_eq_zero hA hdeg]
    simp
  by_cases hI0 : I ≤ B.orthogonal A
  · -- a line
    obtain ⟨x, hx, hxx⟩ : ∃ x ∈ A, B x x ≠ 0 := by
      by_contra h
      push Not at h
      refine hdeg fun y hy x hx => ?_
      have h1 := h (x + y) (A.add_mem hx hy)
      simp only [map_add, LinearMap.add_apply, h x hx, h y hy, hB.eq y x, zero_add,
        add_zero] at h1
      show B x y = 0
      linarith
    have hx0 : x ≠ 0 := fun e => hxx (by simp [e])
    have hLi : ∀ k, ∀ y ∈ cyclicSpan ρ x, ρ k y ∈ cyclicSpan ρ x := fun k y =>
      apply_mem_cyclicSpan k
    have hLA := cyclicSpan_le hA hx
    have hLnd : ∀ u ∈ cyclicSpan ρ x, (∀ y ∈ cyclicSpan ρ x, B u y = 0) → u = 0 := by
      intro u hu h
      by_contra hu0
      refine hxx (apply_eq_zero_of_mem_cyclicSpan (x := u) hρ hLi (fun y hy => ?_) x ?_ x
        (self_mem_cyclicSpan x))
      · rw [hB.eq]; exact h y hy
      · rw [cyclicSpan_eq hgen (hAP hx) hu (hAP (hLA hu)) hu0]
        exact self_mem_cyclicSpan x
    obtain ⟨hCi, hdim, hrad', hsig⟩ := exists_orthogonal_split hB hρ hA hLi hLA hLnd
    rw [finrank_cyclicSpan hgen (hAP hx) hx0] at hdim
    have hIR : finrank ℚ I ≤ finrank ℚ ↥(A ⊓ B.orthogonal A) :=
      Submodule.finrank_mono (le_inf hIA hI0)
    have hlt : finrank ℚ ↥(A ⊓ B.orthogonal A) < finrank ℚ A :=
      Submodule.finrank_lt_finrank_of_lt (inf_le_left.lt_of_ne fun e => hdeg (inf_eq_left.1 e))
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
      subst e
      omega
    rw [add_mul, one_mul] at hm
    have hrec := ih (finrank ℚ ↥(A ⊓ B.orthogonal (cyclicSpan ρ x))) (by omega)
      (A ⊓ B.orthogonal (cyclicSpan ρ x)) I m rfl (inf_le_left.trans hAP) hCi hI
      (le_inf hIA fun y hy z hz => hI0 hy z (hLA hz)) hiso (hrad'.le.trans hrad)
      (by rw [hrad']; omega)
    have hline := natAbs_signatureOn_weighted_sub_line_le χ hχ hB hρ x hw hj hneg hpos
    rw [hsig w hw, hsplit hLi hLA hLnd]
    omega
  · -- a hyperbolic plane
    obtain ⟨e, heI, he⟩ := SetLike.not_le_iff_exists.1 hI0
    obtain ⟨f, hf, hef⟩ : ∃ f ∈ A, B e f ≠ 0 := by
      by_contra h
      push Not at h
      exact he fun y hy => by
        show B y e = 0
        rw [hB.eq]
        exact h y hy
    have heA := hIA heI
    have hEI := cyclicSpan_le hI heI
    obtain ⟨hPdim, hPnd, hPsig⟩ := exists_hyperbolic hgen hB hρ (hAP heA) (hAP hf) hinv
      (fun y hy => hiso heI y (hEI hy)) hef
    set P := cyclicSpan ρ e ⊔ cyclicSpan ρ f
    have hPA : P ≤ A := sup_le (cyclicSpan_le hA heA) (cyclicSpan_le hA hf)
    have hPi : ∀ k, ∀ x ∈ P, ρ k x ∈ P := fun k x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (apply_mem_cyclicSpan k ha) (apply_mem_cyclicSpan k hb)
    obtain ⟨hCi, hdim, hrad', hsig⟩ := exists_orthogonal_split hB hρ hA hPi hPA hPnd
    rw [hPdim] at hdim
    set J := I ⊓ B.orthogonal (cyclicSpan ρ f)
    have hJ : ∀ k, ∀ x ∈ J, ρ k x ∈ J := fun k x hx => ⟨hI k x hx.1, fun y hy => by
      show B y (ρ k x) = 0
      rw [apply_rep_eq_inv hρ]
      exact hx.2 _ (apply_mem_cyclicSpan _ hy)⟩
    have hJdim : finrank ℚ I ≤ finrank ℚ J + (Fintype.card G).totient := by
      rw [← finrank_cyclicSpan hgen (hAP hf) fun h => hef (by simp [h])]
      exact finrank_le_add_of_orthogonal_le B fun x hx h => ⟨hx, fun y hy => by
        show B y x = 0
        rw [hB.eq]
        exact h y hy⟩
    have hrec := ih (finrank ℚ ↥(A ⊓ B.orthogonal P)) (by omega) (A ⊓ B.orthogonal P) J m rfl
      (inf_le_left.trans hAP) hCi hJ (le_inf (inf_le_left.trans hIA) fun x hx y hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        show B (a + b) x = 0
        rw [map_add, LinearMap.add_apply, show B a x = 0 from hiso hx.1 a (hEI ha),
          show B b x = 0 from hx.2 b hb, add_zero])
      (fun x hx y hy => hiso hx.1 y hy.1)
      (le_inf (hrad'.le.trans hrad) (hrad'.le.trans fun x hx y hy =>
        hx.2 y (cyclicSpan_le hA hf hy)))
      (by rw [hrad']; omega)
    have hsig1 := hPsig 1 isUnit_one hone
    rw [weighted_one] at hsig1
    rw [hsig w hw, hsplit hPi hPA hPnd, hPsig w hu hw, hsig1, zero_add, zero_add]
    exact hrec

end CassonGordon

end
