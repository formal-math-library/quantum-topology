import Canon.Hopf.WeakAntipode
import Canon.Hopf.QuasiBialgebra.Sanity
import Canon.Lemmas.Hopf.TruncatedSign

/-!
# Tests for antipodes of weak quasi-Hopf algebras

* General facts: the map of an antipode preserves the unit and, under the counit law, the
  counit; `ε(α) ε(β) = 1`; the first two laws on group-like elements; the gauge freedom
  `(x S(·) x⁻¹, x α, β x⁻¹)`.
* On a quasi-bialgebra, with the inverse of the associator as quasi-inverse, the notion is
  `Hopf.QuasiBialgebra.IsAntipode` together with bijectivity, so antipodes are unique up to a
  unique invertible element.
* Examples: Hopf algebras with bijective antipode, where all antipodes are found; function
  algebras of finite groups with a 3-cocycle; and the algebra `k × M₂(k)` with a coproduct that
  does not preserve the unit, where `α` and `β` are not invertible.
* Bijectivity of the map is not implied by the other laws.
-/

namespace Hopf

open TensorProduct

universe u v w

section General

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]
  {Δ : H →ₗ[k] H ⊗[k] H} {ε : H →ₗ[k] k} {φ ϕ : (H ⊗[k] H) ⊗[k] H} {S : H →ₗ[k] H} {α β : H}

/-- The map of an antipode preserves the unit. -/
theorem IsWeakQuasiAntipode.map_one (h : IsWeakQuasiAntipode Δ ε φ ϕ S α β) : S 1 = 1 := by
  obtain ⟨x, hx⟩ := h.bijective.2 1
  have h1 := h.map_mul x 1
  rw [mul_one, hx, mul_one] at h1
  exact h1.symm

/-- On a group-like element `g` the first two laws of an antipode read `S(g) α g = ε(g) α` and
`g β S(g) = ε(g) β`. -/
theorem IsWeakQuasiAntipode.grouplike (h : IsWeakQuasiAntipode Δ ε φ ϕ S α β) {g : H}
    (hg : Δ g = g ⊗ₜ[k] g) : S g * α * g = ε g • α ∧ g * β * S g = ε g • β := by
  have h1 := h.counit_alpha g
  have h2 := h.counit_beta g
  rw [hg, mulInsertTwo_tmul] at h1 h2
  exact ⟨h1, h2⟩

/-- Antipodes are not unique: if `(S, α, β)` is an antipode and `x` is an invertible element,
then `(x S(·) x⁻¹, x α, β x⁻¹)` is an antipode. -/
theorem IsWeakQuasiAntipode.conj_unit (h : IsWeakQuasiAntipode Δ ε φ ϕ S α β) (x : Hˣ) :
    IsWeakQuasiAntipode Δ ε φ ϕ
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S)
      (x * α) (β * ((x⁻¹ : Hˣ) : H)) := by
  have e1 : mulInsertTwo
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S) (x * α)
      LinearMap.id = LinearMap.mulLeft k (x : H) ∘ₗ mulInsertTwo S α LinearMap.id := by
    ext a b
    simp [mul_assoc]
  have e2 : mulInsertTwo LinearMap.id (β * ((x⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S) =
      LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ mulInsertTwo LinearMap.id β S := by
    ext a b
    simp [mul_assoc]
  have e3 : mulInsertThree LinearMap.id (β * ((x⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S) (x * α)
      LinearMap.id = mulInsertThree LinearMap.id β S α LinearMap.id := by
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [mul_assoc]
  have e4 : mulInsertThree
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S) (x * α)
      LinearMap.id (β * ((x⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ S) =
      LinearMap.mulLeft k (x : H) ∘ₗ LinearMap.mulRight k ((x⁻¹ : Hˣ) : H) ∘ₗ
        mulInsertThree S α LinearMap.id β S := by
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [mul_assoc]
  refine ⟨⟨fun a b hab => h.bijective.1 ?_, fun y => ?_⟩, fun a b => ?_, fun ξ => ?_,
    fun ξ => ?_, ?_, ?_⟩
  · have h2 : (x : H) * (S a * ((x⁻¹ : Hˣ) : H)) = x * (S b * ((x⁻¹ : Hˣ) : H)) := by
      simpa using hab
    simpa using congrArg (fun z => ((x⁻¹ : Hˣ) : H) * z * x) h2
  · obtain ⟨a, ha⟩ := h.bijective.2 (((x⁻¹ : Hˣ) : H) * y * x)
    exact ⟨a, by simp [ha, mul_assoc]⟩
  · simp [h.map_mul, mul_assoc]
  · rw [e1, LinearMap.comp_apply, h.counit_alpha]
    simp
  · rw [e2, LinearMap.comp_apply, h.counit_beta]
    simp
  · rw [e3, h.assoc_eq_one]
  · rw [e4, LinearMap.comp_apply, LinearMap.comp_apply, h.assocInv_eq_one]
    simp

/-- If `ε` is multiplicative and the right counit law `(id ⊗ ε)(Δ ξ) = ξ` holds, then the map of
an antipode preserves the counit: `ε(S ξ) = ε(ξ)`. -/
theorem IsWeakQuasiAntipode.counit_apply {ε : H →ₐ[k] k}
    (h : IsWeakQuasiAntipode Δ ε.toLinearMap φ ϕ S α β)
    (hε : ∀ ξ : H, TensorProduct.rid k H (ε.toLinearMap.lTensor H (Δ ξ)) = ξ) (ξ : H) :
    ε (S ξ) = ε ξ := by
  have key : ∀ t : H ⊗[k] H, ε (mulInsertTwo S α LinearMap.id t) =
      ε α * ε (S (TensorProduct.rid k H (ε.toLinearMap.lTensor H t))) := fun t => by
    induction t with
    | zero => simp
    | tmul a b => simp [mul_comm, mul_left_comm]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  have h1 := congrArg ε (h.counit_alpha ξ)
  rw [key, hε, AlgHom.toLinearMap_apply, map_smul, smul_eq_mul, mul_comm (ε ξ)] at h1
  have h3 := congrArg ε h.assoc_eq_one
  have hu : IsUnit (ε α) := by
    have key3 : ∀ t : (H ⊗[k] H) ⊗[k] H, ∃ c : k,
        ε (mulInsertThree LinearMap.id β S α LinearMap.id t) = ε α * c := fun t => by
      induction t with
      | zero => exact ⟨0, by simp⟩
      | tmul s c =>
        induction s with
        | zero => exact ⟨0, by simp⟩
        | tmul a b => exact ⟨ε a * ε β * ε (S b) * ε c, by simp; ring⟩
        | add s t hs ht =>
          obtain ⟨x, hx⟩ := hs
          obtain ⟨y, hy⟩ := ht
          exact ⟨x + y, by rw [add_tmul, map_add, map_add, hx, hy, mul_add]⟩
      | add s t hs ht =>
        obtain ⟨x, hx⟩ := hs
        obtain ⟨y, hy⟩ := ht
        exact ⟨x + y, by rw [map_add, map_add, hx, hy, mul_add]⟩
    obtain ⟨c, hc⟩ := key3 φ
    rw [hc, _root_.map_one] at h3
    exact IsUnit.of_mul_eq_one _ h3
  exact hu.mul_left_cancel h1

/-- If `ε` is multiplicative, the right counit law `(id ⊗ ε)(Δ ξ) = ξ` holds and
`(ε ⊗ ε ⊗ ε)(φ) = 1`, then the elements of an antipode satisfy `ε(α) ε(β) = 1`. -/
theorem IsWeakQuasiAntipode.counit_alpha_mul_counit_beta {ε : H →ₐ[k] k}
    (h : IsWeakQuasiAntipode Δ ε.toLinearMap φ ϕ S α β)
    (hε : ∀ ξ : H, TensorProduct.rid k H (ε.toLinearMap.lTensor H (Δ ξ)) = ξ)
    (hφ : Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map ε ε)) ε φ) = 1) :
    ε α * ε β = 1 := by
  have key : ∀ t : (H ⊗[k] H) ⊗[k] H,
      ε (mulInsertThree LinearMap.id β S α LinearMap.id t) = ε α * ε β *
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map ε ε)) ε t) :=
    fun t => by
    induction t with
    | zero => simp
    | tmul s c =>
      induction s with
      | zero => simp
      | tmul a b =>
        rw [mulInsertThree_tmul]
        simp only [LinearMap.id_coe, id_eq, _root_.map_mul, h.counit_apply hε,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          Algebra.TensorProduct.lmul'_apply_tmul]
        ring
      | add s t hs ht => rw [add_tmul, map_add, map_add, hs, ht, map_add, map_add, mul_add]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add, mul_add]
  have h3 := congrArg ε h.assoc_eq_one
  rwa [key, hφ, mul_one, _root_.map_one] at h3

end General

section Quasi

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- On a quasi-bialgebra, where the associator is invertible and its inverse is taken as the
quasi-inverse, the antipodes in the weak sense are the antipodes of the quasi-bialgebra whose
map is bijective. -/
theorem isWeakQuasiAntipode_quasiBialgebra_iff (Q : QuasiBialgebra k H) (S : H →ₗ[k] H)
    (α β : H) :
    IsWeakQuasiAntipode Q.comul.toLinearMap Q.counit.toLinearMap Q.associator.val
      Q.associator⁻¹.val S α β ↔ Q.IsAntipode S α β ∧ Function.Bijective S :=
  ⟨fun h => ⟨⟨h.map_one, h.map_mul, h.counit_alpha, h.counit_beta, h.assoc_eq_one,
    h.assocInv_eq_one⟩, h.bijective⟩,
    fun ⟨⟨_, h2, h3, h4, h5, h6⟩, hb⟩ => ⟨hb, h2, h3, h4, h5, h6⟩⟩

/-- A quasi-bialgebra is a quasi-Hopf algebra exactly when it has an antipode in the weak
sense. -/
theorem isQuasiHopf_iff_exists_isWeakQuasiAntipode (Q : QuasiBialgebra k H) :
    Q.IsQuasiHopf ↔ ∃ (S : H →ₗ[k] H) (α β : H), IsWeakQuasiAntipode Q.comul.toLinearMap
      Q.counit.toLinearMap Q.associator.val Q.associator⁻¹.val S α β := by
  simp only [isWeakQuasiAntipode_quasiBialgebra_iff]
  rfl

/-- On a quasi-bialgebra antipodes are unique up to a unique invertible element: two antipodes
`(S, α, β)` and `(S', α', β')` are related by `S' = u S(·) u⁻¹`, `α' = u α` and `β' = β u⁻¹`
for exactly one invertible `u`. -/
theorem IsWeakQuasiAntipode.existsUnique_unit {Q : QuasiBialgebra k H} {S S' : H →ₗ[k] H}
    {α β α' β' : H}
    (h : IsWeakQuasiAntipode Q.comul.toLinearMap Q.counit.toLinearMap Q.associator.val
      Q.associator⁻¹.val S α β)
    (h' : IsWeakQuasiAntipode Q.comul.toLinearMap Q.counit.toLinearMap Q.associator.val
      Q.associator⁻¹.val S' α' β') :
    ∃! u : Hˣ, (∀ a : H, S' a = u * S a * ((u⁻¹ : Hˣ) : H)) ∧ α' = u * α ∧
      β' = β * ((u⁻¹ : Hˣ) : H) :=
  ((isWeakQuasiAntipode_quasiBialgebra_iff Q S α β).1 h).1.existsUnique_unit
    ((isWeakQuasiAntipode_quasiBialgebra_iff Q S' α' β').1 h').1

end Quasi

section HopfAlgebra

variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- On a Hopf algebra, with `φ = ϕ = 1`, the antipodes are the triples `(u S(·) u⁻¹, u, u⁻¹)`
for the antipode `S` of the Hopf algebra and an invertible element `u`, and there are none
unless `S` is bijective. -/
theorem isWeakQuasiAntipode_hopfAlgebra_iff (S' : H →ₗ[k] H) (α' β' : H) :
    IsWeakQuasiAntipode (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) Coalgebra.counit 1 1 S' α' β' ↔
      Function.Bijective (HopfAlgebra.antipode k (A := H)) ∧ ∃ u : Hˣ,
        S' = LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ
          HopfAlgebra.antipode k ∧ α' = u ∧ β' = ((u⁻¹ : Hˣ) : H) := by
  have h := isWeakQuasiAntipode_quasiBialgebra_iff (QuasiBialgebra.ofBialgebra k H) S' α' β'
  have h1 : ((QuasiBialgebra.ofBialgebra k H).associator⁻¹ : ((H ⊗[k] H) ⊗[k] H)ˣ).val = 1 := by
    simp [QuasiBialgebra.ofBialgebra]
  rw [h1] at h
  rw [← QuasiBialgebra.isAntipode_ofBialgebra_iff]
  refine h.trans ⟨fun ⟨ha, hb⟩ => ⟨?_, ha⟩, fun ⟨hb, ha⟩ => ⟨ha, ?_⟩⟩
  · exact (ha.bijective_iff (QuasiBialgebra.isAntipode_ofBialgebra k H)).2 hb
  · exact ((QuasiBialgebra.isAntipode_ofBialgebra k H).bijective_iff ha).2 hb

/-- The antipode of a Hopf algebra, when it is bijective, is an antipode with `α = β = 1`. -/
theorem isWeakQuasiAntipode_hopfAlgebra
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    IsWeakQuasiAntipode (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) Coalgebra.counit 1 1
      (HopfAlgebra.antipode k) 1 1 :=
  (isWeakQuasiAntipode_hopfAlgebra_iff k H _ 1 1).2
    ⟨hS, 1, LinearMap.ext fun a => by simp, by simp, by simp⟩

/-- On a Hopf algebra, an antipode with `α = 1` is the antipode of the Hopf algebra, with
`β = 1`. -/
theorem IsWeakQuasiAntipode.eq_antipode {S' : H →ₗ[k] H} {β' : H}
    (h : IsWeakQuasiAntipode (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) Coalgebra.counit 1 1 S' 1 β') :
    S' = HopfAlgebra.antipode k ∧ β' = 1 := by
  obtain ⟨-, u, rfl, h1, rfl⟩ := (isWeakQuasiAntipode_hopfAlgebra_iff k H S' 1 β').1 h
  have hu : u = 1 := Units.ext h1.symm
  subst hu
  exact ⟨LinearMap.ext fun a => by simp, by simp⟩

/-- The group algebra `k[G]` with `Δ g = g ⊗ g`, `ε g = 1` and `φ = ϕ = 1` has the antipode
`(S, 1, 1)` with `S g = g⁻¹`. -/
theorem isWeakQuasiAntipode_monoidAlgebra (G : Type w) [Group G] :
    IsWeakQuasiAntipode (Coalgebra.comul : MonoidAlgebra k G →ₗ[k] _) Coalgebra.counit 1 1
      (HopfAlgebra.antipode k) 1 1 := by
  refine isWeakQuasiAntipode_hopfAlgebra k _ (Function.Involutive.bijective fun x => ?_)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g a => simp

end HopfAlgebra

section Cocycle

variable {k : Type u} [CommRing k] [Nontrivial k] {G : Type v} [Fintype G] [DecidableEq G]
  [Group G]

/-- The function algebra of a finite group `G` with `(Δ f)(a, b) = f(ab)`, `ε f = f(1)` and the
associator given by a normalised 3-cocycle `ω`: the triple `(S, α, β)` with `S f = f ∘ (·)⁻¹`
is an antipode exactly when `α(g) β(g) = ω(g, g⁻¹, g)⁻¹` for all `g`. -/
theorem isWeakQuasiAntipode_ofCocycle_iff (ω : G → G → G → kˣ) (hω) (hn) (α β : G → k) :
    IsWeakQuasiAntipode (QuasiBialgebra.ofCocycle ω hω hn).comul.toLinearMap
      (QuasiBialgebra.ofCocycle ω hω hn).counit.toLinearMap
      (QuasiBialgebra.ofCocycle ω hω hn).associator.val
      (QuasiBialgebra.ofCocycle ω hω hn).associator⁻¹.val
      (QuasiBialgebra.funPull k fun g : G => g⁻¹).toLinearMap α β ↔
      ∀ g, α g * β g = ((ω g g⁻¹ g)⁻¹ : kˣ) := by
  rw [isWeakQuasiAntipode_quasiBialgebra_iff, QuasiBialgebra.isAntipode_inv_iff]
  refine and_iff_left (Function.Involutive.bijective fun f => ?_)
  funext g
  simp [QuasiBialgebra.funPull]

/-- On the function algebra of the group of order two with the associator that is `-1` at
`(-1, -1, -1)` and `1` elsewhere, the triple `(id, α, 1)` with `α(1) = 1` and `α(-1) = -1` is an
antipode. -/
theorem isWeakQuasiAntipode_sign :
    IsWeakQuasiAntipode (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).associator.val
      (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val LinearMap.id
      (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1 :=
  (isWeakQuasiAntipode_quasiBialgebra_iff _ _ _ _).2
    ⟨QuasiBialgebra.isAntipode_sign, Function.bijective_id⟩

/-- On the same algebra the triple `(id, 1, 1)`, the antipode for the associator `1`, is not an
antipode when `-1 ≠ 1` in `k`. -/
theorem not_isWeakQuasiAntipode_sign_id (h : (-1 : k) ≠ 1) :
    ¬ IsWeakQuasiAntipode (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).associator.val
      (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val LinearMap.id 1 1 := fun hA =>
  QuasiBialgebra.not_isAntipode_sign_id h ((isWeakQuasiAntipode_quasiBialgebra_iff _ _ _ _).1 hA).1

end Cocycle

section Truncated

variable {k : Type u} [CommRing k]

/-- The algebra `k × M₂(k)` with the coproduct
`Δ(a, m) = a (e₀ ⊗ e₀ + p ⊗ p) + e₀ ⊗ (0, m) + (0, m) ⊗ e₀`, where `e₀ = (1, 0)` and
`p = (0, E₁₁)`, the counit `ε(a, m) = a`, the associator `Truncated.assoc c` and its
quasi-inverse `Truncated.assocInv c` for a scalar `c` with `c² = 1` satisfies the laws that the
source lists for a weak quasi-Hopf algebra: `Δ` is multiplicative and counital, `Δ(1) ≠ 1 ⊗ 1`,
`φ (Δ ⊗ id)(Δ ξ) = (id ⊗ Δ)(Δ ξ) φ`, `φ φ⁻¹ = (id ⊗ Δ)(Δ 1)`, `φ⁻¹ φ = (Δ ⊗ id)(Δ 1)` and
`(id ⊗ ε ⊗ id)(φ) = Δ(1)`; here `Truncated.comulLeft` is `(Δ ⊗ id) ∘ Δ` and
`Truncated.comulRight` is `(id ⊗ Δ) ∘ Δ`. The transposition `S(a, m) = (a, mᵀ)` with
`α = (1, E₁₁)` and `β = (1, c E₁₁)` is an antipode of it, and `α` is not invertible. -/
theorem isWeakQuasiAntipode_truncated [Nontrivial k] {c : k} (hc : c * c = 1) :
    (∀ x y : Truncated.Alg k, Truncated.comul (x * y) = Truncated.comul x * Truncated.comul y) ∧
    (∀ x : Truncated.Alg k,
      TensorProduct.lid k _ (Truncated.counit.rTensor _ (Truncated.comul x)) = x) ∧
    (∀ x : Truncated.Alg k,
      TensorProduct.rid k _ (Truncated.counit.lTensor _ (Truncated.comul x)) = x) ∧
    Truncated.comul (1 : Truncated.Alg k) ≠ 1 ∧
    (∀ x : Truncated.Alg k, Truncated.assoc c * Truncated.comulLeft x =
      Truncated.comulRight x * Truncated.assoc c) ∧
    Truncated.assoc c * Truncated.assocInv c = Truncated.comulRight 1 ∧
    Truncated.assocInv c * Truncated.assoc c = Truncated.comulLeft 1 ∧
    (TensorProduct.rid k _).toLinearMap.rTensor _
      ((Truncated.counit.lTensor _).rTensor _ (Truncated.assoc c)) =
        Truncated.comul (1 : Truncated.Alg k) ∧
    IsWeakQuasiAntipode Truncated.comul Truncated.counit (Truncated.assoc c)
      (Truncated.assocInv c) Truncated.antipode Truncated.α (Truncated.β c) ∧
    ¬ IsUnit (Truncated.α : Truncated.Alg k) :=
  ⟨Truncated.comul_mul, Truncated.counit_comul, Truncated.comul_counit, Truncated.comul_one_ne,
    Truncated.assoc_mul_comulLeft c, Truncated.assoc_mul_assocInv hc,
    Truncated.assocInv_mul_assoc hc, Truncated.counit_mid_assoc c,
    ⟨Truncated.antipode_bijective, Truncated.antipode_mul, Truncated.antipode_alpha,
      Truncated.antipode_beta c, Truncated.antipode_assoc hc, Truncated.antipode_assocInv hc⟩,
    Truncated.not_isUnit_α⟩

/-- In that example the third and fourth laws see the scalars, each its own tensor: with the
tensor `Truncated.assoc c` in the place of the associator, `Truncated.assocInv d` in the place
of its quasi-inverse and `β = (1, b E₁₁)`, the triple `(S, α, β)` is an antipode exactly when
`c b = 1` and `d b = 1`. So for `c = d = -1` the element `β = (1, E₁₁)`, which serves for
`c = d = 1`, fails. -/
theorem isWeakQuasiAntipode_truncated_iff (c d b : k) :
    IsWeakQuasiAntipode Truncated.comul Truncated.counit (Truncated.assoc c)
      (Truncated.assocInv d) Truncated.antipode Truncated.α (Truncated.β b) ↔
      c * b = 1 ∧ d * b = 1 := by
  have key : ∀ a : k, (Truncated.e₀ + a • Truncated.ι 1 : Truncated.Alg k) = 1 ↔ a = 1 := by
    intro a
    constructor
    · intro h
      have h2 := congrArg (fun x : Truncated.Alg k => x.2 0 0) h
      simpa using h2
    · intro h
      rw [h, one_smul, ← Truncated.one_eq]
  constructor
  · intro h
    have h3 := h.assoc_eq_one
    have h4 := h.assocInv_eq_one
    rw [Truncated.mulInsertThree_assoc, key] at h3
    rw [Truncated.mulInsertThree_assocInv, key] at h4
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    refine ⟨Truncated.antipode_bijective, Truncated.antipode_mul, Truncated.antipode_alpha,
      Truncated.antipode_beta b, ?_, ?_⟩
    · rw [Truncated.mulInsertThree_assoc, key, h3]
    · rw [Truncated.mulInsertThree_assocInv, key, h4]

end Truncated

section Character

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- Bijectivity of the map is part of the notion and does not follow from the other laws. For a
character `χ` of an algebra `H` take `Δ ξ = χ(ξ) 1 ⊗ 1`, `ε = χ`, `φ = ϕ = 1`, `S ξ = χ(ξ) 1`
and `α = β = 1`: the map `S` reverses products and the four laws hold, and the triple is an
antipode exactly when `χ` is bijective. -/
theorem isWeakQuasiAntipode_character_iff (χ : H →ₐ[k] k) :
    IsWeakQuasiAntipode (χ.toLinearMap.smulRight (1 : H ⊗[k] H)) χ.toLinearMap 1 1
      (Algebra.linearMap k H ∘ₗ χ.toLinearMap) 1 1 ↔ Function.Bijective χ := by
  have hS : ∀ a : H, (Algebra.linearMap k H ∘ₗ χ.toLinearMap) a = χ a • (1 : H) := fun a => by
    simp [Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Bijective (Algebra.linearMap k H ∘ₗ χ.toLinearMap) ↔
      Function.Bijective χ := by
    have hχ : Function.Surjective χ := fun c => ⟨algebraMap k H c, by simp⟩
    constructor
    · intro hb
      refine ⟨fun a b hab => hb.1 ?_, hχ⟩
      rw [hS, hS, hab]
    · intro hb
      refine ⟨fun a b hab => hb.1 ?_, fun y => ?_⟩
      · have := congrArg χ hab
        simpa [hS] using this
      · obtain ⟨a, ha⟩ := hb.2 (χ y)
        refine ⟨a, hb.1 ?_⟩
        rw [hS, map_smul, ha]
        simp
  rw [← hinj]
  constructor
  · exact fun h => h.bijective
  · intro hb
    refine ⟨hb, fun a b => ?_, fun ξ => ?_, fun ξ => ?_, ?_, ?_⟩
    · simp [hS, mul_smul]
    · simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.TensorProduct.one_def]
    · simp [Algebra.TensorProduct.one_def]

end Character

end Hopf
