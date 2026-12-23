/-
Forms weighted by an element of a group algebra acting by isometries.
-/
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Mathlib.RepresentationTheory.Basic

/-!
# Weighted forms of a group of isometries

Let a finite commutative group `G` act by isometries of a symmetric form `B`.  An element `w` of
the group algebra with `w g⁻¹ = w g` acts by a self-adjoint operator, and gives the symmetric form
`B_w x y = B x (w y)`; for invertible `w` an invariant subspace has the same orthogonal for `B_w`
as for `B`.  The signatures of the forms `B_w` carry the signatures on the eigenspaces of the
action.

## Main definitions

* `LinearMap.BilinForm.weighted B ρ w`: the form `B_w`.
* `MonoidAlgebra.circulantForm w`: the form on `ℚ[G]` with matrix `w (g⁻¹ h)`.

## Main results

* `LinearMap.BilinForm.weighted_isSymm`, `weighted_nondegenerate`, `orthogonal_weighted`.
* `LinearMap.BilinForm.signatureOn_weighted_iSup_translates`: a subspace whose translates are
  orthogonal to each other.
-/

open QuadraticMap Module MonoidAlgebra

noncomputable section

variable {G : Type*} [CommGroup G]

/-- A subspace invariant under the group is invariant under the group algebra. -/
theorem Representation.asAlgebraHom_mem_of_invariant {k V : Type*} [CommSemiring k]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) {A : Submodule k V}
    (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (w : k[G]) {x : V} (hx : x ∈ A) : ρ.asAlgebraHom w x ∈ A := by
  induction w using MonoidAlgebra.induction_on with
  | of g => rw [MonoidAlgebra.of_apply, ρ.asAlgebraHom_single_one]; exact hA g x hx
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r a ha => rw [map_smul, LinearMap.smul_apply]; exact A.smul_mem r ha

namespace LinearMap.BilinForm

variable {H : Type*} [AddCommGroup H] [Module ℚ H] (B : LinearMap.BilinForm ℚ H)
  (ρ : Representation ℚ G H)

/-- The form `B_w x y = B x (w y)`. -/
def weighted (w : ℚ[G]) : LinearMap.BilinForm ℚ H := B.compl₂ (ρ.asAlgebraHom w)

/-- The value of a weighted form. -/
theorem weighted_apply (w : ℚ[G]) (x y : H) : B.weighted ρ w x y = B x (ρ.asAlgebraHom w y) := rfl

/-- The weight `1` gives the form itself. -/
theorem weighted_one : B.weighted ρ 1 = B := by
  ext x y
  simp [weighted_apply]

variable {B ρ}

/-- The adjoint of a group element is its inverse. -/
theorem apply_rep_eq_inv (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (g : G) (x y : H) :
    B x (ρ g y) = B (ρ g⁻¹ x) y := by
  rw [← hρ g⁻¹ x (ρ g y), ρ.inv_self_apply]

/-- The adjoint of the operator of `w` is that of the reflected weight. -/
theorem apply_asAlgebraHom (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (w : ℚ[G]) (x y : H) :
    B x (ρ.asAlgebraHom w y) = B (ρ.asAlgebraHom (w.mapDomain (·⁻¹)) x) y := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ρ.asAlgebraHom_single_one,
      ρ.asAlgebraHom_single_one, apply_rep_eq_inv hρ]
  | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
  | smul r a ha => simp [MonoidAlgebra.mapDomain_smul, ha]

/-- An even weight gives a symmetric form. -/
theorem weighted_isSymm (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]}
    (hw : w.mapDomain (·⁻¹) = w) : (B.weighted ρ w).IsSymm := ⟨fun x y => by
  rw [weighted_apply, weighted_apply, apply_asAlgebraHom hρ, hw, hB.eq]⟩

/-- An invertible weight keeps the orthogonal of an invariant subspace. -/
theorem orthogonal_weighted (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hu : IsUnit w)
    (hw : w.mapDomain (·⁻¹) = w) {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    (B.weighted ρ w).orthogonal A = B.orthogonal A := by
  obtain ⟨u, rfl⟩ := hu
  have hinv : ∀ x, ρ.asAlgebraHom (u : ℚ[G]) (ρ.asAlgebraHom ((u⁻¹ : (ℚ[G])ˣ) : ℚ[G]) x) = x :=
    fun x => by rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one]; rfl
  ext y
  refine ⟨fun hy x hx => ?_, fun hy x hx => ?_⟩
  · have h1 : B (ρ.asAlgebraHom ((u⁻¹ : (ℚ[G])ˣ) : ℚ[G]) x) (ρ.asAlgebraHom (u : ℚ[G]) y) = 0 :=
      hy _ (ρ.asAlgebraHom_mem_of_invariant hA _ hx)
    rwa [apply_asAlgebraHom hρ, hw, hinv] at h1
  · show B x (ρ.asAlgebraHom (u : ℚ[G]) y) = 0
    rw [apply_asAlgebraHom hρ, hw]
    exact hy _ (ρ.asAlgebraHom_mem_of_invariant hA _ hx)

/-- An invertible even weight keeps the form nondegenerate. -/
theorem weighted_nondegenerate (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hu : IsUnit w)
    (hw : w.mapDomain (·⁻¹) = w) : (B.weighted ρ w).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (weighted_isSymm hB hρ hw).isRefl).2 fun x hx => ?_
  have h : x ∈ (B.weighted ρ w).orthogonal ⊤ := fun y _ => by
    show B.weighted ρ w y x = 0
    rw [(weighted_isSymm hB hρ hw).eq]
    exact hx y
  rw [orthogonal_weighted hρ hu hw fun _ _ _ => Submodule.mem_top] at h
  exact hnd.1 x fun y => by rw [hB.eq]; exact h y Submodule.mem_top

end LinearMap.BilinForm

namespace MonoidAlgebra

variable [Fintype G]

/-- The form on the functions on `G` with matrix `(g, h) ↦ w (g⁻¹ h)`. -/
def circulantForm (w : ℚ[G]) : LinearMap.BilinForm ℚ (G → ℚ) :=
  ∑ g, ∑ h, w.coeff (g⁻¹ * h) • (LinearMap.proj g).smulRight (LinearMap.proj h)

/-- The value of the circulant form. -/
theorem circulantForm_apply (w : ℚ[G]) (x y : G → ℚ) :
    circulantForm w x y = ∑ g, ∑ h, w.coeff (g⁻¹ * h) * (x g * y h) := by
  simp [circulantForm]

omit [CommGroup G] in
/-- An element of the group algebra is the sum of its terms. -/
theorem sum_single_eq (w : ℚ[G]) : ∑ g, MonoidAlgebra.single g (w.coeff g) = w := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]

end MonoidAlgebra

namespace LinearMap.BilinForm

variable [Fintype G] {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
  {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H}

omit [FiniteDimensional ℚ H] in
/-- The weighted value of translates of vectors with orthogonal translates. -/
theorem weighted_translates (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (w : ℚ[G]) {x y : H}
    (horth : ∀ g : G, g ≠ 1 → B x (ρ g y) = 0) (g h : G) :
    B.weighted ρ w (ρ g x) (ρ h y) = w.coeff (g * h⁻¹) * B x y := by
  classical
  rw [weighted_apply]
  conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
  simp only [map_sum, LinearMap.sum_apply, ρ.asAlgebraHom_single, LinearMap.smul_apply,
    map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (g * h⁻¹) (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, hρ]
  · rw [← Module.End.mul_apply, ← map_mul, apply_rep_eq_inv hρ, ← Module.End.mul_apply, ← map_mul,
      ← hρ ((g⁻¹ * (k * h))), ← Module.End.mul_apply, ← map_mul]
    refine mul_eq_zero_of_right _ ?_
    have h1 : (g⁻¹ * (k * h)) * ((k * h)⁻¹ * g) = 1 := by
      rw [show g⁻¹ * (k * h) * ((k * h)⁻¹ * g) = g⁻¹ * ((k * h) * (k * h)⁻¹) * g by
        simp only [mul_assoc], mul_inv_cancel, mul_one, inv_mul_cancel]
    rw [h1, map_one, Module.End.one_apply]
    exact horth _ fun e => hk (by
      rw [inv_mul_eq_one] at e
      rw [e, mul_inv_cancel_right])

/-- **A subspace with orthogonal translates.**  If `A₀` is orthogonal to its translates by the
elements other than `1`, the signature of the weighted form on the sum of the translates is that
of the circulant form times that of `B` on `A₀`. -/
theorem signatureOn_weighted_iSup_translates (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w)
    {A₀ : Submodule ℚ H} (horth : ∀ g : G, g ≠ 1 → ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0) :
    (B.weighted ρ w).signatureOn (⨆ g, A₀.map (ρ g)) =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ * B.signatureOn A₀ := by
  classical
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hCs : (MonoidAlgebra.circulantForm w).IsSymm := ⟨fun x y => by
    rw [MonoidAlgebra.circulantForm_apply, MonoidAlgebra.circulantForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    rw [show h⁻¹ * g = (g⁻¹ * h)⁻¹ by rw [mul_inv_rev, inv_inv]]
    conv_lhs => rw [← hw]
    show Finsupp.mapDomain (·⁻¹) w.coeff _ * _ = _
    rw [Finsupp.mapDomain_apply inv_injective]
    ring⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hCs)
  have hA₀ : (B.restrict A₀).IsSymm := ⟨fun x y => hB.eq (x : H) y⟩
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hA₀)
  set Bw := B.weighted ρ w
  set A := ⨆ g, A₀.map (ρ g)
  have hws : Bw.IsSymm := weighted_isSymm hB hρ hw
  have htr : ∀ (x y : A₀) (a b : G → ℚ),
      Bw (∑ g, a g • ρ g⁻¹ (x : H)) (∑ g, b g • ρ g⁻¹ (y : H)) =
        MonoidAlgebra.circulantForm w a b * B x y := by
    intro x y a b
    rw [MonoidAlgebra.circulantForm_apply, Finset.sum_mul]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [weighted_translates hρ w (fun k hk => horth k hk x x.2 y y.2), inv_inv]
    ring
  let vec : Fin (finrank ℚ A₀) × Fin (finrank ℚ (G → ℚ)) → A := fun p =>
    ⟨∑ g, v p.2 g • ρ g⁻¹ (e p.1 : H), Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem g⁻¹ (Submodule.mem_map_of_mem (e p.1).2))⟩
  set Q := Bw.toQuadraticMap.restrict A
  have hval : ∀ p, Q (vec p) =
      MonoidAlgebra.circulantForm w (v p.2) (v p.2) * B.restrict A₀ (e p.1) (e p.1) :=
    fun p => htr _ _ _ _
  have hpol : ∀ p q, p ≠ q → QuadraticMap.polar Q (vec p) (vec q) = 0 := fun p q hpq => by
    show Bw ((vec p : H) + vec q) ((vec p : H) + vec q) - Bw (vec p : H) (vec p : H) -
      Bw (vec q : H) (vec q : H) = 0
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hws.eq (vec q : H) (vec p : H)]
    have h0 : Bw (vec p : H) (vec q : H) = 0 := by
      rw [htr]
      by_cases h1 : p.1 = q.1
      · rw [show MonoidAlgebra.circulantForm w (v p.2) (v q.2) = 0 from
          hv fun h2 => hpq (Prod.ext h1 h2), zero_mul]
      · rw [show B (e p.1 : H) (e q.1 : H) = 0 from he h1, mul_zero]
    rw [h0]
    ring
  have hspan : ∀ x : A, ∃ c : _ → ℚ, x - ∑ p, c p • vec p ∈ Q.radical := by
    intro x
    have hle : A ≤ (Submodule.span ℚ (Set.range vec)).map A.subtype := by
      refine iSup_le fun g => ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : Fin _ → ℚ, ∑ i, c i • v i = Pi.single g⁻¹ (1 : ℚ) :=
        ⟨fun i => v.repr (Pi.single g⁻¹ 1) i, v.sum_repr _⟩
      refine ⟨∑ i, ∑ j, (e.repr ⟨a, ha⟩ i * c j) • vec (i, j), Submodule.sum_mem _ fun i _ =>
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
      rw [map_sum]
      simp only [map_sum, map_smul, Submodule.coe_subtype, vec, Finset.smul_sum, smul_smul]
      calc ∑ i, ∑ j, ∑ k, (e.repr ⟨a, ha⟩ i * c j * v j k) • ρ k⁻¹ (e i : H)
          = ∑ i, ∑ k, ((∑ j, c j • v j) k * e.repr ⟨a, ha⟩ i) • ρ k⁻¹ (e i : H) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_smul, Finset.sum_apply, Finset.sum_mul]
            simp only [Pi.smul_apply, smul_eq_mul]
            exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) rfl
        _ = ρ g a := by
            rw [hc]
            rw [Finset.sum_comm, Finset.sum_eq_single g⁻¹ (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [Pi.single_eq_same, one_mul, inv_inv, ← map_smul, ← map_sum]
            have := congrArg (Subtype.val) (e.sum_repr ⟨a, ha⟩)
            rw [Submodule.coe_sum] at this
            simpa using congrArg (ρ g) this
    obtain ⟨y, hy, hyx⟩ := hle x.2
    obtain rfl : y = x := Subtype.ext hyx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
    exact ⟨c, by rw [hc, sub_self]; exact Submodule.zero_mem _⟩
  -- the signature of a form is read off an orthogonal spanning family
  have hC : (MonoidAlgebra.circulantForm w).signatureOn ⊤ =
      ∑ j, ((SignType.sign (MonoidAlgebra.circulantForm w (v j) (v j)) : SignType) : ℤ) := by
    rw [← signatureOn_eq_sum_sign _ hCs (fun j => ⟨v j, Submodule.mem_top⟩)
      (fun i j hij => hv hij) fun x => ⟨v.repr x.1, Subtype.ext (by simp [v.sum_repr])⟩]
  have hA : B.signatureOn A₀ = ∑ i, ((SignType.sign (B (e i : H) (e i)) : SignType) : ℤ) :=
    signatureOn_eq_sum_sign _ hB e (fun i j hij => he hij) fun x => ⟨e.repr x, e.sum_repr x⟩
  have hW : Bw.signatureOn A = ∑ p, ((SignType.sign (Q (vec p)) : SignType) : ℤ) :=
    signatureOn_eq_sum_sign_of_span _ A vec hpol hspan
  rw [hW, hC, hA, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hval, sign_mul, SignType.coe_mul]; rfl

end LinearMap.BilinForm
