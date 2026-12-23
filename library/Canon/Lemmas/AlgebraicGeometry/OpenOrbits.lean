/-
Finitely many orbits of the unit group of a finite-dimensional algebra on a stable set of zeros
of a polynomial map, when the tangent maps of the orbit maps are surjective.
-/
import Canon.Lemmas.AlgebraicGeometry.PolyMap
import Canon.Lemmas.RingTheory.OpenOrbit
import Canon.Lemmas.RingTheory.UnitGroupRing

/-!
# Finitely many orbits from surjectivity on tangent spaces

Let `k` be an algebraically closed field, `p : E → F` a polynomial map between
finite-dimensional spaces, `M` a finite-dimensional algebra whose units act on a subset `Ξ` of
the zero set of `p` through a polynomial map `a : M × M × E → E`, `u • x = a (u, u⁻¹, x)`.
If at every point `x` of `Ξ` each vector in the kernel of the derivative of `p` is the
derivative of the orbit map at `1` in some direction `η` of `M`, then `Ξ` is a union of
finitely many orbits: `PolyMap.finite_orbits_of_tangent_surjective`.

The proof passes to coordinates.  The zero scheme of `p` has the coordinate ring
`k[E] / (p)`, the unit group of `M` the coordinate ring `OpenOrbit.UnitRing`, and the orbit
map of a point of `Ξ` is a homomorphism between them, to which
`OpenOrbit.exists_finset_forall_eq_comp` applies.
-/

open MvPolynomial

namespace PolyMap

variable {k : Type*} [Field k] {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F]
  [Module k F]

section Coordinates

variable {ι κ : Type*} (bE : Module.Basis ι k E) (bF : Module.Basis κ k F)

/-- A polynomial map is given by polynomials in the coordinates of bases. -/
theorem IsPolyMap.exists_eval [Fintype ι] {p : E → F} (hp : IsPolyMap k p) :
    ∃ P : κ → MvPolynomial ι k, ∀ v c, bF.repr (p v) c = eval (fun i => bE.repr v i) (P c) := by
  choose P hP using fun c => exists_eval_of_mem_polyFun bE (hp (bF.coord c))
  exact ⟨P, fun v c => hP c v⟩

/-- The coordinate polynomials of a polynomial map at a point of the dual numbers give the
coordinates of the value and of the derivative. -/
theorem HasPolyDeriv.aeval_dualNumber [Infinite k] [Fintype ι] {p : E → F}
    {P : κ → MvPolynomial ι k}
    (hP : ∀ v c, bF.repr (p v) c = eval (fun i => bE.repr v i) (P c)) {x : E} {L : E →ₗ[k] F}
    (h : HasPolyDeriv k p x L) (δ : E) (c : κ) :
    aeval (fun i => (TrivSqZeroExt.inl (bE.repr x i) + TrivSqZeroExt.inr (bE.repr δ i) :
      DualNumber k)) (P c) =
      TrivSqZeroExt.inl (bF.repr (p x) c) + TrivSqZeroExt.inr (bF.repr (L δ) c) := by
  have h' : HasPolyDeriv k (fun v => bF.coord c (p v)) x ((bF.coord c).comp L) :=
    ((bF.coord c).hasPolyDeriv (p x)).comp h
  have e : bF.repr (L δ) c = ∑ i, bE.repr δ i * eval (fun i => bE.repr x i) (pderiv i (P c)) :=
    (h'.eval_pderiv bE (fun v => hP v c) δ).symm.trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [OpenOrbit.aeval_dualNumber, ← hP x c, e]

/-- The point of the polynomial ring with the coordinates of a vector. -/
noncomputable def pointOf (v : E) : MvPolynomial ι k →ₐ[k] k :=
  aeval fun i => bE.repr v i

/-- The point of a vector evaluates a polynomial at the coordinates of the vector. -/
theorem pointOf_apply (v : E) (P : MvPolynomial ι k) :
    pointOf bE v P = eval (fun i => bE.repr v i) P :=
  rfl

/-- Distinct vectors give distinct points of the polynomial ring. -/
theorem pointOf_injective : Function.Injective (pointOf bE) := by
  intro v w h
  refine bE.ext_elem fun i => ?_
  have := AlgHom.congr_fun h (X i)
  simpa [pointOf] using this

end Coordinates

/-- **Finitely many orbits.**  Here `dp x` is the derivative of `p` at `x` and `da x` the
derivative of `a` at `(1, 1, x)`; the derivative of the orbit map `u ↦ a (u, u⁻¹, x)` at `1`
in the direction `η` is `da x (η, -η, 0)`. -/
theorem finite_orbits_of_tangent_surjective [IsAlgClosed k] [Module.Finite k E]
    [Module.Finite k F] {M : Type*} [Ring M] [Algebra k M] [Module.Finite k M]
    (p : E → F) (hp : IsPolyMap k p) (a : M × M × E → E) (ha : IsPolyMap k a)
    (Ξ : Set E) (hΞ : ∀ x ∈ Ξ, p x = 0) (h1 : ∀ x ∈ Ξ, a (1, 1, x) = x)
    (hmul : ∀ (u v : Mˣ), ∀ x ∈ Ξ,
      a (↑(u * v), ↑(u * v)⁻¹, x) = a (↑u, ↑u⁻¹, a (↑v, ↑v⁻¹, x)))
    (hmem : ∀ (u : Mˣ), ∀ x ∈ Ξ, a (↑u, ↑u⁻¹, x) ∈ Ξ)
    (dp : E → E →ₗ[k] F) (hdp : ∀ x ∈ Ξ, HasPolyDeriv k p x (dp x))
    (da : E → M × M × E →ₗ[k] E) (hda : ∀ x ∈ Ξ, HasPolyDeriv k a (1, 1, x) (da x))
    (H : ∀ x ∈ Ξ, ∀ δ, dp x δ = 0 → ∃ η : M, da x (η, -η, 0) = δ) :
    ∃ s : Finset E, ↑s ⊆ Ξ ∧ ∀ x ∈ Ξ, ∃ y ∈ s, ∃ u : Mˣ, a (↑u, ↑u⁻¹, y) = x := by
  let bE := Module.finBasis k E
  let bF := Module.finBasis k F
  let bM := Module.finBasis k M
  let bD := bM.prod (bM.prod bE)
  obtain ⟨P, hP⟩ := hp.exists_eval bE bF
  obtain ⟨Q, hQ⟩ := ha.exists_eval bD bE
  -- the coordinate ring of the zero scheme of `p`
  let J : Ideal (MvPolynomial (Fin (Module.finrank k E)) k) := Ideal.span (Set.range P)
  let mk := Ideal.Quotient.mkₐ k J
  have hmkP : ∀ c, mk (P c) = 0 := fun c =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨c, rfl⟩)
  -- the orbit maps, on the polynomial ring
  let S : E → Fin (Module.finrank k M) ⊕ Fin (Module.finrank k M) ⊕ Fin (Module.finrank k E) →
      OpenOrbit.UnitRing bM := fun v =>
    Sum.elim (OpenOrbit.genericCoord bM) (Sum.elim (OpenOrbit.genericInvCoord bM) fun i =>
      algebraMap k (OpenOrbit.UnitRing bM) (bE.repr v i))
  let φ₀ : E → MvPolynomial (Fin (Module.finrank k E)) k →ₐ[k] OpenOrbit.UnitRing bM := fun v =>
    aeval fun i => aeval (S v) (Q i)
  have hφ₀ : ∀ (u : Mˣ) (v : E),
      (OpenOrbit.unitPoint bM u).comp (φ₀ v) = pointOf bE (a (↑u, ↑u⁻¹, v)) := by
    intro u v
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [φ₀, AlgHom.coe_comp, Function.comp_apply, aeval_X, pointOf]
    rw [comp_aeval_apply, hQ, aeval_eq_eval]
    congr 2
    funext s
    rcases s with j | j | j
    · simp [S, bD, Module.Basis.prod_repr_inl]
    · simp [S, bD, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
    · simp [S, bD, Module.Basis.prod_repr_inr]
  -- they kill the equations of `p`, as the orbits lie in `Ξ`
  have hJ : ∀ v ∈ Ξ, ∀ f ∈ J, φ₀ v f = 0 := by
    intro v hv
    suffices h : J ≤ RingHom.ker (φ₀ v) from fun f hf => h hf
    refine Ideal.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    change φ₀ v (P c) = 0
    refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun y => ?_
    obtain ⟨u, rfl⟩ := OpenOrbit.exists_unitPoint_eq bM y
    have := AlgHom.congr_fun (hφ₀ u v) (P c)
    rw [AlgHom.comp_apply] at this
    rw [this, pointOf_apply, ← hP, hΞ _ (hmem u v hv)]
    simp
  let φ : Ξ → (MvPolynomial (Fin (Module.finrank k E)) k ⧸ J) →ₐ[k] OpenOrbit.UnitRing bM :=
    fun x => Ideal.Quotient.liftₐ J (φ₀ x) (hJ x x.2)
  have hφmk : ∀ x, (φ x).comp mk = φ₀ x := fun x => Ideal.Quotient.liftₐ_comp J _ _
  have horb : ∀ (x : Ξ) (u : Mˣ),
      ((OpenOrbit.unitPoint bM u).comp (φ x)).comp mk = pointOf bE (a (↑u, ↑u⁻¹, x)) := by
    intro x u
    rw [AlgHom.comp_assoc, hφmk x, hφ₀ u]
  have hone : ∀ x : Ξ, ((OpenOrbit.unitPoint bM 1).comp (φ x)).comp mk = pointOf bE x := by
    intro x
    rw [horb x 1]
    simp [h1 _ x.2]
  -- orbits that meet are equal
  have hE : ∀ x y : Ξ, ∀ h h' : OpenOrbit.UnitRing bM →ₐ[k] k,
      h.comp (φ x) = h'.comp (φ y) → ∃ h'' : OpenOrbit.UnitRing bM →ₐ[k] k,
        (OpenOrbit.unitPoint bM 1).comp (φ x) = h''.comp (φ y) := by
    intro x y h h' hh
    obtain ⟨u, rfl⟩ := OpenOrbit.exists_unitPoint_eq bM h
    obtain ⟨u', rfl⟩ := OpenOrbit.exists_unitPoint_eq bM h'
    have e1 : a (↑u, ↑u⁻¹, (x : E)) = a (↑u', ↑u'⁻¹, (y : E)) := by
      apply pointOf_injective bE
      rw [← horb x u, ← horb y u', hh]
    have e2 : (x : E) = a (↑(u⁻¹ * u'), ↑(u⁻¹ * u')⁻¹, (y : E)) := by
      rw [hmul u⁻¹ u' _ y.2, ← e1, ← hmul u⁻¹ u _ x.2]
      simp [h1 _ x.2]
    refine ⟨OpenOrbit.unitPoint bM (u⁻¹ * u'), Ideal.Quotient.algHom_ext k ?_⟩
    change ((OpenOrbit.unitPoint bM 1).comp (φ x)).comp mk = _
    rw [horb y, hone x, e2]
  -- the tangent maps of the orbit maps are surjective
  have hT : ∀ x : Ξ,
      ∀ ξ : (MvPolynomial (Fin (Module.finrank k E)) k ⧸ J) →ₐ[k] DualNumber k,
      (TrivSqZeroExt.fstHom k k k).comp ξ = (OpenOrbit.unitPoint bM 1).comp (φ x) →
      ∃ γ : OpenOrbit.UnitRing bM →ₐ[k] DualNumber k,
        (TrivSqZeroExt.fstHom k k k).comp γ = OpenOrbit.unitPoint bM 1 ∧
          γ.comp (φ x) = ξ := by
    intro x ξ hξ
    -- the tangent vector of `ξ`
    let δ : E := bE.equivFun.symm fun i => TrivSqZeroExt.snd (ξ (mk (X i)))
    have hξmk : ξ.comp mk = aeval fun i => (TrivSqZeroExt.inl (bE.repr (x : E) i) +
        TrivSqZeroExt.inr (bE.repr δ i) : DualNumber k) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [aeval_X, AlgHom.comp_apply]
      apply TrivSqZeroExt.ext
      · have h2 := AlgHom.congr_fun hξ (mk (X i))
        have h3 := AlgHom.congr_fun (hone x) (X i)
        rw [pointOf, aeval_X, AlgHom.comp_apply] at h3
        rw [AlgHom.comp_apply] at h2
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        rw [← h3, ← h2]
        rfl
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        rw [← bE.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hδ : dp x δ = 0 := by
      refine bF.ext_elem fun c => ?_
      have h2 := HasPolyDeriv.aeval_dualNumber bE bF hP (hdp _ x.2) δ c
      rw [← hξmk, AlgHom.comp_apply, hmkP, map_zero] at h2
      have h3 := congrArg TrivSqZeroExt.snd h2
      simpa using h3.symm
    obtain ⟨η, hη⟩ := H _ x.2 δ hδ
    refine ⟨OpenOrbit.tangentPoint bM η, OpenOrbit.fstHom_comp_tangentPoint bM η,
      Ideal.Quotient.algHom_ext k ?_⟩
    change ((OpenOrbit.tangentPoint bM η).comp (φ x)).comp mk = ξ.comp mk
    rw [AlgHom.comp_assoc, hφmk x, hξmk]
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [φ₀, AlgHom.coe_comp, Function.comp_apply, aeval_X]
    rw [comp_aeval_apply]
    have h2 := HasPolyDeriv.aeval_dualNumber bD bE hQ (hda _ x.2) (η, -η, 0) i
    rw [hη, h1 _ x.2] at h2
    rw [← h2]
    congr 2
    funext s
    rcases s with j | j | j
    · simp [S, bD, Module.Basis.prod_repr_inl]
    · simp [S, OpenOrbit.tangentPoint_genericInvCoord, bD, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr, sub_eq_add_neg]
    · simp [S, bD, Module.Basis.prod_repr_inr, TrivSqZeroExt.algebraMap_eq_inl]
  obtain ⟨s, hs⟩ := OpenOrbit.exists_finset_forall_eq_comp (OpenOrbit.unitPoint bM 1) φ hT hE
  classical
  refine ⟨s.image Subtype.val, ?_, fun x hx => ?_⟩
  · intro w hw
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact y.2
  · obtain ⟨y, hy, h, hxy⟩ := hs ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := OpenOrbit.exists_unitPoint_eq bM h
    refine ⟨y, Finset.mem_image_of_mem _ hy, u, ?_⟩
    apply pointOf_injective bE
    rw [← horb y u, ← hxy, hone]

end PolyMap
