import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.FiniteAdele.Linear

/-!
# The Tate module of a complex abelian variety

The rational Tate module `V_f A` of a complex abelian variety `A` is `H₁(A, ℚ) ⊗ 𝔸_f`.

## Main results

* `ComplementaryLemmas.FiniteAdele.isTateSystem_periodTateMap`: the periods of `A` modulo `n` are the
  points of order `n`.
* `ComplementaryLemmas.FiniteAdele.comparison`: the isomorphism `V_f A ≅ V ⊗ 𝔸_f` of an isomorphism
  `H₁(A, ℚ) ≅ V`.
* `ComplementaryLemmas.FiniteAdele.comparison_tateMap`: it is compatible with `End⁰(A)`.
* `ComplementaryLemmas.FiniteAdele.polarizationForm_eq`: it is compatible with the forms of a polarization.
* `ComplementaryLemmas.FiniteAdele.exists_level`: it lifts an isomorphism of the points of order `n` with
  the lattice of the periods modulo `n`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  IsDedekindDomain Module
open scoped FiniteAdeleRing TensorProduct

noncomputable section

namespace ComplementaryLemmas.FiniteAdele

/-- The geometric point over the complex numbers is the base. -/
theorem isIso_toUnit_complex : IsIso (toUnit (geometricPointOver ℂ)) := by
  have : IsIso ((Over.forget _).map (toUnit (geometricPointOver ℂ))) := by
    have e : (toUnit (geometricPointOver ℂ)).left =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (AlgebraicClosure ℂ))) :=
      (Category.comp_id _).symm.trans (Over.w (toUnit (geometricPointOver ℂ)))
    let f : CommRingCat.of ℂ ⟶ CommRingCat.of (AlgebraicClosure ℂ) :=
      CommRingCat.ofHom (algebraMap ℂ (AlgebraicClosure ℂ))
    have : IsIso f := (ConcreteCategory.isIso_iff_bijective _).2
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := AlgebraicClosure ℂ))
    rw [Over.forget_map, e]
    exact inferInstanceAs (IsIso (Spec.map f))
  exact isIso_of_reflects_iso _ (Over.forget _)

section

variable {A : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]
  (E : ExponentialUniformization A)

/-- The periods of a complex abelian variety give all points of finite order. -/
theorem isTateSystem_periodTateMap : IsTateSystem (adelicTateModule A) (periodTateMap E) := by
  have hu := isIso_toUnit_complex
  have hexp (w : E.Lie) (n : ℕ+) : E.exp ((n : ℂ) • w) = (n : ℕ) • E.exp w := by
    rw [← map_nsmul, Nat.cast_smul_eq_nsmul]
  have hn (n : ℕ+) : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  refine ⟨fun _ => Iff.rfl, fun n l hl => ?_, fun n p hp => ?_⟩
  · have h0 : E.exp ((n : ℂ)⁻¹ • l.1) = 0 := by
      refine Additive.toMul.injective ((cancel_epi (toUnit (geometricPointOver ℂ))).1 ?_)
      exact hl.trans (MonObj.comp_one _).symm
    refine ⟨⟨(n : ℂ)⁻¹ • l.1, h0⟩, Subtype.ext ?_⟩
    change l.1 = (n : ℕ) • ((n : ℂ)⁻¹ • l.1)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (hn n)]
  · obtain ⟨w, hw⟩ := E.exp_surjective (.ofMul (inv (toUnit (geometricPointOver ℂ)) ≫ p))
    have h0 : E.exp ((n : ℂ) • w) = 0 := by
      rw [hexp, hw, ← ofMul_pow, ← MonObj.comp_pow, hp, MonObj.comp_one, ofMul_one]
    refine ⟨⟨(n : ℂ) • w, h0⟩, ?_⟩
    change toUnit (geometricPointOver ℂ) ≫ (E.exp ((n : ℂ)⁻¹ • (n : ℂ) • w)).toMul = p
    rw [inv_smul_smul₀ (hn n), hw, toMul_ofMul, IsIso.hom_inv_id_assoc]

/-- The periods of a complex abelian variety are a free group of finite rank. -/
theorem exists_periodBasis : ∃ r : ℕ, Nonempty (Basis (Fin r) ℤ E.torus.L) := by
  obtain ⟨⟨r, e, he, hL⟩, -⟩ := E.isFull
  exact ⟨r, ⟨(Basis.span (he.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hL)⟩⟩

end

section

variable {A : IsogenyCategory ℂ ℚ} (H : A.HodgeStructureH1) {V : Type*} [AddCommGroup V]
  [Module ℚ V] (e : H.H1 ≃ₗ[ℚ] V) {J : Type*} (c : Basis J ℤ H.uniformization.torus.L)

/-- The periods as vectors in `V`, through `e : H₁(A, ℚ) ≅ V`. -/
def periodMap : H.uniformization.torus.L →+ V :=
  AddMonoidHom.mk' (fun l => e ((1 : ℚ) ⊗ₜ[ℤ] l)) fun l l' => by
    rw [TensorProduct.tmul_add, map_add]

/-- A basis of the periods as a basis of `V`. -/
def rationalBasis : Basis J ℚ V := (c.baseChange ℚ).map e

/-- The members of the basis are periods. -/
theorem periodMap_apply (j : J) : periodMap H e (c j) = rationalBasis H e c j := by
  rw [rationalBasis, Basis.map_apply, Basis.baseChange_apply]
  rfl

variable [Finite J]

/-- The comparison of the rational Tate module with `V ⊗ 𝔸_f`. -/
def comparison : rationalAdelicTateModule A.toOver ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V :=
  tateEquiv (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)

/-- The comparison extends `e : H₁(A, ℚ) ≅ V`. -/
theorem comparison_apply (x : H.H1) :
    comparison H e c (H.comparison x) = (1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] e x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul q l =>
    have h := tateEquiv_apply (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)
      (periodMap H e) (periodMap_apply H e c) l
    rw [show q ⊗ₜ[ℤ] l = q • (1 : ℚ) ⊗ₜ[ℤ] l by rw [TensorProduct.smul_tmul', smul_eq_mul,
      _root_.mul_one],
      map_smul, map_smul, map_smul, TensorProduct.tmul_smul]
    exact congrArg (q • ·) h

/-- The Tate module without fractions is the lattice of the periods. -/
theorem exists_tmul_eq_iff_comparison (x : rationalAdelicTateModule A.toOver) :
    (∃ t, (1 : ℚ) ⊗ₜ[ℤ] t = x) ↔ comparison H e c x ∈ AddSubgroup.closure
      {x | ∃ a : 𝔸ᶠ[ℤ, ℚ], (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧
        ∃ v ∈ (periodMap H e).range, a ⊗ₜ[ℚ] v = x} :=
  exists_tmul_eq_iff _ c _ _ (periodMap_apply H e c) x

/-- The comparison is continuous on the Tate module without fractions. -/
theorem continuous_comparison :
    @Continuous _ _ _ (moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))
      fun t : adelicTateModule A.toOver =>
        comparison H e c ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t) := by
  let : TopologicalSpace (geometricPointOver ℂ ⟶ A.toOver) := ⊥
  have : DiscreteTopology (geometricPointOver ℂ ⟶ A.toOver) := ⟨rfl⟩
  exact continuous_tateEquiv (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)

/-- A morphism of the isogeny category has a multiple which is a homomorphism. -/
theorem exists_nsmul_tateMap {A B : IsogenyCategory ℂ ℚ} (u : A ⟶ B) :
    ∃ N : ℕ+, ∀ t, ∃ t', (N : ℕ) • IsogenyCategory.tateMap u ((1 : ℚ) ⊗ₜ[ℤ] t) =
      (1 : ℚ) ⊗ₜ[ℤ] t' := by
  obtain ⟨N, f, hf⟩ := exists_nsmul_eq_tmul (M := HomGroup A.toOver B.toOver) u
  refine ⟨N, fun t => ⟨.ofMul (adelicTateModule.map
    (IsMonHom.monoidHom f.hom (geometricPointOver ℂ)) t.toMul), ?_⟩⟩
  have h : (N : ℕ) • IsogenyCategory.tateMap u = IsogenyCategory.tateMap ((N : ℕ) • u) :=
    (map_nsmul _ _ _).symm
  rw [← LinearMap.smul_apply, h]
  refine (congrArg (fun v : A ⟶ B => IsogenyCategory.tateMap v ((1 : ℚ) ⊗ₜ[ℤ] t)) hf).trans ?_
  change (1 : ℚ) • (1 : ℚ) ⊗ₜ[ℤ] _ = _
  rw [one_smul]
  rfl

/-- The comparison carries the action of `End⁰(A)` on the Tate module to its action on
`H₁(A, ℚ) ⊗ 𝔸_f`. -/
theorem comparison_tateMap (u : End A) (g : V →ₗ[ℚ] V) (hg : ∀ x, e (H.endAction u x) = g (e x))
    (x : rationalAdelicTateModule A.toOver) :
    comparison H e c (IsogenyCategory.tateMap u x) =
      g.baseChange 𝔸ᶠ[ℤ, ℚ] (comparison H e c x) := by
  let b := (rationalBasis H e c).baseChange 𝔸ᶠ[ℤ, ℚ]
  obtain ⟨N, hN⟩ := exists_nsmul_tateMap u
  refine b.ext_elem fun j => ?_
  refine eq_apply_tateEquiv (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)
    (periodMap H e) (periodMap_apply H e c) ((b.coord j).restrictScalars ℚ ∘ₗ
      (comparison H e c).toLinearMap ∘ₗ IsogenyCategory.tateMap u) N (fun t => ?_)
    (b.coord j ∘ₗ g.baseChange 𝔸ᶠ[ℤ, ℚ]) (fun l => ?_) x
  · obtain ⟨t', ht'⟩ := hN t
    change _ * b.repr (comparison H e c (IsogenyCategory.tateMap u _)) j ∈ integralSubring
    rw [← nsmul_eq_mul, ← Finsupp.smul_apply, ← map_nsmul, ← map_nsmul, ht']
    refine (congrArg (· ∈ integralSubring) (repr_tateEquiv _ c _ t' j)).mpr (coord_mem _ c _ j)
  · have h : IsogenyCategory.tateMap u ((1 : ℚ) ⊗ₜ[ℤ] periodTateMap H.uniformization l) =
        H.comparison (H.endAction u ((1 : ℚ) ⊗ₜ[ℤ] l)) :=
      (H.comparison_endAction u ((1 : ℚ) ⊗ₜ[ℤ] l)).symm
    change b.repr (comparison H e c (IsogenyCategory.tateMap u _)) j = b.repr _ j
    rw [h, comparison_apply, hg]
    rfl

/-- The comparison carries the form of a polarization on the Tate module to its form on
`H₁(A, ℚ) ⊗ 𝔸_f`. -/
theorem polarizationForm_eq (N : NeronSeveri A) (w : N.WeilPairing) (p : ℚ ⊗[ℤ] N.carrier)
    (ψ : LinearMap.BilinForm ℚ V) (ω : AdelicTwist ℂ)
    (hψ : ∀ x y, N.polarizationForm w p (H.comparison x) (H.comparison y) = ψ (e x) (e y) • ω)
    (ε : AdelicTwist ℂ ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ])
    (hε : ∀ z, (∃ ζ, (1 : ℚ) ⊗ₜ[ℤ] ζ = z) → ∀ v, ε z v ∈ v.adicCompletionIntegers ℚ)
    (x y : rationalAdelicTateModule A.toOver) : ε (N.polarizationForm w p x y) =
      ε ω * ψ.baseChange 𝔸ᶠ[ℤ, ℚ] (comparison H e c x) (comparison H e c y) := by
  have hw (t : Additive (adelicTateModule A.toOver))
      (t' : Additive (adelicTateModule N.dual.toOver)) :
      ε (w.toLinearMap ((1 : ℚ) ⊗ₜ[ℤ] t) ((1 : ℚ) ⊗ₜ[ℤ] t')) ∈ integralSubring := by
    obtain ⟨ζ, hζ, -⟩ := w.exists_isWeilValue t.toMul t'.toMul
    exact hε _ ⟨.ofMul ζ, hζ.symm⟩
  have h1 (x : rationalAdelicTateModule A.toOver) (y : H.H1) :
      ε (N.polarizationForm w p x (H.comparison y)) =
        (ε ω • (ψ.baseChange 𝔸ᶠ[ℤ, ℚ]).flip ((1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] e y)) (comparison H e c x) := by
    obtain ⟨M, t', ht'⟩ := exists_nsmul_eq_tmul
      (IsogenyCategory.tateMap (N.homQ p) (H.comparison y))
    refine eq_apply_tateEquiv (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)
      (periodMap H e) (periodMap_apply H e c)
      (ε.toLinearMap ∘ₗ (N.polarizationForm w p).flip (H.comparison y)) M (fun t => ?_) _
      (fun l => ?_) x
    · change _ * ε (w.toLinearMap _ (IsogenyCategory.tateMap (N.homQ p) _)) ∈ integralSubring
      rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ht']
      exact hw t t'
    · change ε (N.polarizationForm w p (H.comparison ((1 : ℚ) ⊗ₜ[ℤ] l)) _) =
        ε ω • ψ.baseChange 𝔸ᶠ[ℤ, ℚ] ((1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] e ((1 : ℚ) ⊗ₜ[ℤ] l))
          ((1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] e y)
      rw [hψ, map_smul, LinearMap.BilinForm.baseChange_tmul, _root_.mul_one, smul_eq_mul,
        mul_smul_comm, _root_.mul_one]
  obtain ⟨M, t, ht⟩ := exists_nsmul_eq_tmul x
  obtain ⟨K, hK⟩ := exists_nsmul_tateMap (N.homQ p)
  refine eq_apply_tateEquiv (isTateSystem_periodTateMap H.uniformization) c (rationalBasis H e c)
    (periodMap H e) (periodMap_apply H e c) (ε.toLinearMap ∘ₗ N.polarizationForm w p x) (M * K)
    (fun t₁ => ?_) (ε ω • ψ.baseChange 𝔸ᶠ[ℤ, ℚ] (comparison H e c x)) (fun l => ?_) y
  · obtain ⟨t', ht'⟩ := hK t₁
    have h := hw t t'
    rw [← ht, ← ht', map_nsmul, map_nsmul, map_nsmul w.toLinearMap, LinearMap.smul_apply, map_nsmul,
      smul_smul, nsmul_eq_mul, mul_comm (K : ℕ)] at h
    exact h
  · exact h1 x ((1 : ℚ) ⊗ₜ[ℤ] l)

include c in
/-- The periods embed into `V`. -/
theorem periodMap_injective : Function.Injective (periodMap H e) := fun l l' h =>
  c.ext_elem fun j => Int.cast_injective (α := ℚ) (by
    rw [← repr_apply c (rationalBasis H e c) _ (periodMap_apply H e c), h,
      repr_apply c (rationalBasis H e c) _ (periodMap_apply H e c)])

/-- The points of order `n` are the lattice of the periods modulo `n`, and the comparison lifts this
isomorphism. -/
theorem exists_level (n : ℕ) [NeZero n] (Λ : AddSubgroup V) (hΛ : Λ = (periodMap H e).range) :
    ∃ level : Additive (powMonoidHom n : (geometricPointOver ℂ ⟶ A.toOver) →* _).ker ≃+
        Λ ⧸ (nsmulAddMonoidHom n : Λ →+ Λ).range,
      ∀ (x : adelicTateModule A.toOver)
        (y : (powMonoidHom n : (geometricPointOver ℂ ⟶ A.toOver) →* _).ker) (v : Λ),
        y.1 = x.1 ⟨n, Nat.pos_of_neZero n⟩ →
        (∃ t ∈ AddSubgroup.closure {x | ∃ a : 𝔸ᶠ[ℤ, ℚ], (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧
            ∃ v ∈ Λ, a ⊗ₜ[ℚ] v = x},
          comparison H e c ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul x) =
            (1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] (v : V) + n • t) → level (.ofMul y) = v := by
  subst hΛ
  have h := isTateSystem_periodTateMap H.uniformization
  let m : ℕ+ := ⟨n, Nat.pos_of_neZero n⟩
  let g := AddMonoidHom.ofInjective (periodMap_injective H e c)
  let f : (periodMap H e).range →+
      Additive (powMonoidHom n : (geometricPointOver ℂ ⟶ A.toOver) →* _).ker :=
    AddMonoidHom.mk' (fun v => .ofMul ⟨(periodTateMap H.uniformization (g.symm v)).toMul.1 m,
      h.pow_eq_one _ m⟩) fun v v' => by
        rw [map_add, map_add]
        rfl
  have hf : Function.Surjective f := fun p => by
    obtain ⟨l, hl⟩ := h.exists_eq m p.toMul.1 p.toMul.2
    refine ⟨g l, Additive.toMul.injective (Subtype.ext ?_)⟩
    change (periodTateMap H.uniformization (g.symm (g l))).toMul.1 m = _
    rw [g.symm_apply_apply, hl]
  have hker : f.ker = (nsmulAddMonoidHom n : (periodMap H e).range →+ _).range := by
    ext v
    have hv : v ∈ f.ker ↔ (periodTateMap H.uniformization (g.symm v)).toMul.1 m = 1 :=
      ⟨fun hv => congrArg (fun p => p.toMul.1) hv,
        fun hv => Additive.toMul.injective (Subtype.ext hv)⟩
    rw [hv]
    constructor
    · intro hv
      obtain ⟨l, hl⟩ := h.exists_nsmul m _ hv
      exact ⟨g l, by rw [← g.apply_symm_apply v, hl, map_nsmul]; rfl⟩
    · rintro ⟨v, rfl⟩
      refine ((h.apply_eq_iff m _ 0).2 ⟨g.symm v, ?_⟩).trans (by rw [map_zero]; rfl)
      rw [zero_add]
      exact map_nsmul g.symm n v
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker), fun x y v hy hv => ?_⟩
  have hl := (apply_eq_iff_exists h c (rationalBasis H e c) (periodMap H e) (periodMap_apply H e c)
    x m (g.symm v)).2 (by
      rw [show periodMap H e (g.symm v) = v from congrArg Subtype.val (g.apply_symm_apply v)]
      exact hv)
  have hfv : f v = .ofMul y := Additive.toMul.injective (Subtype.ext (hl.trans hy.symm))
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (.ofMul y) =
      (v : (periodMap H e).range ⧸ f.ker) :=
    (AddEquiv.symm_apply_eq _).2 hfv.symm
  rw [AddEquiv.trans_apply, h1]
  rfl

end

end ComplementaryLemmas.FiniteAdele
