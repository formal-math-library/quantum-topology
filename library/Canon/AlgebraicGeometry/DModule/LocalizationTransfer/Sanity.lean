import Canon.AlgebraicGeometry.DModule.LocalizationTransfer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

open CategoryTheory TensorProduct

namespace CategoryTheory.Sheaf

universe u v w w'

/-- Every pair is locally isomorphic to itself (cover by all objects). -/
theorem isLocallyIsoTo_refl {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Type w} [Category.{w'} A] {O : Sheaf J A} (D : Under O) : IsLocallyIsoTo D D :=
  ⟨C, id, fun X => J.superset_covering (fun Z _ _ => ⟨Z, ⟨𝟙 Z⟩⟩) (J.top_mem X),
    fun _ => ⟨Iso.refl _⟩⟩

/-- The constant sheaf `ℚ` on the one-point site with the trivial topology. -/
def pointSheafQ : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (AlgCat.{0} ℚ) :=
  ⟨(Functor.const _).obj (AlgCat.of ℚ ℚ), Presheaf.isSheaf_bot _⟩

/-- The constant sheaf `ℚ × ℚ` on the one-point site with the trivial topology. -/
def pointSheafQQ : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (AlgCat.{0} ℚ) :=
  ⟨(Functor.const _).obj (AlgCat.of ℚ (ℚ × ℚ)), Presheaf.isSheaf_bot _⟩

/-- Non-instance: `(ℚ, id)` is not locally isomorphic to `(ℚ × ℚ, ℚ → ℚ × ℚ)` on a point.
Catalogue: rt-def-twisted-sheaf-differential-operators. -/
theorem not_isLocallyIsoTo_point :
    ¬ IsLocallyIsoTo
      (Under.mk (⟨(Functor.const _).map (AlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ)))⟩ :
        pointSheafQ ⟶ pointSheafQQ)) (Under.mk (𝟙 pointSheafQ)) := by
  rintro ⟨ι, U, hU, e⟩
  have hcov := hU ⟨⟨⟩⟩
  rw [GrothendieckTopology.bot_covering] at hcov
  have hmem : (Sieve.ofObjects U ⟨⟨⟩⟩).arrows (𝟙 _) := by rw [hcov]; trivial
  obtain ⟨j, -⟩ := hmem
  obtain ⟨f⟩ := e j
  let g := ((sheafToPresheaf _ _).mapIso ((Under.forget _).mapIso f)).app
    (Opposite.op (Over.mk (𝟙 (U j))))
  have a : (ℚ × ℚ) ≃ₐ[ℚ] ℚ := (Iso.toAlgEquiv g).symm
  have h0 : a (1, 0) * a (0, 1) = 0 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_zero_zero, map_zero]
  rcases mul_eq_zero.1 h0 with h | h
  · have := congrArg _root_.Prod.fst (a.injective (h.trans (map_zero a).symm))
    exact one_ne_zero this
  · have := congrArg _root_.Prod.snd (a.injective (h.trans (map_zero a).symm))
    exact one_ne_zero this

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

universe u

/-- `(D_X, i_X)` is a twisted sheaf of differential operators (cover by all opens).
Catalogue: rt-def-twisted-sheaf-differential-operators. -/
theorem isTwistedDiffOp_self {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤)) :
    X.IsTwistedDiffOp ι (Under.mk (X.toDiffOpSheaf ι)) :=
  Sheaf.isLocallyIsoTo_refl _

end AlgebraicGeometry.Scheme

namespace WeylAlgebra

section Localization

variable {R : Type} [CommRing R]

variable {ι : Type} {M : Type} [AddCommGroup M] [Module (WeylAlgebra R ι) M]
  [Module (MvPolynomial ι R) M] {P : MvPolynomial ι R}

/-- Characterisation: the action on `M_P` extends that on `M` along `m ↦ m/1`.
Catalogue: rt-con-localization-d-module. -/
theorem LocalizationAction.act_mk_one (L : LocalizationAction M P) (T : WeylAlgebra R ι) (m : M) :
    L.act T (LocalizedModule.mk m 1) = LocalizedModule.mk (T • m) 1 := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) T
  induction x using FreeAlgebra.induction generalizing m with
  | grade0 r => rw [AlgHom.commutes, L.act_algebraMap, L.algebraMap_smul]
  | grade1 x =>
    rcases x with i | i
    · show L.act (X i) _ = LocalizedModule.mk ((X i : WeylAlgebra R ι) • m) 1
      rw [L.act_X, L.X_smul]
    · show L.act (D i) _ = LocalizedModule.mk ((D i : WeylAlgebra R ι) • m) 1
      have h1 : (⟨P ^ 0, 0, rfl⟩ : Submonoid.powers P) = 1 := Subtype.ext (pow_zero P)
      have := L.act_D i m 0
      rw [h1, Nat.cast_zero, neg_zero, zero_mul, zero_smul, LocalizedModule.zero_mk,
        zero_add] at this
      exact this
  | mul a b ha hb =>
    calc L.act (RingQuot.mkAlgHom R (Rel R ι) (a * b)) (LocalizedModule.mk m 1)
        = L.act (RingQuot.mkAlgHom R (Rel R ι) a)
            (L.act (RingQuot.mkAlgHom R (Rel R ι) b) (LocalizedModule.mk m 1)) := by
          rw [map_mul, map_mul]; rfl
      _ = _ := by rw [hb, ha, map_mul, mul_smul]
  | add a b ha hb =>
    calc L.act (RingQuot.mkAlgHom R (Rel R ι) (a + b)) (LocalizedModule.mk m 1)
        = L.act (RingQuot.mkAlgHom R (Rel R ι) a) (LocalizedModule.mk m 1) +
            L.act (RingQuot.mkAlgHom R (Rel R ι) b) (LocalizedModule.mk m 1) := by
          rw [map_add, map_add]; rfl
      _ = _ := by
          rw [ha, hb, map_add, add_smul, LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]

/-- Characterisation: the laws determine the action (uniqueness of the structure).
Catalogue: rt-con-localization-d-module. -/
theorem LocalizationAction.act_eq (L L' : LocalizationAction M P) : L.act = L'.act := by
  refine RingHom.ext fun T => ?_
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) T
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    refine DFunLike.ext _ _ fun y => ?_
    induction y using LocalizedModule.induction_on with
    | h m s => rw [AlgHom.commutes, L.act_algebraMap, L'.act_algebraMap]
  | grade1 x =>
    refine DFunLike.ext _ _ fun y => ?_
    induction y using LocalizedModule.induction_on with
    | h m s =>
      rcases x with i | i
      · exact (L.act_X i m s).trans (L'.act_X i m s).symm
      · obtain ⟨s, p, rfl⟩ := s
        exact (L.act_D i m p).trans (L'.act_D i m p).symm
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Degenerate: at `P = 0` the localization `M_0` is zero, and an action exists (for any `M`
whose `k[X]`-structure is the restriction of its `D(n)`-structure).
Catalogue: rt-con-localization-d-module. -/
theorem LocalizationAction.nonempty_zero
    (hX : ∀ (i : ι) (m : M),
      (X i : WeylAlgebra R ι) • m = (MvPolynomial.X i : MvPolynomial ι R) • m)
    (hC : ∀ (r : R) (m : M),
      algebraMap R (WeylAlgebra R ι) r • m = (MvPolynomial.C r : MvPolynomial ι R) • m) :
    Nonempty (LocalizationAction M (0 : MvPolynomial ι R)) := by
  have : Subsingleton (LocalizedModule (Submonoid.powers (0 : MvPolynomial ι R)) M) :=
    LocalizedModule.subsingleton ((Submonoid.mem_powers_iff _ _).2 ⟨1, pow_one 0⟩)
  have : Subsingleton
      (AddMonoid.End (LocalizedModule (Submonoid.powers (0 : MvPolynomial ι R)) M)) :=
    ⟨fun f g => AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩
  exact ⟨{ X_smul := hX
           algebraMap_smul := hC
           act := { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
                    map_mul' := fun _ _ => Subsingleton.elim _ _, map_zero' := rfl,
                    map_add' := fun _ _ => Subsingleton.elim _ _ }
           act_algebraMap := fun _ _ _ => Subsingleton.elim _ _
           act_X := fun _ _ _ => Subsingleton.elim _ _
           act_D := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- For `M = R[X]` with its polynomial `D(n)`-action (`∂_i` by `∂/∂X_i`; `X_i` and the
constants by multiplication, as the structure's compatibility fields require; the witness
module's `polyModule`), `∂_i` acts on `M_P` by `∂_i(f/1) = (∂_i f)/1`.
Catalogue: rt-con-localization-d-module. -/
theorem LocalizationAction.act_D_mk_one_of_poly [Module (WeylAlgebra R ι) (MvPolynomial ι R)]
    (hD : ∀ (i : ι) (f : MvPolynomial ι R),
      (D i : WeylAlgebra R ι) • f = MvPolynomial.pderiv i f)
    (L : LocalizationAction (MvPolynomial ι R) P) (i : ι) (f : MvPolynomial ι R) :
    L.act (D i) (LocalizedModule.mk f 1) = LocalizedModule.mk (MvPolynomial.pderiv i f) 1 := by
  rw [L.act_mk_one, hD]

/-- Computation (`n = 1`, `M = R[x]`, `P = x`): `∂(1/x) = -1/x²` on `R[x]_x`.
Catalogue: rt-con-localization-d-module. -/
theorem LocalizationAction.act_D_one_div_X [Module (WeylAlgebra R Unit) (MvPolynomial Unit R)]
    (hD : ∀ f : MvPolynomial Unit R, (D () : WeylAlgebra R Unit) • f = MvPolynomial.pderiv () f)
    (L : LocalizationAction (MvPolynomial Unit R) (MvPolynomial.X ())) :
    L.act (D ()) (LocalizedModule.mk 1 (⟨MvPolynomial.X () ^ 1, 1, rfl⟩ :
        Submonoid.powers (MvPolynomial.X () : MvPolynomial Unit R))) =
      LocalizedModule.mk (-1) (⟨MvPolynomial.X () ^ 2, 2, rfl⟩ :
        Submonoid.powers (MvPolynomial.X () : MvPolynomial Unit R)) := by
  rw [L.act_D, hD, Derivation.map_one_eq_zero, LocalizedModule.zero_mk, add_zero,
    MvPolynomial.pderiv_X_self, Nat.cast_one, mul_one, smul_eq_mul, mul_one]

end Localization

section Transfer

variable {R : Type} [CommRing R] {ι κ : Type} {E : Type} [Ring E] [Algebra R E]
  (φ : WeylAlgebra R (ι ⊕ κ) →ₐ[R] E)

/-- Agreement: `inlHom` sends `X_i` to `X_{inl i}`.
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem inlHom_X (i : ι) : inlHom R ι κ (X i) = X (.inl i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- In `D_X`, `inlHom a` (`a ∈ D_Y`) commutes with the normal coordinates
`t_j = X_{inr j}`. -/
theorem inlHom_mul_X_inr (a : WeylAlgebra R ι) (j : κ) :
    inlHom R ι κ a * X (.inr j) = X (.inr j) * inlHom R ι κ a := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) a
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | grade1 x =>
    rw [inlHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    rcases x with i | i
    · simpa only [Sum.elim_inl, map_mul, X] using
        RingQuot.mkAlgHom_rel R (Rel.XX (R := R) (ι := ι ⊕ κ) (.inl i) (.inr j))
    · simpa only [Sum.elim_inr, map_mul, X, D] using
        RingQuot.mkAlgHom_rel R (Rel.DX (R := R) (ι := ι ⊕ κ) (.inl i) (.inr j) Sum.inl_ne_inr)
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]

/-- The polynomial chart `F = D_Y`, `θ = φ ∘ inlHom`, `t_j = φ(X_{inr j})` satisfies the
commutation hypothesis of `InfiniteTransferBimodule`. -/
theorem weylChart_comm (a : WeylAlgebra R ι) (j : κ) :
    φ.comp (inlHom R ι κ) a * φ (X (.inr j)) = φ (X (.inr j)) * φ.comp (inlHom R ι κ) a := by
  rw [AlgHom.comp_apply, ← map_mul, inlHom_mul_X_inr, map_mul]

/-- `D^∞_{X←Y}` for the polynomial chart of `D_Y` (`F = D_Y`, `θ = φ ∘ inlHom`,
`t_j = φ(X_{inr j})`). -/
abbrev WeylTransferBimodule : Type :=
  InfiniteTransferBimodule (φ.comp (inlHom R ι κ)) (fun j : κ => φ (X (.inr j))) (weylChart_comm φ)

/-- `M^∞` for the polynomial chart of `D_Y`. -/
abbrev WeylInducedModule (M : Type) [AddCommGroup M] [Module R M] [Module (WeylAlgebra R ι) M]
    [IsScalarTower R (WeylAlgebra R ι) M] : Type :=
  InfiniteInducedModule (φ.comp (inlHom R ι κ)) (fun j : κ => φ (X (.inr j))) M

/-- The right action of `X_i ∈ D_Y` on `D^∞_{X←Y}` is `[e] ↦ [e X_{inl i}]`.
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem op_X_smul_mk (i : ι) (e : E) :
    MulOpposite.op (X i : WeylAlgebra R ι) •
        (show WeylTransferBimodule φ from Submodule.Quotient.mk e) =
      Submodule.Quotient.mk (e * φ (X (.inl i))) :=
  show (Submodule.Quotient.mk (e * φ (inlHom R ι κ (X i))) :
      E ⧸ transferIdeal fun j : κ => φ (X (.inr j))) = _ by
    rw [inlHom_X]

/-- Degenerate: for the identity immersion (`κ` empty) `D^∞_{X←X} = D^∞_X`.
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem infiniteTransferBimodule_mk_eq_iff [IsEmpty κ] (x y : E) :
    (Submodule.Quotient.mk x : WeylTransferBimodule φ) = Submodule.Quotient.mk y ↔ x = y := by
  rw [Submodule.Quotient.eq, transferIdeal, Set.range_eq_empty, Submodule.span_empty,
    Submodule.mem_bot, sub_eq_zero]

/-- Partial derivatives commute. -/
theorem pderiv_pderiv_comm_transfer (a b : ι) (f : MvPolynomial ι R) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b f) =
      MvPolynomial.pderiv b (MvPolynomial.pderiv a f) :=
  sub_eq_zero.1 <| by
    rw [← Derivation.commutator_apply,
      show ⁅MvPolynomial.pderiv (R := R) a, MvPolynomial.pderiv b⁆ = 0 from
      MvPolynomial.derivation_ext fun c => by
        classical simp only [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply,
          apply_ite, Derivation.map_one_eq_zero, map_zero, ite_self, sub_self,
          Derivation.coe_zero, Pi.zero_apply]]
    rfl

variable (R ι) in
/-- The Fourier-dual polynomial module: `X_a` acts by `∂/∂X_a`, `∂_a` by `-X_a·`, so that `1` is
killed by every `X_a`. -/
def fourierAction : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R
    (Sum.elim (fun a => (MvPolynomial.pderiv (R := R) a).toLinearMap)
      fun a => -LinearMap.mulLeft R (MvPolynomial.X a : MvPolynomial ι R)), by
    rintro _ _ (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    · exact LinearMap.ext (pderiv_pderiv_comm_transfer a b)
    · exact LinearMap.ext fun f => by
        simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply, mul_neg,
          neg_neg, mul_left_comm]
    · exact LinearMap.ext fun f => by
        classical
        simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
          Derivation.coeFn_coe, map_neg, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
          Pi.single_apply, if_neg h, mul_zero, add_zero]
    · exact LinearMap.ext fun f => by
        simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
          Derivation.coeFn_coe, map_neg, Derivation.leibniz, smul_eq_mul,
          MvPolynomial.pderiv_X_self, mul_one, LinearMap.add_apply, Module.End.one_apply,
          neg_add_rev, neg_add_cancel_comm]⟩

/-- Non-degeneracy: for `E = D_X`, `φ = id` and `R` nontrivial, the class of `1` in
`D_{X←Y} = D_X / Σ_j D_X t_j` is nonzero (the quotient is not everything).
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem infiniteTransferBimodule_mk_one_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk 1 : WeylTransferBimodule (AlgHom.id R (WeylAlgebra R (ι ⊕ κ)))) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h1
  have key : ∀ x ∈ transferIdeal fun j : κ => AlgHom.id R (WeylAlgebra R (ι ⊕ κ)) (X (.inr j)),
      fourierAction R (ι ⊕ κ) x 1 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      show fourierAction R (ι ⊕ κ) (X (.inr j)) 1 = 0
      rw [fourierAction, X, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, Derivation.coeFn_coe,
        Derivation.map_one_eq_zero]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
    | smul e y _ hy => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hy, map_zero]
  have := key 1 h1
  rw [show fourierAction R (ι ⊕ κ) 1 = 1 from map_one _, Module.End.one_apply] at this
  exact one_ne_zero this

variable {M : Type} [AddCommGroup M] [Module R M] [Module (WeylAlgebra R ι) M]
  [IsScalarTower R (WeylAlgebra R ι) M]

omit [IsScalarTower R (WeylAlgebra R ι) M] in
/-- Characterisation: `M^∞` is balanced over `D_Y`: `e X_{inl i} ⊗ m = e ⊗ X_i m`.
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem infiniteInducedModule_balanced_X (e : E) (i : ι) (m : M) :
    (Submodule.Quotient.mk ((e * φ (X (.inl i))) ⊗ₜ[R] m) : WeylInducedModule φ M) =
      Submodule.Quotient.mk (e ⊗ₜ[R] ((X i : WeylAlgebra R ι) • m)) := by
  rw [Submodule.Quotient.eq, ← inlHom_X (R := R) (κ := κ) i]
  exact Submodule.subset_span (Or.inr ⟨e, X i, m, rfl⟩)

/-- Degenerate: for `κ` empty (the identity immersion) `M^∞` is the balanced quotient of
`E ⊗_R M` alone, `E ⊗_{D_Y} M`.
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
theorem infiniteInducedModule_equiv_of_isEmpty [IsEmpty κ] :
    Nonempty (WeylInducedModule φ M ≃ₗ[E] (E ⊗[R] M) ⧸ Submodule.span E
      {x | ∃ (e : E) (a : WeylAlgebra R ι) (m : M),
        x = (e * φ (inlHom R ι κ a)) ⊗ₜ m - e ⊗ₜ (a • m)}) :=
  ⟨Submodule.quotEquivOfEq _ _ (congrArg (Submodule.span E)
    (Set.union_eq_right.2 fun _ ⟨_, j, _, _⟩ => isEmptyElim j))⟩

end Transfer

end WeylAlgebra

namespace Complex

/-- The symbol of `Σ_k ∂^k/k!` (translation by `1`) on `ℂ`. -/
def expShiftSymbol : (Fin 1 → ℕ) → (⊤ : TopologicalSpace.Opens (Fin 1 → ℂ)) → ℂ :=
  fun α _ => 1 / ((α 0).factorial : ℂ)

/-- The symbol of `Σ_k ∂^k/(k!)²` on `ℂ`. -/
def sqFactorialSymbol : (Fin 1 → ℕ) → (⊤ : TopologicalSpace.Opens (Fin 1 → ℂ)) → ℂ :=
  fun α _ => 1 / ((α 0).factorial : ℂ) ^ 2

/-- Non-instance: translation `e^∂ = Σ ∂^k/k!` (not a local operator) is not in `D^∞`.
Catalogue: rt-con-sheaf-differential-operators-infinite-order. -/
theorem expShiftSymbol_not_mem : expShiftSymbol ∉ infiniteOrderDiffOp 1 ⊤ := by
  rintro ⟨-, h⟩
  obtain ⟨C, hC⟩ := h {0} isCompact_singleton (Set.subset_univ _) (1 / 2) (by norm_num)
  have key (k : ℕ) : (1 : ℝ) ≤ C * (1 / 2) ^ k := by
    have := hC (fun _ => k) ⟨0, Set.mem_univ _⟩ rfl
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rwa [expShiftSymbol, Fin.sum_univ_one, norm_div, norm_one, Complex.norm_natCast,
      one_div_mul_cancel hk] at this
  have hC1 : 0 < C := by
    have := key 0
    rw [pow_zero, mul_one] at this
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 hC1) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ hC1] at hn
  linarith [key n, mul_comm C ((1 / 2 : ℝ) ^ n)]

/-- Instance: `Σ_k ∂^k/(k!)²`, of genuinely infinite order, is in `D^∞`.
Catalogue: rt-con-sheaf-differential-operators-infinite-order. -/
theorem sqFactorialSymbol_mem : sqFactorialSymbol ∈ infiniteOrderDiffOp 1 ⊤ := by
  refine ⟨fun α => ⟨fun _ => 1 / ((α 0).factorial : ℂ) ^ 2, differentiableOn_const _,
    fun _ => rfl⟩, fun K _ _ ε hε => ⟨Real.exp (1 / ε), fun α z _ => ?_⟩⟩
  have hk : ((α 0).factorial : ℝ) ≠ 0 := by positivity
  have e1 : ‖sqFactorialSymbol α z‖ * ((∑ i, α i).factorial : ℝ) =
      (1 / ε) ^ (∑ i, α i) / ((∑ i, α i).factorial : ℝ) * ε ^ ∑ i, α i := by
    rw [sqFactorialSymbol, Fin.sum_univ_one, norm_div, norm_one, norm_pow, Complex.norm_natCast,
      div_pow, one_pow]
    field_simp
  rw [e1]
  exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (1 / ε) (by positivity) _)
    (by positivity)

/-- Inclusion `D_X ⊆ D^∞_X` on symbols: a family with finitely many nonzero coefficients, each
holomorphic on `U`, is of infinite order.
Catalogue: rt-con-sheaf-differential-operators-infinite-order. -/
theorem mem_infiniteOrderDiffOp_of_finite {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (a : (Fin n → ℕ) → U → ℂ) (s : Finset (Fin n → ℕ)) (hs : ∀ α ∉ s, a α = 0)
    (ha : ∀ α, ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, a α z = g z) :
    a ∈ infiniteOrderDiffOp n U := by
  refine ⟨ha, fun K hK hKU ε hε => ?_⟩
  choose g hg e using ha
  choose B hB using fun α => hK.exists_bound_of_continuousOn ((hg α).continuousOn.mono hKU)
  let c : (Fin n → ℕ) → ℝ := fun α => |B α| * (∑ i, α i).factorial / ε ^ ∑ i, α i
  have hc (α) : 0 ≤ c α := by positivity
  refine ⟨∑ α ∈ s, c α, fun α z hz => ?_⟩
  by_cases h : α ∈ s
  · have h1 : ‖a α z‖ * (∑ i, α i).factorial ≤ c α * ε ^ ∑ i, α i := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hε.ne'), e]
      exact mul_le_mul_of_nonneg_right ((hB α z hz).trans (le_abs_self _)) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun β _ => hc β) h)
      (by positivity))
  · rw [hs α h, Pi.zero_apply, norm_zero, zero_mul]
    exact mul_nonneg (Finset.sum_nonneg fun β _ => hc β) (by positivity)

/-- The identity operator (`a_0 = 1`, all other `a_α = 0`) is of infinite order.
Catalogue: rt-con-sheaf-differential-operators-infinite-order. -/
theorem one_mem_infiniteOrderDiffOp (n : ℕ) (U : TopologicalSpace.Opens (Fin n → ℂ)) :
    (fun α _ => if α = 0 then 1 else 0 : (Fin n → ℕ) → U → ℂ) ∈ infiniteOrderDiffOp n U :=
  mem_infiniteOrderDiffOp_of_finite _ {0}
    (fun _ hα => funext fun _ => if_neg (Finset.notMem_singleton.1 hα))
    fun α => ⟨fun _ => if α = 0 then 1 else 0, differentiableOn_const _, fun _ => rfl⟩

/-- Degenerate: on `ℂ⁰` (a point) every symbol family qualifies.
Catalogue: rt-con-sheaf-differential-operators-infinite-order. -/
theorem infiniteOrderDiffOp_zero (U : TopologicalSpace.Opens (Fin 0 → ℂ))
    (a : (Fin 0 → ℕ) → U → ℂ) : a ∈ infiniteOrderDiffOp 0 U := by
  classical
  refine mem_infiniteOrderDiffOp_of_finite a {0}
    (fun α hα => absurd (Subsingleton.elim α 0) (Finset.notMem_singleton.1 hα)) fun α =>
    ⟨fun _ => if h : (0 : Fin 0 → ℂ) ∈ U then a α ⟨0, h⟩ else 0, differentiableOn_const _,
      fun z => ?_⟩
  have h0 : (z : Fin 0 → ℂ) = 0 := Subsingleton.elim _ _
  have hz : (0 : Fin 0 → ℂ) ∈ U := h0 ▸ z.2
  rw [dif_pos hz]
  exact congrArg (a α) (Subtype.ext h0)

end Complex
