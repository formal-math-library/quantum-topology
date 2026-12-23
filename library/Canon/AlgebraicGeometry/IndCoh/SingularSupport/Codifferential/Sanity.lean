import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Codifferential
import Canon.AlgebraicGeometry.IndCoh.Singularities.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Coinduced

open CategoryTheory MonoidalCategory MvPolynomial

namespace AlgebraicGeometry.QuasiSmooth

section Empty

variable {k : Type} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type} [Fintype τ₁] [Fintype σ₂] [Fintype τ₂]
  [IsEmpty τ₁] [IsEmpty τ₂] {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k}

omit [Fintype σ₂] in
/-- With no equations, `Sing(Z₂)_{Z₁}` has no relations. -/
theorem singPullbackIdeal_eq_bot (g : ZeroLocusHom f₁ f₂) : singPullbackIdeal g = ⊥ :=
  Ideal.span_eq_bot.2 fun x hx => by
    rcases hx with ⟨l, rfl⟩ | ⟨i, rfl⟩
    · exact isEmptyElim l
    · exact Finset.sum_eq_zero fun j _ => isEmptyElim j

/-- Degenerate (smooth source and target): for a map of smooth affine schemes `𝔸^σ₁ → 𝔸^σ₂` (no
equations), `Sing(f)` is an isomorphism, whether or not the map is smooth.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singCodiff_bijective_of_isEmpty (g : ZeroLocusHom f₁ f₂) :
    Function.Bijective (singCodiff g) := by
  let ψ : MvPolynomial (σ₁ ⊕ τ₂) k →ₐ[k] MvPolynomial (σ₁ ⊕ τ₁) k :=
    aeval (Sum.elim (X ∘ Sum.inl) isEmptyElim)
  have h1 : ψ.comp (singCodiffAmbient g) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; rintro (i | l)
    · simp only [aeval_eq_bind₁, singCodiffAmbient, Finset.univ_eq_empty, Finset.sum_empty,
          AlgHom.coe_comp, Function.comp_apply, bind₁_X_right, Sum.elim_inl, AlgHom.coe_id, id_eq,
          ψ]
    · exact isEmptyElim l
  have h2 : (singCodiffAmbient g).comp ψ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; rintro (i | j)
    · simp only [singCodiffAmbient, Finset.univ_eq_empty, Finset.sum_empty, aeval_eq_bind₁,
          AlgHom.coe_comp, Function.comp_apply, bind₁_X_right, Sum.elim_inl, AlgHom.coe_id, id_eq,
          ψ]
    · exact isEmptyElim j
  have hmk (p : MvPolynomial (σ₁ ⊕ τ₁) k) : singCodiff g (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (singCodiffAmbient g p) := rfl
  constructor
  · intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hmk, hmk, Ideal.Quotient.eq, singPullbackIdeal_eq_bot, Ideal.mem_bot, sub_eq_zero] at hab
    have key (p : MvPolynomial (σ₁ ⊕ τ₁) k) : ψ (singCodiffAmbient g p) = p := by
      rw [← AlgHom.comp_apply, h1, AlgHom.id_apply]
    rw [(key p).symm.trans ((congrArg ψ hab).trans (key q))]
  · intro b
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk _ (ψ q), by rw [hmk, ← AlgHom.comp_apply, h2, AlgHom.id_apply]⟩

end Empty

/-- The point `pt = 𝔸⁰`. -/
noncomputable def fPt : Empty → MvPolynomial Empty ℚ := isEmptyElim
/-- The affine line `𝔸¹`. -/
noncomputable def fLine : Empty → MvPolynomial Unit ℚ := isEmptyElim
/-- The derived self-intersection `pt ×_{𝔸¹} pt`, the zero locus of `0` on `𝔸⁰`. -/
noncomputable def fDerPt : Unit → MvPolynomial Empty ℚ := fun _ => 0

/-- Non-instance: `Sing(f)` of the quasi-smooth, non-smooth `pt ×_{𝔸¹} pt → pt` kills the fibre
coordinate `y`, so it is not an isomorphism.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singCodiff_derivedPoint_not_injective (g : ZeroLocusHom fDerPt fPt) :
    ¬ Function.Injective (singCodiff g) := by
  intro h
  have hy : singCodiff g (Ideal.Quotient.mk _ (X (Sum.inr ()))) = 0 := by
    change Ideal.Quotient.mk _ (singCodiffAmbient g (X (Sum.inr ()))) = 0
    simp only [singCodiffAmbient, Finset.univ_eq_empty, Finset.sum_empty, aeval_eq_bind₁,
        bind₁_X_right, Sum.elim_inr, map_zero]
  have h0 := h (hy.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_eq_bot.2 ?_, Ideal.mem_bot] at h0
  · exact X_ne_zero _ h0
  · rintro x (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · simp only [fDerPt, rename_zero]
    · exact i.elim

/-- Characterisation: `Sing(Z₂)_{Z₁} → Sing(Z₂)` is the identity on the fibre coordinates `y₂`.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singBaseChange_mk_X_inr {k : Type} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type} [Fintype τ₁]
    [Fintype σ₂] [Fintype τ₂] {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k}
    (g : ZeroLocusHom f₁ f₂) (j : τ₂) :
    singBaseChange g (Ideal.Quotient.mk _ (X (Sum.inr j))) = Ideal.Quotient.mk _ (X (Sum.inr j)) :=
  congrArg (Ideal.Quotient.mk (singPullbackIdeal g)) (aeval_X _ _)

/-- Characterisation: `Sing(Z₂)_{Z₁} → Sing(Z₂)` sends the base coordinates `x₂` to `φ(x₁)`.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singBaseChange_mk_X_inl {k : Type} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type} [Fintype τ₁]
    [Fintype σ₂] [Fintype τ₂] {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k}
    (g : ZeroLocusHom f₁ f₂) (i : σ₂) :
    singBaseChange g (Ideal.Quotient.mk _ (X (Sum.inl i))) =
      Ideal.Quotient.mk _ (rename Sum.inl (g.map i)) :=
  congrArg (Ideal.Quotient.mk (singPullbackIdeal g)) (aeval_X _ _)

/-- Characterisation (functoriality of the singular codifferential, on atlases): for
`g : Z₁ → Z₂` and `h : Z₂ → Z₃`, `Sing(h ∘ g) = Sing(g) ∘ Sing(h)_{Z₁}`, with `Sing(h)_{Z₁}` the
base change `ZeroLocusHom.singCodiffBaseChange h g` of `Sing(h)` along `g`.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singCodiff_comp {k : Type} [CommRing k] {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : Type} [Fintype σ₁]
    [Fintype τ₁] [Fintype σ₂] [Fintype τ₂] [Fintype σ₃] [Fintype τ₃]
    {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k} {f₃ : τ₃ → MvPolynomial σ₃ k}
    (h : ZeroLocusHom f₂ f₃) (g : ZeroLocusHom f₁ f₂) :
    singCodiff (h.comp g) = (h.singCodiffBaseChange g).comp (singCodiff g) := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v => ?_)
  rcases v with i | l
  · change Ideal.Quotient.mk _ (singCodiffAmbient (h.comp g) (X (Sum.inl i))) =
      h.singCodiffBaseChange g (Ideal.Quotient.mk _ (singCodiffAmbient g (X (Sum.inl i))))
    simp only [singCodiffAmbient, aeval_X, Sum.elim_inl, Function.comp_apply]
    change _ = Ideal.Quotient.mk _ (aeval _ _)
    rw [aeval_X, Sum.elim_inl, Function.comp_apply]
  · change Ideal.Quotient.mk _ (singCodiffAmbient (h.comp g) (X (Sum.inr l))) =
      h.singCodiffBaseChange g (Ideal.Quotient.mk _ (singCodiffAmbient g (X (Sum.inr l))))
    simp only [singCodiffAmbient, aeval_X, Sum.elim_inr]
    change _ = Ideal.Quotient.mk _ (aeval _ _)
    simp only [ZeroLocusHom.comp, map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, aeval_X,
      Sum.elim_inr, Finset.sum_mul, Finset.mul_sum, ← rename_eq_aeval]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- The fat point `Z(x²) ⊆ 𝔸¹`, quasi-smooth, not smooth. -/
noncomputable def fFat : Unit → MvPolynomial Unit ℚ := fun _ => X () ^ 2
/-- `Z(x²) × 𝔸¹ = Z(x²) ⊆ 𝔸²` (coordinates `x = inl`, `t = inr`). -/
noncomputable def fFatLine : Unit → MvPolynomial (Unit ⊕ Unit) ℚ := fun _ => X (Sum.inl ()) ^ 2

/-- The projection `Z(x²) × 𝔸¹ → Z(x²)`, `x ↦ x`, `e ↦ e`. -/
noncomputable def fatProj : ZeroLocusHom fFatLine fFat :=
  ⟨fun _ => X (Sum.inl ()), fun _ _ => 1, fun _ => by simp only [fFat, map_pow, bind₁_X_right,
                                                          Finset.univ_unique, PUnit.default_eq_unit,
                                                          fFatLine, one_mul, Finset.sum_const,
                                                          Finset.card_singleton, one_smul]⟩

/-- Test (a smooth map between non-smooth quasi-smooth schemes): for the smooth projection
`Z(x²) × 𝔸¹ → Z(x²)`, `Sing(f)` is an isomorphism.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singCodiff_fatProj_bijective : Function.Bijective (singCodiff fatProj) := by
  have hamb (p : MvPolynomial ((Unit ⊕ Unit) ⊕ Unit) ℚ) : singCodiffAmbient fatProj p = p := by
    have : singCodiffAmbient fatProj = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      rintro (i | l) <;> simp only [singCodiffAmbient, Finset.univ_unique, PUnit.default_eq_unit,
                             fatProj, map_one, one_mul, Finset.sum_singleton, aeval_eq_bind₁,
                             bind₁_X_right, Sum.elim_inl, Function.comp_apply, AlgHom.coe_id, id_eq,
                             Sum.elim_inr]
    rw [this]; rfl
  have hle : singPullbackIdeal fatProj ≤ Ideal.span
      ((Set.range fun j => rename Sum.inl (fFatLine j)) ∪
        Set.range fun i => ∑ j, rename Sum.inl (pderiv i (fFatLine j)) * X (Sum.inr j)) := by
    refine Ideal.span_le.2 ?_
    rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨l, rfl⟩)
    · have e : (∑ j, rename Sum.inl (bind₁ fatProj.map (pderiv i (fFat j))) * X (Sum.inr j) :
          MvPolynomial ((Unit ⊕ Unit) ⊕ Unit) ℚ) =
          ∑ j, rename Sum.inl (pderiv (Sum.inl ()) (fFatLine j)) * X (Sum.inr j) := by
        simp only [Finset.univ_unique, PUnit.default_eq_unit, fatProj, fFat, Derivation.leibniz_pow,
            Nat.add_one_sub_one, pow_one, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
            nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat, bind₁_X_right, rename_X,
            Finset.sum_singleton, fFatLine]
      dsimp only
      rw [e]
      exact Ideal.subset_span (Or.inr ⟨Sum.inl (), rfl⟩)
  have hmk (p : MvPolynomial ((Unit ⊕ Unit) ⊕ Unit) ℚ) :
      singCodiff fatProj (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
    congrArg (Ideal.Quotient.mk (singPullbackIdeal fatProj)) (hamb p)
  constructor
  · intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hmk, hmk, Ideal.Quotient.eq] at hab
    exact Ideal.Quotient.eq.2 (hle hab)
  · intro b
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk _ q, hmk q⟩

/-- The closed embedding `Z(x²) → 𝔸¹`. -/
noncomputable def fatToLine : ZeroLocusHom fFat fLine :=
  ⟨fun _ => X (), fun j => isEmptyElim j, fun j => isEmptyElim j⟩

/-- Non-instance (the closed embedding `Z(x²) → 𝔸¹` is not smooth): its `Sing(f)` kills the fibre
coordinate `y` of `Sing(Z(x²))`, so it is not an isomorphism.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem singCodiff_fatToLine_not_injective : ¬ Function.Injective (singCodiff fatToLine) := by
  intro h
  have hy : singCodiff fatToLine (Ideal.Quotient.mk _ (X (Sum.inr ()))) = 0 := by
    change Ideal.Quotient.mk _ (singCodiffAmbient fatToLine (X (Sum.inr ()))) = 0
    simp only [singCodiffAmbient, Finset.univ_eq_empty, Finset.sum_empty, aeval_eq_bind₁,
        bind₁_X_right, Sum.elim_inr, map_zero]
  have h0 := h (hy.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  have : ∀ p ∈ Ideal.span (Set.range (fun j => rename Sum.inl (fFat j)) ∪
      Set.range fun i : Unit => ∑ j, rename Sum.inl (pderiv i (fFat j)) * X (Sum.inr j)),
      eval (Sum.elim (fun _ => (0 : ℚ)) fun _ => 1) p = 0 := by
    intro p hp
    refine Submodule.span_induction (fun x hx => ?_) (by simp only [map_zero])
      (fun x y _ _ hx hy => by simp only [map_add, hx, hy, add_zero])
      (fun a x _ hx => by simp only [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> simp only [fFat, map_pow, rename_X, eval_X, Sum.elim_inl,
                                               ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                                               zero_pow, Finset.univ_unique, PUnit.default_eq_unit,
                                               Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
                                               pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
                                               nsmul_eq_mul, Nat.cast_ofNat, map_mul,
                                               Finset.sum_singleton, mul_zero, Sum.elim_inr]
  simpa only [eval_X, Sum.elim_inr, one_ne_zero] using this _ h0

/-- Characterisation: composing with the identity `x ↦ x`, `e ↦ e` changes nothing.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
theorem ZeroLocusHom.id_comp {k : Type} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type} [Fintype τ₁]
    [Fintype τ₂] {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k}
    (g : ZeroLocusHom f₁ f₂) : (ZeroLocusHom.id f₂).comp g = g := by
  have hm : (fun i => bind₁ g.map ((ZeroLocusHom.id f₂).map i)) = g.map :=
    funext fun i => bind₁_X_right _ _
  have hc : (fun j l => ∑ m, bind₁ g.map ((ZeroLocusHom.id f₂).coeff j m) * g.coeff m l) =
      g.coeff := by
    funext j l
    rw [Finset.sum_eq_single j (fun m _ hm => ?_) fun h => (h (Finset.mem_univ j)).elim]
    · simp only [ZeroLocusHom.id, if_true, map_one, one_mul]
    · simp only [ZeroLocusHom.id, if_neg hm.symm, map_zero, zero_mul]
  obtain ⟨m, c, h⟩ := g
  simp only [ZeroLocusHom.comp, ZeroLocusHom.mk.injEq]
  exact ⟨hm, hc⟩

/-- `Z = 𝔸¹ ×_{𝔸¹} {0}` by the identity, i.e. the point, with `V = k`. -/
noncomputable def fId : Unit → MvPolynomial Unit ℚ := fun _ => X ()

/-- Characterisation: `Sing(Z) → cl(V* × Z)` is a closed embedding.
Catalogue: rt-con-embedding-singular-support-global-complete-intersection. -/
theorem singEmbedding_surjective {k : Type} [CommRing k] {σ τ : Type} [Fintype τ]
    (f : τ → MvPolynomial σ k) : Function.Surjective (singEmbedding f) := by
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk _ p, rfl⟩

/-- Non-instance: for `Z = pt` cut out in `𝔸¹` by `x`, `Sing(Z) = pt` while `V* × Z = 𝔸¹`: the
embedding is not an isomorphism (the Jacobian relation `y = 0`).
Catalogue: rt-con-embedding-singular-support-global-complete-intersection. -/
theorem singEmbedding_fId_not_injective : ¬ Function.Injective (singEmbedding fId) := by
  intro h
  have hy : singEmbedding fId (Ideal.Quotient.mk _ (X (Sum.inr ()))) = 0 := by
    change Ideal.Quotient.mk _ (X (Sum.inr ())) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have := Ideal.subset_span (α := MvPolynomial (Unit ⊕ Unit) ℚ) (s := Set.range
      (fun j => rename Sum.inl (fId j)) ∪ Set.range fun i : Unit =>
        ∑ j, rename Sum.inl (pderiv i (fId j)) * X (Sum.inr j)) (Or.inr ⟨(), rfl⟩)
    simpa only [fId, rename_X, Set.range_const, Finset.univ_unique, PUnit.default_eq_unit, pderiv_X,
        Pi.single_eq_same, map_one, one_mul, Finset.sum_singleton, Set.union_singleton,
        SetLike.mem_coe] using this
  have h0 := h (hy.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  simp only [fId, Set.range_const, Ideal.mem_span_singleton, rename_X] at h0
  obtain ⟨c, hc⟩ := h0
  have := congrArg (eval (Sum.elim (fun _ => (0 : ℚ)) fun _ => 1)) hc
  simp only [eval_X, Sum.elim_inr, map_mul, Sum.elim_inl, zero_mul, one_ne_zero] at this

/-- Degenerate (`τ` empty: `Z = 𝔸^σ` smooth, `V = 0`): `Sing(Z) = Z = cl(V* × Z)`, and
`singEmbedding f` is an isomorphism.
Catalogue: rt-con-embedding-singular-support-global-complete-intersection. -/
theorem singEmbedding_bijective_of_isEmpty {k : Type} [CommRing k] {σ τ : Type} [Fintype τ]
    [IsEmpty τ] (f : τ → MvPolynomial σ k) : Function.Bijective (singEmbedding f) := by
  refine ⟨fun a b hab => ?_, singEmbedding_surjective f⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h : (Ideal.Quotient.mk _ p : SingRing f) = Ideal.Quotient.mk _ q := hab
  rw [Ideal.Quotient.eq] at h ⊢
  refine (Ideal.span_le.2 ?_) h
  rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
  · exact Ideal.subset_span ⟨j, rfl⟩
  · simp only [Fintype.sum_empty, SetLike.mem_coe, zero_mem]

/-- `rename inl p` is of weight `0` in the fibre coordinates `y`. -/
theorem isWeightedHomogeneous_rename_inl {k : Type} [CommRing k] {σ τ : Type}
    (p : MvPolynomial σ k) : (rename (Sum.inl : σ → σ ⊕ τ) p).IsWeightedHomogeneous
      (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C]; exact isWeightedHomogeneous_C _ _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p n hp =>
    rw [map_mul, rename_X]
    simpa only [Sum.elim_inl,
        add_zero] using hp.mul (isWeightedHomogeneous_X (R := k) _ (Sum.inl n))

/-- Characterisation (`𝔾_m`-equivariance of `Sing(Z) ↪ cl(V* × Z)`, `y` of weight `1`): the kernel
of `singEmbedding f` is generated by images of polynomials weighted-homogeneous in `y`.
Catalogue: rt-con-embedding-singular-support-global-complete-intersection. -/
theorem singEmbedding_ker_homogeneous {k : Type} [CommRing k] {σ τ : Type} [Fintype τ]
    (f : τ → MvPolynomial σ k) :
    ∃ s : Set (MvPolynomial (σ ⊕ τ) k),
      (∀ p ∈ s, ∃ m, p.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) m) ∧
      RingHom.ker (singEmbedding f).toRingHom = Ideal.span (Ideal.Quotient.mk _ '' s) := by
  refine ⟨Set.range (fun j => rename Sum.inl (f j)) ∪ Set.range fun i : σ =>
    ∑ j, rename Sum.inl (pderiv i (f j)) * X (Sum.inr j), ?_, ?_⟩
  · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨0, isWeightedHomogeneous_rename_inl _⟩
    · refine ⟨1, IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_⟩
      simpa only [Sum.elim_inr,
          zero_add] using (isWeightedHomogeneous_rename_inl (τ := τ) (pderiv i (f j))).mul
        (isWeightedHomogeneous_X (R := k) _ (Sum.inr j))
  · rw [← Ideal.map_span]
    exact Ideal.Quotient.factor_ker (Ideal.span_mono Set.subset_union_left)

end AlgebraicGeometry.QuasiSmooth

namespace AlgebraicGeometry

/-- Degenerate: the zero section `V(A₊)` corresponds to `Y' = ∅` (`Y - {0} × U` is empty).
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
theorem conicalToProj_zeroSection {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
    [GradedRing 𝒜] :
    conicalToProj 𝒜 (PrimeSpectrum.zeroLocus (HomogeneousIdeal.irrelevant 𝒜 : Set A)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => x.not_irrelevant_le fun _ ha => hx ha

/-- Characterisation: a conical closed `Y = V(s)`, `s` homogeneous, goes to the closed
`Y' = V₊(s) ⊆ Proj A`.
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
theorem conicalToProj_zeroLocus {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    (s : Set A) :
    conicalToProj 𝒜 (PrimeSpectrum.zeroLocus s) = ProjectiveSpectrum.zeroLocus 𝒜 s :=
  rfl

/-- A conical closed `Y ⊆ Spec A` contains `p` iff it contains its homogeneous core. -/
theorem mem_iff_homogeneousCore {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    {Y : Set (PrimeSpectrum A)} (hY : PrimeSpectrum.IsConicalClosed 𝒜 Y) (p : PrimeSpectrum A) :
    p ∈ Y ↔ (⟨(p.asIdeal.homogeneousCore 𝒜).toIdeal,
      Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) p.2⟩ : PrimeSpectrum A) ∈ Y := by
  obtain ⟨s, hs, rfl⟩ := hY
  simp only [PrimeSpectrum.mem_zeroLocus]
  exact ⟨fun h a ha => Ideal.mem_homogeneousCore_of_homogeneous_of_mem (hs a ha) (h ha),
    fun h => h.trans (Ideal.toIdeal_homogeneousCore_le 𝒜 _)⟩

/-- Characterisation: a conical closed `Y ⊇ V(A₊)` goes to a Zariski-closed `Y' ⊆ Proj A`.
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
theorem isClosed_conicalClosedToProj {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
    [GradedRing 𝒜] (Y : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y ∧
      PrimeSpectrum.zeroLocus (HomogeneousIdeal.irrelevant 𝒜 : Set A) ⊆ Y}) :
    IsClosed (conicalClosedToProj 𝒜 Y) := by
  obtain ⟨Y, ⟨s, -, rfl⟩, -⟩ := Y
  exact ProjectiveSpectrum.isClosed_zeroLocus 𝒜 s

/-- Characterisation: `Y ↦ Y'` is one-to-one on conical closed `Y` containing the zero section.
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
theorem conicalClosedToProj_injective {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
    [GradedRing 𝒜] : Function.Injective (conicalClosedToProj 𝒜) := by
  rintro ⟨Y₁, h₁, z₁⟩ ⟨Y₂, h₂, z₂⟩ h
  refine Subtype.ext (Set.ext fun p => ?_)
  rw [mem_iff_homogeneousCore 𝒜 h₁, mem_iff_homogeneousCore 𝒜 h₂]
  by_cases hirr : HomogeneousIdeal.irrelevant 𝒜 ≤ p.asIdeal.homogeneousCore 𝒜
  · have hz : (⟨(p.asIdeal.homogeneousCore 𝒜).toIdeal,
        Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) p.2⟩ : PrimeSpectrum A) ∈
        PrimeSpectrum.zeroLocus (HomogeneousIdeal.irrelevant 𝒜 : Set A) := fun _ ha => hirr ha
    exact iff_of_true (z₁ hz) (z₂ hz)
  · exact Set.ext_iff.1 h ⟨p.asIdeal.homogeneousCore 𝒜, Ideal.IsPrime.homogeneousCore p.2, hirr⟩

/-- Degenerate: for the identity embedding `𝔸^σ ↪ 𝔸^σ` (`I = 0`) the conormal vanishes,
`T*(Y) = T*(𝔸^σ)`.
Catalogue: rt-con-singular-support. -/
theorem conormal_bot {σ : Type} [Finite σ] (y : σ → ℚ) :
    conormal (⊥ : Ideal (MvPolynomial σ ℚ)) y = ⊥ :=
  Submodule.span_eq_bot.2 fun ν ⟨g, hg, e⟩ => by
    rw [Ideal.mem_bot] at hg; rw [e, hg]; funext i; simp only [map_zero, Pi.zero_apply]

/-- For the origin `Y = {x = 0} ⊆ 𝔸¹`, `N_0 = k`, so `T*_0(Y) = 0`.
Catalogue: rt-con-singular-support. -/
theorem conormal_origin :
    conormal (Ideal.span {X ()} : Ideal (MvPolynomial Unit ℚ)) (fun _ => 0) = ⊤ := by
  refine eq_top_iff.2 fun ν _ => ?_
  have hν : ν = ν () • fun _ => (1 : ℚ) := by funext u; cases u; simp only [Pi.smul_apply,
                                                                     smul_eq_mul, mul_one]
  rw [hν]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X (), Ideal.mem_span_singleton_self _,
    by funext i; cases i; simp only [eval_zero', pderiv_X, Pi.single_eq_same, map_one]⟩)

/-- Characterisation: `δ_M` corepresents `F ↦ Hom(ℚ_ℓ, ι_M^! F)` (`ι_! ⊣ ι^!`).
Catalogue: rt-con-object-m-geometric-point-m. -/
theorem PointInclusionFunctors.delta_corepresents {Dpt : Type} [Category.{0} Dpt]
    [MonoidalCategory Dpt] {D : Type} [Category.{0} D] (P : PointInclusionFunctors Dpt D) (F : D) :
    Nonempty ((P.delta ⟶ F) ≃ (𝟙_ Dpt ⟶ P.upperShriek.obj F)) :=
  ⟨P.adjShriek.homEquiv _ _⟩

/-- Degenerate: for the point itself (`Bun_n = pt`, `ι = id`), `δ = ℚ_ℓ`.
Catalogue: rt-con-object-m-geometric-point-m. -/
theorem PointInclusionFunctors.delta_id {Dpt : Type} [Category.{0} Dpt] [MonoidalCategory Dpt] :
    (PointInclusionFunctors.mk (𝟭 Dpt) (𝟭 Dpt) (𝟭 Dpt) (𝟭 Dpt) Adjunction.id
      Adjunction.id).delta = 𝟙_ Dpt :=
  rfl

/-- The ideal of the line `Y = {x₁ = 0}` in `𝔸² = Spec ℚ[x₀, x₁]`. -/
noncomputable def lineIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 1}

/-- Value: along the line `Y = {x₁ = 0}` of the plane, the conormal `N_y` is the line of `dx₁`.
Catalogue: rt-con-singular-support. -/
theorem mem_conormal_lineIdeal {y : Fin 2 → ℚ} (hy : y 1 = 0) (ξ : Fin 2 → ℚ) :
    ξ ∈ conormal lineIdeal y ↔ ξ 0 = 0 := by
  refine ⟨fun h => ?_, fun h0 => ?_⟩
  · have hsub : conormal lineIdeal y ≤ LinearMap.ker (LinearMap.proj 0) := by
      refine Submodule.span_le.2 ?_
      rintro ν ⟨g, hg, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg
      simp only [Fin.isValue, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
          hy, zero_mul, add_zero, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_proj,
          Function.eval, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, map_zero,
          mul_zero]
    exact hsub h
  · have : ξ = ξ 1 • fun i => eval y (pderiv i (X 1 : MvPolynomial (Fin 2) ℚ)) := by
      funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, h0, pderiv_X, Pi.smul_apply,
                                    ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
                                    map_zero, smul_eq_mul, mul_zero, Fin.mk_one, Pi.single_eq_same,
                                    map_one, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X 1, Ideal.mem_span_singleton_self _, rfl⟩)

/-- The group homomorphism `1 → ℤ`,
    whose classifying map `pt → B(ℤ)` is the geometric point. -/
def classifyingPointHom : Unit →* Multiplicative ℤ := 1

/-- The sheaf functors of the geometric point `ι : pt → B(ℤ)` of the classifying stack of `ℤ`
(not a closed embedding): `D(B ℤ) = Rep ℚ ℤ`, `ι^* = ι^! = res` along `1 → ℤ`, `ι_! = ind`
(left adjoint of `res`) and `ι_* = coind` (right adjoint of `res`).
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands correspondence,
§1.4, prose. -/
noncomputable def classifyingPointFunctors :
    PointInclusionFunctors (Rep.{0} ℚ Unit) (Rep.{0} ℚ (Multiplicative ℤ)) where
  upperStar := Rep.resFunctor classifyingPointHom
  lowerStar := Rep.coindFunctor ℚ classifyingPointHom
  lowerShriek := Rep.indFunctor ℚ classifyingPointHom
  upperShriek := Rep.resFunctor classifyingPointHom
  adjStar := Rep.resCoindAdjunction ℚ classifyingPointHom
  adjShriek := Rep.indResAdjunction ℚ classifyingPointHom

/-- The regular representation `ℚ[ℤ]` has no nonzero invariants. -/
theorem leftRegular_invariant_eq_zero (w : (Rep.leftRegular ℚ (Multiplicative ℤ)).V)
    (hw : ∀ g, (Rep.leftRegular ℚ (Multiplicative ℤ)).ρ g w = w) : w = 0 := by
  set c := MonoidAlgebra.coeffLinearEquiv ℚ w with hc
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne ((MonoidAlgebra.coeffLinearEquiv ℚ).injective (by
    rw [← hc, h, map_zero]))
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hc0
  have key (g : Multiplicative ℤ) : c (g * x) = c x := by
    have := congrArg (fun w => MonoidAlgebra.coeffLinearEquiv ℚ w (g * x)) (hw g)
    simp only [Representation.ofMulAction_def] at this
    simpa only [hc, MonoidAlgebra.coeffLinearEquiv_apply, smul_eq_mul, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lmapDomain_apply,
        MonoidAlgebra.coeffLinearEquiv_symm_apply,
            Finsupp.mapDomain_apply (mul_right_injective g)] using this.symm
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset c.support
  have := key (y * x⁻¹)
  rw [inv_mul_cancel_right] at this
  exact hy (Finsupp.mem_support_iff.2 (this ▸ Finsupp.mem_support_iff.1 hx))

/-- `ℚ → res ℚ[ℤ]`, `1 ↦ [0]`. -/
noncomputable def classifyingPointToRegular : 𝟙_ (Rep.{0} ℚ Unit) ⟶
    (Rep.resFunctor classifyingPointHom).obj (Rep.leftRegular ℚ (Multiplicative ℤ)) :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton ℚ _ (MonoidAlgebra.single 1 1), fun g => by
    rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩

/-- Characterisation (`ι_M` not a closed embedding): `δ_M = ι_!(ℚ_ℓ) ≇ ι_*(ℚ_ℓ)` for the point
`pt → B(ℤ)`: `ind ℚ = ℚ[ℤ]` has no nonzero invariants, while `coind ℚ = (ℤ → ℚ)` contains the
constants.
Catalogue: rt-con-object-m-geometric-point-m. -/
theorem classifyingPointFunctors_delta_not_iso_lowerStar :
    ¬ Nonempty (classifyingPointFunctors.delta ≅
      classifyingPointFunctors.lowerStar.obj (𝟙_ (Rep.{0} ℚ Unit))) := by
  rintro ⟨e⟩
  replace e : (Rep.indFunctor ℚ classifyingPointHom).obj (𝟙_ (Rep.{0} ℚ Unit)) ≅
    (Rep.coindFunctor ℚ classifyingPointHom).obj (𝟙_ (Rep.{0} ℚ Unit)) := e
  let Λ := (Rep.indResAdjunction ℚ classifyingPointHom).homEquiv _ _ |>.symm
    classifyingPointToRegular
  have hΛ (h : Multiplicative ℤ) (a : ℚ) :
      Λ.hom (Representation.IndV.mk classifyingPointHom _ h a) =
      MonoidAlgebra.single h⁻¹ a := by
    simp only [Λ, Rep.indResAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      LinearEquiv.coe_toEquiv_symm, Rep.indResHomEquiv_symm_apply, classifyingPointToRegular]
    erw [Representation.Coinvariants.lift_mk]
    · simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, Rep.res_obj_ρ, ConcreteCategory.hom_ofHom,
          MonoidAlgebra.coeffLinearEquiv, TensorProduct.mk_apply, TensorProduct.lift.tmul,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Equiv.linearEquiv_apply,
          MonoidAlgebra.coeffEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lift_apply, zero_smul,
          Finsupp.sum_single_index, one_smul, LinearMap.toSpanSingleton_apply,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one, Representation.ofMulAction_single]
    · intro x; rw [Subsingleton.elim x 1, map_one]; rfl
  let Λ' : MonoidAlgebra ℚ (Multiplicative ℤ) →ₗ[ℚ]
      Representation.IndV classifyingPointHom (𝟙_ (Rep.{0} ℚ Unit)).ρ :=
    (Finsupp.linearCombination ℚ fun g =>
      Representation.IndV.mk classifyingPointHom _ g⁻¹ (1 : ℚ)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hinj (v) : Λ' (Λ.hom v) = v := by
    have : Λ' ∘ₗ Λ.hom.toLinearMap = LinearMap.id :=
      Representation.IndV.hom_ext _ _ fun h => LinearMap.ext_ring (by
        change Λ' (Λ.hom (Representation.IndV.mk classifyingPointHom _ h (1 : ℚ))) =
          Representation.IndV.mk classifyingPointHom _ h (1 : ℚ)
        rw [hΛ]
        simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, LinearMap.coe_comp, Function.comp_apply,
            TensorProduct.mk_apply, MonoidAlgebra.coeffLinearEquiv, LinearEquiv.coe_coe,
            Equiv.linearEquiv_apply, MonoidAlgebra.coeffEquiv_apply, MonoidAlgebra.coeff_single,
            Finsupp.linearCombination_single, inv_inv, one_smul, Λ'])
    exact LinearMap.congr_fun this v
  let c : ((Rep.coindFunctor ℚ classifyingPointHom).obj (𝟙_ (Rep.{0} ℚ Unit))).V :=
    ⟨fun _ => (1 : ℚ), fun g _ => by rw [Subsingleton.elim g 1, map_one]; rfl⟩
  have hv (h) :
      ((Rep.indFunctor ℚ classifyingPointHom).obj (𝟙_ (Rep.{0} ℚ Unit))).ρ h (e.inv.hom c) =
      e.inv.hom c := by
    rw [← Rep.hom_comm_apply]; rfl
  have hΛv : Λ.hom (e.inv.hom c) = 0 :=
    leftRegular_invariant_eq_zero _ fun g => by rw [← Rep.hom_comm_apply, hv]
  have h0 : e.inv.hom c = 0 := by rw [← hinj (e.inv.hom c), hΛv, map_zero]
  have h1 : c = 0 := by
    have := congrArg (fun f => Rep.Hom.hom f c) e.inv_hom_id
    simp only [Rep.hom_comp, Rep.hom_id] at this
    have h2 : c = e.hom.hom (e.inv.hom c) := this.symm
    rw [h2, h0, map_zero]
  have := congrArg (fun x => x.1 1) h1
  simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, ZeroMemClass.coe_zero, Pi.zero_apply, one_ne_zero,
      c] at this

end AlgebraicGeometry

