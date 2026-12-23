import Canon.AlgebraicGeometry.Group.FiniteFlat.Discriminant

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct
open scoped MonObj

noncomputable section

/-- A uniformiser (`v π = exp(-1)`, i.e. `ord π = 1`) has `a = 1 ∈ ℤ/p`.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem Valuation.kummerOrd_uniformizer {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (p : ℕ) (π : Kˣ)
    (hπ : v π =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    v.kummerOrd p (QuotientGroup.mk π) = Multiplicative.ofAdd 1 := by
  have h : WithZero.unitsWithZeroEquiv (Units.map (v : K →* WithZero (Multiplicative ℤ)) π) =
      Multiplicative.ofAdd (-1 : ℤ) := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]
    exact hπ
  simp [Valuation.kummerOrd, h]

/-- If `R → B` is bijective (`N = Spec B` the trivial group), the discriminant ideal is `(1)`.
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
theorem Algebra.discrSpanIdeal_eq_top_of_bijective (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [Nontrivial R] (h : Function.Bijective (algebraMap R B)) :
    Algebra.discrSpanIdeal R B = ⊤ := by
  let e : R ≃ₐ[R] B := AlgEquiv.ofBijective (Algebra.ofId R B) h
  have : Module.Free R B := .of_equiv e.toLinearEquiv
  have : Module.Finite R B := .equiv e.toLinearEquiv
  have hn : Module.finrank R B = 1 := e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self R)
  have : Unique (Fin (Module.finrank R B)) := by rw [hn]; infer_instance
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨fun _ => 1, ?_⟩
  show Algebra.discr R (fun _ : Fin (Module.finrank R B) => (1 : B)) = 1
  rw [Algebra.discr_def, Matrix.det_unique]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_one]
  rw [← map_one (algebraMap R B), Algebra.trace_algebraMap, hn, one_smul]

/-- For `B` finite free over `R`, `discrSpanIdeal R B` is `Algebra.discrIdeal R B`, the principal
ideal of the discriminant of a basis: each `n`-tuple is `b ᵥ* P`, of discriminant
`det P ^ 2 · disc b`. Catches tuples of the wrong length or a span over non-square matrices.
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
theorem Algebra.discrSpanIdeal_eq_discrIdeal (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [Module.Free R B] [Module.Finite R B] :
    Algebra.discrSpanIdeal R B = Algebra.discrIdeal R B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let b := Module.Free.chooseBasis R B
  let e : Fin (Module.finrank R B) ≃ Module.Free.ChooseBasisIndex R B :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex R B).symm).symm
  let b' := b.reindex e.symm
  have hb' : Algebra.discr R b' = Algebra.discr R b := by
    rw [show (b' : _ → B) = b ∘ e.symm.symm from funext fun i => by simp [b']]
    exact Algebra.discr_reindex R b e.symm
  apply le_antisymm
  · rw [Algebra.discrSpanIdeal, Ideal.span_le]
    rintro _ ⟨c, rfl⟩
    have hc : c = Matrix.vecMul b'
        ((Matrix.of fun i j => b'.repr (c j) i).map (algebraMap R B)) := by
      funext j
      conv_lhs => rw [← b'.sum_repr (c j)]
      simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]
    rw [hc]
    dsimp only
    rw [Algebra.discr_of_matrix_vecMul, hb', Algebra.discrIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Algebra.discrIdeal, Ideal.span_le, Set.singleton_subset_iff, ← hb']
    exact Ideal.subset_span ⟨b', rfl⟩

/-- A finite-dimensional algebra with a nonzero nilpotent (e.g. `α_p`, `μ_p` in characteristic
`p`) has discriminant ideal `0`: its trace form is degenerate. Catches a constant `(1)`.
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
theorem Algebra.discrSpanIdeal_eq_bot_of_isNilpotent {K B : Type*} [Field K] [CommRing B]
    [Algebra K B] [FiniteDimensional K B] (x : B) (hx0 : x ≠ 0) (hx : IsNilpotent x) :
    Algebra.discrSpanIdeal K B = ⊥ := by
  have : Nontrivial B := ⟨⟨x, 0, hx0⟩⟩
  unfold Algebra.discrSpanIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨b, rfl⟩
  by_cases hb : LinearIndependent K b
  · have : Nonempty (Fin (Module.finrank K B)) := ⟨⟨0, Module.finrank_pos⟩⟩
    let bb := basisOfLinearIndependentOfCardEqFinrank hb (Fintype.card_fin _)
    have hbb : (bb : Fin _ → B) = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have hdeg : ¬ (Algebra.traceForm K B).Nondegenerate := by
      intro hnd
      refine hx0 (hnd.1 x fun y => ?_)
      rw [Algebra.traceForm_apply]
      have hn : IsNilpotent (x * y) := (Commute.all x y).isNilpotent_mul_right hx
      have := LinearMap.isNilpotent_trace_of_isNilpotent (hn.map (Algebra.lmul K B))
      exact this.eq_zero
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bb] at hdeg
    push Not at hdeg
    show Algebra.discr K b = 0
    rw [← hbb, Algebra.discr_def]
    convert hdeg using 2
    ext i j
    simp [Algebra.traceMatrix_apply]
  · exact Algebra.discr_zero_of_not_linearIndependent K hb

namespace AlgebraicGeometry.GroupScheme

open Scheme

variable {S : Scheme.{u}}

/-- The group `ℤ/2`, written multiplicatively, in universe `u`. -/
abbrev ZTwo : Type u := Multiplicative (ULift.{u} (ZMod 2))

/-- The codiagonal `∐_{ℤ/2} S → S` is not injective on points when `S ≠ ∅`. -/
theorem sigmaDesc_not_injective (x : S) :
    ¬ Function.Injective (Sigma.desc fun _ : ZTwo.{u} => 𝟙 S) := by
  intro hinj
  have key (a : ZTwo.{u}) :
      (Sigma.desc fun _ : ZTwo.{u} => 𝟙 S) (Sigma.ι (fun _ => S) a x) = x := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; rfl
  have h := hinj ((key (Multiplicative.ofAdd (ULift.up 0))).trans
    (key (Multiplicative.ofAdd (ULift.up 1))).symm)
  have h' := congrArg (fun y => ((sigmaMk fun _ : ZTwo.{u} => S).symm y).1) h
  simp only [← sigmaMk_mk, Homeomorph.symm_apply_apply] at h'
  exact absurd (congrArg (fun z => (Multiplicative.toAdd z).down) h') (by decide)

/-- The identity of a group scheme is an embedding.
Catalogue: nt-def-closed-immersion-of-group-schemes. -/
theorem isEmbedding_id (G : Over S) [GrpObj G] : IsEmbedding (𝟙 G) :=
  ⟨inferInstance, by rw [Over.id_left]; infer_instance⟩

/-- The trivial group scheme over `S` is finite flat of order `1`. -/
theorem isFiniteFlatOfOrder_one_tensorUnit : IsFiniteFlatOfOrder (𝟙_ (Over S)) 1 :=
  ⟨inferInstance, show IsFinite (𝟙 S) from inferInstance, show Flat (𝟙 S) from inferInstance,
    show LocallyOfFinitePresentation (𝟙 S) from inferInstance, Nat.one_pos,
    fun s => congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 S)) s⟩

/-- The identity of the trivial group scheme over `Spec ℤ` is an embedding (degenerate case).
Catches a definition demanding a proper subgroup, or one no concrete map can satisfy.
Catalogue: nt-def-closed-immersion-of-group-schemes. -/
theorem isEmbedding_id_tensorUnit_specInt : IsEmbedding (𝟙 (𝟙_ (Over (Spec (.of ℤ))))) :=
  isEmbedding_id _

/-- The counit `(ℤ/2)_S → 1` is a homomorphism but not an embedding over a nonempty base: it is
not injective on points.
Catalogue: nt-def-closed-immersion-of-group-schemes. -/
theorem not_isEmbedding_toUnit_constant (x : S) :
    ¬ IsEmbedding (toUnit (constant S ZTwo.{u}).X) := by
  rintro ⟨-, h⟩
  apply sigmaDesc_not_injective x
  have hw : (toUnit (constant S ZTwo.{u}).X).left = Sigma.desc fun _ : ZTwo.{u} => 𝟙 S :=
    (Category.comp_id _).symm.trans (Over.w (toUnit (constant S ZTwo.{u}).X))
  rw [← hw]
  exact (@Scheme.Hom.isClosedEmbedding _ _ _ h).injective

variable (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The trivial group scheme has height `0`.
Catalogue: nt-def-height-of-a-finite-group-scheme. -/
theorem hasHeight_zero_tensorUnit : HasHeight p hS (𝟙_ (Over S)) 0 := by
  refine ⟨?_, fun _ _ => Nat.zero_le _⟩
  change 𝟙 S = 𝟙 S ≫ 𝟙 S ≫ 𝟙 S
  simp

/-- The height of the trivial group scheme is unique: it is `0`.
Catalogue: nt-def-height-of-a-finite-group-scheme. -/
theorem HasHeight.eq_zero_of_tensorUnit {h : ℕ} (hh : HasHeight p hS (𝟙_ (Over S)) h) :
    h = 0 :=
  Nat.le_zero.1 (hh.2 (hasHeight_zero_tensorUnit p hS).1)

/-- The constant group scheme `(ℤ/2)_S` over a nonempty base does not have height `0`
(`F^0 = id` is not the zero map).
Catalogue: nt-def-height-of-a-finite-group-scheme. -/
theorem not_hasHeight_zero_constant (x : S) :
    ¬ HasHeight p hS (constant S ZTwo.{u}).X 0 := by
  rintro ⟨hk, -⟩
  have hk' : 𝟙 (constant S ZTwo.{u}).X.left = (constant S ZTwo.{u}).X.hom ≫ 𝟙 S ≫
      (η[(constant S ZTwo.{u}).X] : 𝟙_ _ ⟶ (constant S ZTwo.{u}).X).left := hk
  rw [Category.id_comp] at hk'
  generalize (η[(constant S ZTwo.{u}).X] : 𝟙_ _ ⟶ (constant S ZTwo.{u}).X).left = e at hk'
  apply sigmaDesc_not_injective x
  intro y₁ y₂ hy
  exact (congrArg (fun f => f y₁) hk').trans
    (Eq.trans (show e ((constant S ZTwo.{u}).X.hom y₁) = e ((constant S ZTwo.{u}).X.hom y₂) from
      congrArg e hy) (congrArg (fun f => f y₂) hk').symm)

/-- A finite flat group scheme is its own maximal finite subgroup scheme.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
theorem nonempty_maximalFiniteSubgroup_of_isFiniteFlatOfOrder (G : Over S) [GrpObj G] (r : ℕ)
    (hG : IsFiniteFlatOfOrder G r) : Nonempty (MaximalFiniteSubgroup G) :=
  ⟨{ sub := G, incl := 𝟙 G, isEmbedding := isEmbedding_id G, order := r,
     isFiniteFlatOfOrder := hG, maximal := fun _ _ j _ _ => ⟨j, Category.comp_id j⟩ }⟩

/-- If `G` is finite, every maximal finite subgroup scheme is all of `G`: its inclusion has a
section.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
theorem MaximalFiniteSubgroup.exists_section {G : Over S} [GrpObj G]
    (M : MaximalFiniteSubgroup G) (hG : IsFinite G.hom) : ∃ k : G ⟶ M.sub, k ≫ M.incl = 𝟙 G :=
  M.maximal G (𝟙 G) (isEmbedding_id G) hG

/-- The trivial group scheme over `Spec ℤ` is its own maximal finite subgroup scheme (degenerate
case). Catches a carrier that cannot be built for the trivial group (e.g. demanding `N^f ≠ N`).
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
theorem nonempty_maximalFiniteSubgroup_tensorUnit_specInt :
    Nonempty (MaximalFiniteSubgroup (𝟙_ (Over (Spec (.of ℤ))))) :=
  nonempty_maximalFiniteSubgroup_of_isFiniteFlatOfOrder _ 1 isFiniteFlatOfOrder_one_tensorUnit

/-- `d_v^f` is the discriminant ideal of the ring `Γ(N^f, O)` of the maximal finite subgroup, over
`O` through its structure map. Catches the discriminant of the ambient `N` instead of `N^f`.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
theorem MaximalFiniteSubgroup.discriminant_eq {O : CommRingCat.{u}} {G : Over (Spec O)}
    [GrpObj G] (M : MaximalFiniteSubgroup G) :
    letI := ((ΓSpecIso O).inv ≫ M.sub.hom.appTop).hom.toAlgebra
    M.discriminant = Algebra.discrSpanIdeal O Γ(M.sub.left, ⊤) :=
  rfl

/-- If `N^f = S` (its structure map is an isomorphism, e.g. `N^f` the trivial group), then
`d_v^f = (1)`. Catches a discriminant that is `⊥` or read off the ambient `N`.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
theorem MaximalFiniteSubgroup.discriminant_eq_top_of_isIso {O : CommRingCat.{u}} [Nontrivial O]
    {G : Over (Spec O)} [GrpObj G] (M : MaximalFiniteSubgroup G) [IsIso M.sub.hom] :
    M.discriminant = ⊤ := by
  let := ((ΓSpecIso O).inv ≫ M.sub.hom.appTop).hom.toAlgebra
  have : IsIso M.sub.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map M.sub.hom.op))
  exact Algebra.discrSpanIdeal_eq_top_of_bijective O Γ(M.sub.left, ⊤)
    (asIso ((ΓSpecIso O).inv ≫ M.sub.hom.appTop)).commRingCatIsoToRingEquiv.bijective

/-- The `T`-point of `μ_n` attached to `φ : Γ(S)[ℤ/n] → Γ(T)` has coordinate `φ [1]`. Catches a
coordinate read off at `[0]` (always `1`) or at another group element.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem muPointCoord_symm {n : ℕ} {T : Over S}
    (φ : {f : CommRingCat.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) ⟶ Γ(T.left, ⊤) //
      CommRingCat.ofHom (algebraMap _ _) ≫ f = T.hom.appTop}) :
    muPointCoord (n := n) ((baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
      (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))) T).symm φ) =
      φ.1.hom (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) := by
  unfold muPointCoord
  rw [Equiv.apply_symm_apply]

/-- `constantOne` is the `T`-point of `(ℤ/p)_S` given by the constant function `1`. Catches the
identity point `0` (then `π⁻¹(1)` would be `μ_p` itself, not the Kummer torsor).
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem homEquiv_constantOne (T : Over S) :
    (constantRepresentableBy S (Multiplicative (ULift.{u} (ZMod p)))).homEquiv (constantOne p T) =
      LocallyConstant.const _ (Multiplicative.ofAdd (ULift.up 1)) := by
  exact Equiv.apply_symm_apply _ _

/-- `constantOne` is natural, its pullback along `g : T' ⟶ T` is `constantOne` of `T'`. -/
theorem comp_constantOne {T T' : Over S} (g : T' ⟶ T) :
    g ≫ constantOne p T = constantOne p T' := by
  exact (constantRepresentableBy S (Multiplicative (ULift.{u} (ZMod p)))).comp_homEquiv_symm
    (LocallyConstant.const T.left (Multiplicative.ofAdd (ULift.up 1))) g

/-- An extension with trivial class `α(N) = [cᵖ]` has a `K`-point over `1 ∈ ℤ/p`.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem MuExtension.exists_section_of_alpha_eq_pow {K : Type u} [Field K] {q : ℕ}
    [Fact q.Prime] (E : MuExtension K q) (c : Kˣ) (hc : E.alpha = c ^ q) :
    ∃ x : Over.mk (𝟙 (Spec (.of K))) ⟶ E.N.X, x ≫ E.π = constantOne q _ :=
  ⟨_, ((E.torsor _).symm ⟨((ΓSpecIso (.of K)).inv ≫
    (Over.mk (𝟙 (Spec (.of K)))).hom.appTop).hom c,
    by rw [hc, Units.val_pow_eq_pow_val, map_pow]⟩).2⟩

/-- `a(N) = 1` when `α(N)` is the class of a uniformiser (`ord alpha = 1`). Catches an
`alphaClass` recording a twist of the torsor's `alpha` (its inverse gives `a = -1`).
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem MuExtension.kummerOrd_alphaClass {K : Type u} [Field K] {q : ℕ} [Fact q.Prime]
    (E : MuExtension K q) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : v E.alpha =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    v.kummerOrd q E.alphaClass = Multiplicative.ofAdd 1 :=
  Valuation.kummerOrd_uniformizer v q E.alpha hv

/-- `a(N) = 1 ∈ ℤ/p` when `alpha` is a uniformiser. Catches `a(N)` read off `alpha⁻¹` or at `ord`
without reduction.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem MuExtension.aInv_eq_ofAdd_one {K : Type u} [Field K] {q : ℕ} [Fact q.Prime]
    (E : MuExtension K q) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : v E.alpha =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    E.aInv v = Multiplicative.ofAdd 1 :=
  E.kummerOrd_alphaClass v hv

/-- `α(N)` is an invariant of `(N, i, π)`: two Kummer structures on the same extension have the
same class, given a point of `N` over `1 ∈ ℤ/p` over an extension `L/K` whose elements fixed by
all `K`-automorphisms lie in `K` (e.g. a Galois splitting field of `Xᵖ - alpha`). Catches a torsor
bijection not natural in `T` (then `alpha = 2` and `alpha = 4` both fit the class-`[2]` extension
over `ℚ` at `p = 3`).
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
theorem MuExtension.alphaClass_eq_of_point {K : Type u} [Field K] {q : ℕ} [Fact q.Prime]
    (E E' : MuExtension K q) (hN : E.N = E'.N) (hi : HEq E.i E'.i) (hπ : HEq E.π E'.π)
    (L : Type u) [Field L] [Algebra K L]
    (hL : ∀ z : L, (∀ σ : L ≃ₐ[K] L, σ z = z) → z ∈ Set.range (algebraMap K L))
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ E.N.X)
    (hx : x ≫ E.π = constantOne q _) : E.alphaClass = E'.alphaClass := by
  revert hN hi hπ x hx
  obtain ⟨N, i, π, -, hπm, ker, α, t, tsmul, tnat⟩ := E
  obtain ⟨N', i', π', -, -, -, α', t', tsmul', tnat'⟩ := E'
  intro hN hi hπ x hx
  dsimp only at hN hi hπ x hx ⊢
  subst hN
  cases hi
  cases hπ
  have := hπm
  let TL : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  let φ : Γ(TL.left, ⊤) →+* L := (ΓSpecIso (CommRingCat.of L)).hom.hom
  have hα (a : K) : φ (((ΓSpecIso (.of K)).inv ≫ TL.hom.appTop).hom a) = algebraMap K L a := by
    change ((ΓSpecIso (.of K)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop ≫
      (ΓSpecIso (CommRingCat.of L)).hom).hom a = _
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hyq : φ (t TL ⟨x, hx⟩).1 ^ q = algebraMap K L α := by
    rw [← map_pow, (t TL ⟨x, hx⟩).2, hα]
  have hyq' : φ (t' TL ⟨x, hx⟩).1 ^ q = algebraMap K L α' := by
    rw [← map_pow, (t' TL ⟨x, hx⟩).2, hα]
  have hy0 : φ (t TL ⟨x, hx⟩).1 ≠ 0 := fun h => by
    rw [h, zero_pow hq] at hyq
    exact α.ne_zero ((algebraMap K L).injective (hyq.symm.trans (map_zero _).symm))
  have hy0' : φ (t' TL ⟨x, hx⟩).1 ≠ 0 := fun h => by
    rw [h, zero_pow hq] at hyq'
    exact α'.ne_zero ((algebraMap K L).injective (hyq'.symm.trans (map_zero _).symm))
  have key (σ : L ≃ₐ[K] L) :
      σ (φ (t TL ⟨x, hx⟩).1 / φ (t' TL ⟨x, hx⟩).1) =
        φ (t TL ⟨x, hx⟩).1 / φ (t' TL ⟨x, hx⟩).1 := by
    let g : TL ⟶ TL := Over.homMk (Spec.map (CommRingCat.ofHom (σ : L →+* L))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact σ.commutes a)
    have hg (z : Γ(TL.left, ⊤)) : φ (g.left.appTop.hom z) = σ (φ z) := by
      change ((Spec.map (CommRingCat.ofHom (σ : L →+* L))).appTop ≫
        (ΓSpecIso (CommRingCat.of L)).hom).hom z = _
      rw [Scheme.ΓSpecIso_naturality]
      rfl
    have hgx : (g ≫ x) ≫ π = constantOne q TL := by
      rw [Category.assoc, hx, comp_constantOne]
    have hd : ((g ≫ x) * x⁻¹) ≫ π = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hgx, hx, mul_inv_cancel]
    obtain ⟨ζ, hζ, -⟩ := ker TL _ hd
    have he : g ≫ x = ζ ≫ i * x := by rw [hζ, inv_mul_cancel_right]
    have hgx' : (ζ ≫ i * x) ≫ π = constantOne q TL := he ▸ hgx
    have hsub : (⟨g ≫ x, hgx⟩ : {z : TL ⟶ N.X // z ≫ π = constantOne q TL}) =
        ⟨ζ ≫ i * x, hgx'⟩ := Subtype.ext he
    have h1 : σ (φ (t TL ⟨x, hx⟩).1) = φ (muPointCoord ζ) * φ (t TL ⟨x, hx⟩).1 := by
      rw [← hg, ← tnat g x hx hgx, hsub, tsmul TL ζ x hx hgx', map_mul]
    have h1' : σ (φ (t' TL ⟨x, hx⟩).1) = φ (muPointCoord ζ) * φ (t' TL ⟨x, hx⟩).1 := by
      rw [← hg, ← tnat' g x hx hgx, hsub, tsmul' TL ζ x hx hgx', map_mul]
    have hc : φ (muPointCoord ζ) ≠ 0 := fun h => by
      rw [h, zero_mul] at h1'
      exact hy0' (σ.injective (h1'.trans (map_zero σ).symm))
    rw [map_div₀, h1, h1', mul_div_mul_left _ _ hc]
  obtain ⟨k, hk⟩ := hL _ key
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [map_zero] at hk
    exact div_ne_zero hy0 hy0' hk.symm
  have hkq : algebraMap K L (k ^ q * α') = algebraMap K L α := by
    rw [map_mul, map_pow, hk, div_pow, hyq, hyq', div_mul_cancel₀ _ (by
      rw [← hyq']; exact pow_ne_zero _ hy0')]
  have hkq' : k ^ q * (α' : K) = α := (algebraMap K L).injective hkq
  refine QuotientGroup.eq.2 ⟨(Units.mk0 k hk0)⁻¹, Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, Units.val_mk0, ← hkq', inv_pow, mul_inv, mul_assoc,
    inv_mul_cancel₀ (Units.ne_zero α'), mul_one]

end AlgebraicGeometry.GroupScheme

/-- The trivial group scheme `Spec R` has unit discriminant ideal.
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
theorem Algebra.discrSpanIdeal_self (R : Type*) [CommRing R] [Nontrivial R] :
    Algebra.discrSpanIdeal R R = ⊤ := by
  have : Unique (Fin (Module.finrank R R)) := by rw [Module.finrank_self]; infer_instance
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨fun _ => 1, ?_⟩
  simp [Algebra.discr_def, Matrix.det_unique, Algebra.traceMatrix_apply]

/-- The zero algebra (`N = ∅`, order `0`) has unit discriminant ideal: the empty tuple has
discriminant `det (0 × 0) = 1`. Catches the bare trace ideal (here `⊥`) and tuples of length
`finrank + 1`.
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
theorem Algebra.discrSpanIdeal_punit (R : Type*) [CommRing R] [Nontrivial R] :
    Algebra.discrSpanIdeal R PUnit.{u + 1} = ⊤ := by
  have : IsEmpty (Fin (Module.finrank R PUnit.{u + 1})) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨isEmptyElim, ?_⟩
  simp [Algebra.discr_def]

namespace FiniteCommGroupScheme

/-- `μ_2 = Spec ℚ[ℤ/2]` over `ℚ`. -/
abbrev muTwoRat : FiniteCommGroupScheme ℚ where
  carrier := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
  finiteDimensional := Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℚ).symm

/-- `μ_2` over `ℚ` is not local (`ℚ[ℤ/2] ≅ ℚ × ℚ`), via the idempotent `(1 + g)/2`. -/
theorem muTwoRat_not_isInfinitesimal : ¬ muTwoRat.IsInfinitesimal := by
  intro hloc
  have : IsLocalRing (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := hloc
  set g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) := MonoidAlgebra.of ℚ _ (.ofAdd 1) with hgdef
  set h : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) := algebraMap ℚ _ (1 / 2) with hhdef
  have hg : g * g = 1 := by
    rw [hgdef, ← map_mul,
      show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide, map_one]
  have h2 : h * 2 = 1 := by
    rw [hhdef, ← map_ofNat (algebraMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) 2,
      ← map_mul]
    norm_num
    exact MonoidAlgebra.one_def.symm
  have he : h * (1 + g) * (1 - h * (1 + g)) = 0 := by
    linear_combination (-(h * (1 + g))) * h2 - h ^ 2 * hg
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (h * (1 + g)) with hu | hu
  · have h1 : h * (1 + g) = 1 := (sub_eq_zero.1 ((hu.mul_right_eq_zero).1 he)).symm
    have hg1 : g = 1 := by linear_combination 2 * h1 - (1 + g) * h2
    have := MonoidAlgebra.of_injective (hg1.trans (map_one (MonoidAlgebra.of ℚ _)).symm)
    exact absurd this (by decide)
  · have h0 : h * (1 + g) = 0 := (hu.mul_left_eq_zero).1 he
    have := congrArg (MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2)) 1) h0
    simp [hhdef, hgdef] at this

/-- `μ_2` over `ℚ` is not local-étale (it is not local).
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem not_isLocalEtale_muTwoRat : ¬ muTwoRat.IsLocalEtale :=
  fun h => muTwoRat_not_isInfinitesimal h.1

/-- `μ_2` over `ℚ` is not local-local (it is not local).
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem not_isLocalLocal_muTwoRat : ¬ muTwoRat.IsLocalLocal :=
  fun h => muTwoRat_not_isInfinitesimal h.1

/-- The trivial group scheme `Spec k` over `k` (`A(N) = k`). -/
abbrev trivialOfField (k : Type u) [Field k] : FiniteCommGroupScheme k where
  carrier := k

/-- The trivial group scheme is its own Cartier dual, `k ≅ k* = Hom_k(k, k)`,
`c ↦ (a ↦ a c)`. -/
def trivialOfFieldCartierDual (k : Type u) [Field k] : (trivialOfField k).CartierDual where
  dual := trivialOfField k
  pairing := (LinearMap.ringLmapEquivSelf k k k).symm
  pairing_mul x y := by
    ext
    simp [LinearMap.convMul_apply, LinearMap.ringLmapEquivSelf]
  pairing_one := by
    ext
    simp [LinearMap.convOne_def, LinearMap.ringLmapEquivSelf]
  dualDistrib_comul x := by
    ext
    simp [LinearMap.ringLmapEquivSelf, dualDistrib_apply]
  counit_eq x := by simp [LinearMap.ringLmapEquivSelf]
  pairing_antipode x := by
    ext
    simp [LinearMap.ringLmapEquivSelf]

/-- The trivial group scheme is local-étale (`k` is local, its dual `k` étale).
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem isLocalEtale_trivial (k : Type u) [Field k] : (trivialOfField k).IsLocalEtale :=
  ⟨(inferInstance : IsLocalRing k), trivialOfFieldCartierDual k,
    (inferInstance : Algebra.Etale k k)⟩

/-- The trivial group scheme is local-local (`k` and its dual `k` are local).
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem isLocalLocal_trivial (k : Type u) [Field k] : (trivialOfField k).IsLocalLocal :=
  ⟨(inferInstance : IsLocalRing k), trivialOfFieldCartierDual k, (inferInstance : IsLocalRing k)⟩

/-- A local-étale group scheme has an étale Cartier dual.
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem IsLocalEtale.exists_dual_isEtale {k : Type u} [Field k] {N : FiniteCommGroupScheme k}
    (h : N.IsLocalEtale) : ∃ D : N.CartierDual, D.dual.IsEtale :=
  h.2

/-- A local-local group scheme has a local Cartier dual.
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
theorem IsLocalLocal.exists_dual_isInfinitesimal {k : Type u} [Field k]
    {N : FiniteCommGroupScheme k} (h : N.IsLocalLocal) :
    ∃ D : N.CartierDual, D.dual.IsInfinitesimal :=
  h.2

end FiniteCommGroupScheme

namespace Bialgebra

/-- On the trivial group `Spec R`, `d` of a constant unit `c` is `c⁻¹` (`df(x,y) = f(xy)/f(x)f(y)`).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
theorem gmCoboundary₁_self (R : Type*) [CommRing R] (c : Rˣ) :
    gmCoboundary₁ R R c =
      (Units.map (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] R).toMonoidHom c)⁻¹ := by
  have hLR : Units.map (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] R).toMonoidHom c =
      Units.map (Algebra.TensorProduct.includeRight : R →ₐ[R] R ⊗[R] R).toMonoidHom c :=
    Units.ext (by simpa using TensorProduct.smul_tmul (c : R) (1 : R) (1 : R))
  have hΔ : Units.map (comulAlgHom R R).toMonoidHom c =
      Units.map (Algebra.TensorProduct.includeRight : R →ₐ[R] R ⊗[R] R).toMonoidHom c :=
    Units.ext (by simp)
  simp only [gmCoboundary₁, MonoidHom.mul_apply, MonoidHom.inv_apply, hΔ, hLR, mul_inv_cancel,
    one_mul]

/-- For a commutative group scheme (`B` cocommutative), `d f` is symmetric.
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
theorem gmSymmetrize_gmCoboundary₁ (R B : Type*) [CommRing R] [CommRing B] [Bialgebra R B]
    [Coalgebra.IsCocomm R B] (f : Bˣ) : gmSymmetrize R B (gmCoboundary₁ R B f) = 1 := by
  have h1 : Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom
      (Units.map (comulAlgHom R B).toMonoidHom f) =
      Units.map (comulAlgHom R B).toMonoidHom f :=
    Units.ext (Coalgebra.comm_comul (R := R) (f : B))
  have h2 : Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom
      (Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom f) =
      Units.map (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B).toMonoidHom f :=
    Units.ext (by simp)
  have h3 : Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom
      (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B).toMonoidHom f) =
      Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom f :=
    Units.ext (by simp)
  show Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom (gmCoboundary₁ R B f) *
    (gmCoboundary₁ R B f)⁻¹ = 1
  rw [mul_inv_eq_one]
  simp only [gmCoboundary₁, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, h1, h2,
    h3]
  rw [mul_right_comm]

/-- `Z²_S(N, G_m)_sym` consists of symmetric cochains.
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
theorem gmSymmCocycles_le (R B : Type*) [CommRing R] [CommRing B] [Bialgebra R B] :
    gmSymmCocycles R B ≤ gmSymmCochains R B :=
  inf_le_left

/-- For a commutative group scheme (`B` cocommutative), every coboundary `d f` is a symmetric
2-cochain. Catches `Mor_S(N², G_m)_sym` taken as the range, not the kernel, of `f ↦ f_sym`.
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
theorem gmCoboundary₁_mem_gmSymmCochains (R B : Type*) [CommRing R] [CommRing B] [Bialgebra R B]
    [Coalgebra.IsCocomm R B] (f : Bˣ) : gmCoboundary₁ R B f ∈ gmSymmCochains R B :=
  MonoidHom.mem_ker.2 (gmSymmetrize_gmCoboundary₁ R B f)

/-- `d` of the character cochain `f(x,y) = χ(x)` (`χ` grouplike, `Δχ = χ ⊗ χ`) is `χ(x)⁻¹`:
`χ(y) χ(xy)⁻¹ χ(x) χ(x)⁻¹`. Catches a `d` with `f(xy,z)` and `f(x,yz)` exchanged (that gives
`χ(x)⁻¹ χ(y)²`).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
theorem gmCoboundary₂_includeLeft (R B : Type*) [CommRing R] [CommRing B] [Bialgebra R B]
    (g : Bˣ) (hg : Coalgebra.comul (R := R) (g : B) = (g : B) ⊗ₜ[R] (g : B)) :
    gmCoboundary₂ R B
        (Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom g) =
      (Units.map
        (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] (B ⊗[R] B)).toMonoidHom g)⁻¹ := by
  set F := Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom g
  set x := Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] (B ⊗[R] B)).toMonoidHom g
  set y := Units.map ((Algebra.TensorProduct.includeRight : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)).comp
    Algebra.TensorProduct.includeLeft).toMonoidHom g
  have e1 : Units.map (Algebra.TensorProduct.includeRight :
      B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)).toMonoidHom F = y := Units.ext (by simp [F, y])
  have e2 : Units.map (Algebra.TensorProduct.map (AlgHom.id R B)
      (Bialgebra.comulAlgHom R B)).toMonoidHom F = x := Units.ext (by simp [F, x])
  have e3 : Units.map ((Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))).toMonoidHom F =
      x * y := Units.ext (by simp [F, x, y, hg])
  have e4 : Units.map ((Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
      Algebra.TensorProduct.includeLeft).toMonoidHom F = x :=
    Units.ext (by simp [F, x, ← Algebra.TensorProduct.one_def])
  change Units.map (Algebra.TensorProduct.includeRight :
      B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)).toMonoidHom F *
    Units.map (Algebra.TensorProduct.map (AlgHom.id R B)
      (Bialgebra.comulAlgHom R B)).toMonoidHom F *
    (Units.map ((Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))).toMonoidHom F *
    Units.map ((Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
      Algebra.TensorProduct.includeLeft).toMonoidHom F)⁻¹ = x⁻¹
  rw [e1, e2, e3, e4]
  group

end Bialgebra
