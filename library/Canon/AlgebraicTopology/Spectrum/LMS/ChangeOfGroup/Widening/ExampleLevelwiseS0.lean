import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Mathlib.Analysis.InnerProductSpace.l2Space

universe w u

noncomputable section

namespace CoordinateFree.FiniteGroupAction.WideningExample

open OnePoint

section Levels

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The map `S⁰ ∧ S^K → S⁰`, `(x, a) ↦ x` for `a ≠ ∞` when `P` holds (then `K = 0`), and the base
point `false` otherwise.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def diagMap (K : Submodule ℝ U) (P : Prop) (hP : P → K = ⊥) : C(Bool × OnePoint K, Bool) := by
  classical
  exact if hp : P then
    haveI : Subsingleton K := ⟨fun a b => Subtype.ext (by
      rw [(Submodule.eq_bot_iff K).1 (hP hp) a a.2, (Submodule.eq_bot_iff K).1 (hP hp) b b.2])⟩
    haveI : Finite (OnePoint K) := inferInstanceAs (Finite (Option K))
    ⟨fun z => z.2.elim false fun _ => z.1, continuous_of_discreteTopology⟩
  else ContinuousMap.const _ false

/-- Where `P` holds, `diagMap` sends `(x, a)`, `a ≠ ∞`, to `x`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_pos {K : Submodule ℝ U} {P : Prop} (hP : P → K = ⊥) (hp : P) (x : Bool)
    (a : K) : diagMap K P hP (x, .some a) = x := by
  simp only [diagMap, dif_pos hp]
  rfl

/-- Where `P` fails, `diagMap` is constant at `false`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_neg {K : Submodule ℝ U} {P : Prop} (hP : P → K = ⊥) (hp : ¬ P)
    (z : Bool × OnePoint K) : diagMap K P hP z = false := by
  simp only [diagMap, dif_neg hp]
  rfl

/-- `diagMap` sends `(x, ∞)` to `false`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_infty {K : Submodule ℝ U} {P : Prop} (hP : P → K = ⊥) (x : Bool) :
    diagMap K P hP (x, ∞) = false := by
  by_cases hp : P
  · simp only [diagMap, dif_pos hp]
    rfl
  · exact diagMap_neg hP hp _

/-- `diagMap` sends `(false, a)` to `false`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_false {K : Submodule ℝ U} {P : Prop} (hP : P → K = ⊥) (a : OnePoint K) :
    diagMap K P hP (false, a) = false := by
  by_cases hp : P
  · induction a using OnePoint.rec with
    | infty => exact diagMap_infty hP false
    | coe a => exact diagMap_pos hP hp false a
  · exact diagMap_neg hP hp _

/-- `diagMap` at a finite point depends on `P` alone: for `P ↔ Q`, `(x, a)` and `(x, b)` have the
same image.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_congr {K K' : Submodule ℝ U} {P Q : Prop} (hP : P → K = ⊥) (hQ : Q → K' = ⊥)
    (hPQ : P ↔ Q) (x : Bool) (a : K) (b : K') :
    diagMap K P hP (x, .some a) = diagMap K' Q hQ (x, .some b) := by
  by_cases hp : P
  · rw [diagMap_pos hP hp, diagMap_pos hQ (hPQ.1 hp)]
  · rw [diagMap_neg hP hp, diagMap_neg hQ (mt hPQ.2 hp)]

/-- Two `diagMap`s composed, at finite points, are the `diagMap` of `R` for `R ↔ P ∧ Q`: the
shape of the transitivity law, of the laws of a map along an isometry and of the cocycle law.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem diagMap_comp {K₁ K₂ K₃ : Submodule ℝ U} {P Q R : Prop} (hP : P → K₁ = ⊥)
    (hQ : Q → K₂ = ⊥) (hR : R → K₃ = ⊥) (hPQR : R ↔ P ∧ Q) (x : Bool) (a : K₁) (b : K₂)
    (c : K₃) :
    diagMap K₂ Q hQ (diagMap K₁ P hP (x, .some a), .some b) = diagMap K₃ R hR (x, .some c) := by
  by_cases hp : P
  · rw [diagMap_pos hP hp]
    exact diagMap_congr hQ hR ⟨fun hq => hPQR.2 ⟨hp, hq⟩, fun hr => (hPQR.1 hr).2⟩ x b c
  · rw [diagMap_neg hP hp, diagMap_false, diagMap_neg hR fun hr => hp (hPQR.1 hr).1]

/-- For `S = T`, the complement `T - S = T ⊓ Sᗮ` is `0`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem compl_eq_bot_of_eq (S T : Submodule ℝ U) (h : S = T) : T ⊓ Sᗮ = ⊥ := by
  rw [h]; exact Submodule.inf_orthogonal_eq_bot T

/-- The prespectrum `S⁰` on the diagonal: `E_V = S⁰` (`Bool`, discrete, base point `false`) for
every `V ∈ A`, `i_{V,V}` the identification `S⁰ ∧ S⁰ ≅ S⁰` and `i_{V,W}` constant at the base
point for `V ≠ W`. Its levels are finite discrete spaces. It is not a spectrum as soon as `A` has
two members `V ⊊ W` (`not_isSpectrum`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
abbrev S0Prespectrum (A : IndexingSet U) : Prespectrum.{u, 0} A where
  space _ := Bool
  base _ := false
  structureMap V W _ := diagMap (W.1 ⊓ V.1ᗮ) (V.1 = W.1) (compl_eq_bot_of_eq V.1 W.1)
  structureMap_base _ _ _ a := diagMap_false _ a
  structureMap_infty _ _ _ x := diagMap_infty _ x
  structureMap_self _ x := diagMap_pos _ rfl x 0
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    diagMap_comp _ _ _ ⟨fun (e : V₁.1 = V₃.1) =>
      have e₁₂ : V₁.1 = V₂.1 := le_antisymm h₁₂ (h₂₃.trans e.ge)
      ⟨e₁₂, e₁₂.symm.trans e⟩, fun e => e.1.trans e.2⟩ x a b _

/-- `S0Prespectrum A` is not a spectrum when `A` has members `V ⊊ W`: the adjoint
`î_{V,W} : S⁰ → Ω^{W-V} S⁰` sends both points of `S⁰` to the constant loop, so it is not
injective, hence not a homeomorphism.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem S0Prespectrum.not_isSpectrum {A : IndexingSet U} (V W : A) (hVW : V.1 < W.1) :
    ¬ Prespectrum.IsSpectrum (S0Prespectrum A) := by
  intro hs
  have hne : V.1 ≠ W.1 := hVW.ne
  have e : (S0Prespectrum A).adjointStructureMap V W hVW.le true =
      (S0Prespectrum A).adjointStructureMap V W hVW.le false :=
    Subtype.ext (ContinuousMap.ext fun a => (diagMap_neg _ hne (true, a)).trans
      (diagMap_neg _ hne (false, a)).symm)
  have := (hs V W hVW.le).injective e
  cases this

end Levels

section Action

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- `g V` for `g ∈ G` acting on the universe.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
abbrev gMap (𝒰 : GUniverse G U) (g : G) (V : Submodule ℝ U) : Submodule ℝ U :=
  V.map (𝒰.act g).toLinearIsometry.toLinearMap

/-- `V ↦ g V` is injective.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem gMap_injective (𝒰 : GUniverse G U) (g : G) : Function.Injective (gMap 𝒰 g) :=
  Submodule.map_injective_of_injective (𝒰.act g).toLinearIsometry.injective

/-- `1 V = V`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem gMap_one (𝒰 : GUniverse G U) (V : Submodule ℝ U) : gMap 𝒰 1 V = V := by
  rw [gMap, show (𝒰.act 1).toLinearIsometry.toLinearMap = LinearMap.id from
    LinearMap.ext fun u => by simp, Submodule.map_id]

/-- `(g k) V = g (k V)`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem gMap_mul (𝒰 : GUniverse G U) (g k : G) (V : Submodule ℝ U) :
    gMap 𝒰 (g * k) V = gMap 𝒰 g (gMap 𝒰 k V) := by
  rw [gMap, gMap, gMap, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun u => by simp [map_mul]

/-- `ζ_g : g_*E → E` on `E = S0Prespectrum A`, along `g : U → U`: `ζ_g(x, a) = x` for `W = gV`,
`a ≠ ∞`, the base point otherwise.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
abbrev S0Prespectrum.zeta (𝒰 : GUniverse G U) (A : IndexingSet U) (g : G) :
    IsometryHom (𝒰.act g).toLinearIsometry (S0Prespectrum A) (S0Prespectrum A) where
  map V W _ := diagMap (W.1 ⊓ (gMap 𝒰 g V.1)ᗮ) (gMap 𝒰 g V.1 = W.1)
    (compl_eq_bot_of_eq _ W.1)
  map_base _ _ _ a := diagMap_false _ a
  map_infty _ _ _ x := diagMap_infty _ x
  map_right V W W' h hW x a b c _ :=
    diagMap_comp (compl_eq_bot_of_eq _ W.1) (compl_eq_bot_of_eq W.1 W'.1)
      (compl_eq_bot_of_eq _ W'.1) ⟨fun (e : gMap 𝒰 g V.1 = W'.1) =>
      have e₁ : gMap 𝒰 g V.1 = W.1 := le_antisymm h (hW.trans e.ge)
      ⟨e₁, e₁.symm.trans e⟩, fun e => e.1.trans e.2⟩ x a b c
  map_left V V' W hV h' x c a b _ :=
    diagMap_comp (compl_eq_bot_of_eq V.1 V'.1) (compl_eq_bot_of_eq _ W.1)
      (compl_eq_bot_of_eq _ W.1) ⟨fun (e : gMap 𝒰 g V.1 = W.1) =>
      have e₂ : gMap 𝒰 g V'.1 = W.1 :=
        le_antisymm h' (e.ge.trans (Submodule.map_mono hV))
      ⟨gMap_injective 𝒰 g (e.trans e₂.symm), e₂⟩,
      fun e => (congrArg (gMap 𝒰 g) e.1).trans e.2⟩ x c a b

/-- The action of a finite `G` on `S0Prespectrum A`, for every `G`-universe `𝒰` and every
indexing set `A`: `ζ_e = 1` and `ζ_g ∘ g_*ζ_k = ζ_{gk}`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def S0Prespectrum.action [Finite G] (𝒰 : GUniverse G U) (A : IndexingSet U) :
    FiniteGroupAction 𝒰 (S0Prespectrum A) where
  zeta := S0Prespectrum.zeta 𝒰 A
  zeta_one V W _ _ x a b _ :=
    diagMap_congr (compl_eq_bot_of_eq _ W.1) (compl_eq_bot_of_eq V.1 W.1)
      (Iff.of_eq (congrArg (fun S => S = W.1) (gMap_one 𝒰 V.1))) x a b
  zeta_mul g k V W W' h h' _ x a b c _ :=
    diagMap_comp (compl_eq_bot_of_eq _ W.1) (compl_eq_bot_of_eq _ W'.1)
      (compl_eq_bot_of_eq _ W'.1) ⟨fun (e : gMap 𝒰 (g * k) V.1 = W'.1) =>
      have e₂ : gMap 𝒰 g W.1 = W'.1 :=
        le_antisymm h' (e.ge.trans ((gMap_mul 𝒰 g k V.1).le.trans (Submodule.map_mono h)))
      ⟨gMap_injective 𝒰 g ((gMap_mul 𝒰 g k V.1).symm.trans (e.trans e₂.symm)), e₂⟩,
      fun e => (gMap_mul 𝒰 g k V.1).trans ((congrArg (gMap 𝒰 g) e.1).trans e.2)⟩ x a b c

end Action

section Instance

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors `eₙ` of `ℓ²(ℕ)` are orthonormal.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one, RCLike.ofReal_real_eq_id,
      id_eq, one_pow, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply, conj_trivial,
      mul_one, ↓reduceIte]

/-- `ℝ^∞` has countably infinite dimension.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem exists_isometry_orthogonal {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `G`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def trivialUniverse (G : Type w) [Group G] [TopologicalSpace G] : GUniverse G realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- The basis vector `e₀` of `ℝ^∞`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def basisZero : realInfty := ⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩

/-- `e₀ ≠ 0`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem basisZero_ne_zero : basisZero ≠ 0 := fun h =>
  orthonormal_single.ne_zero 0 (congrArg Subtype.val h)

/-- The indexing space `0` of the trivial `ℤˣ`-universe `ℝ^∞`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def zeroLevel : (trivialUniverse ℤˣ).indexingSet :=
  ⟨⊥, inferInstance, fun _ _ hv => hv⟩

/-- The indexing space `ℝe₀` of the trivial `ℤˣ`-universe `ℝ^∞`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def lineLevel : (trivialUniverse ℤˣ).indexingSet :=
  ⟨ℝ ∙ basisZero, inferInstance, fun _ _ hv => hv⟩

/-- `0 ⊊ ℝe₀`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem zeroLevel_lt_lineLevel : zeroLevel.1 < lineLevel.1 :=
  bot_lt_iff_ne_bot.2 fun h => basisZero_ne_zero ((Submodule.span_singleton_eq_bot).1 h)

/-- The named instance: the action of `ℤˣ` (finite) on `S0Prespectrum` over the indexing spaces of
the trivial `ℤˣ`-universe `ℝ^∞`. Degenerate in its universe, which is trivial (see the module
docstring); the prespectrum is not a spectrum (`not_isSpectrum_s0`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def s0Action : FiniteGroupAction (trivialUniverse ℤˣ)
    (S0Prespectrum (trivialUniverse ℤˣ).indexingSet) :=
  S0Prespectrum.action _ _

/-- The two facts of the widening at the named instance: (1) the action `s0Action` is evaluated:
`ζ_{-1}(1, 0) = 1` at the level `ℝe₀` (`1 = true`, the non-base point of `S⁰`), and `ζ_{-1}(1, 0)`
at `0 ⊂ ℝe₀` is the base point; (2) the source's standing assumption fails of `E`: `E` is not a
spectrum (the adjoint `î_{0,ℝe₀}` is not injective).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem not_isSpectrum_s0 (h : gMap (trivialUniverse ℤˣ) (-1) lineLevel.1 ≤ lineLevel.1)
    (h' : gMap (trivialUniverse ℤˣ) (-1) zeroLevel.1 ≤ lineLevel.1) :
    (s0Action.zeta (-1)).map lineLevel lineLevel h (true, .some 0) = true ∧
      (s0Action.zeta (-1)).map zeroLevel lineLevel h' (true, .some 0) = false ∧
      ¬ Prespectrum.IsSpectrum (S0Prespectrum (trivialUniverse ℤˣ).indexingSet) := by
  have hl : gMap (trivialUniverse ℤˣ) (-1) lineLevel.1 = lineLevel.1 := by
    rw [gMap, show ((trivialUniverse ℤˣ).act (-1)).toLinearIsometry.toLinearMap = LinearMap.id
      from LinearMap.ext fun _ => rfl, Submodule.map_id]
  have hz : gMap (trivialUniverse ℤˣ) (-1) zeroLevel.1 ≠ lineLevel.1 := by
    change Submodule.map _ (⊥ : Submodule ℝ realInfty) ≠ lineLevel.1
    rw [Submodule.map_bot]
    exact zeroLevel_lt_lineLevel.ne
  exact ⟨diagMap_pos (compl_eq_bot_of_eq _ lineLevel.1) hl true 0,
    diagMap_neg (compl_eq_bot_of_eq _ lineLevel.1) hz _,
    S0Prespectrum.not_isSpectrum zeroLevel lineLevel zeroLevel_lt_lineLevel⟩

/-- The indexing set of the finite-dimensional subspaces of `ℝ^∞` that contain `e₀`: every
finite-dimensional `W` lies in `W + ℝe₀`. It leaves out `0`, an indexing space of every universe
on `ℝ^∞`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def lineIndexing : IndexingSet realInfty where
  carrier := {V | FiniteDimensional ℝ V ∧ basisZero ∈ V}
  finiteDimensional_of_mem _ h := h.1
  exists_le W hW := by
    have := hW
    exact ⟨W ⊔ ℝ ∙ basisZero, ⟨inferInstance,
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩, le_sup_left⟩

/-- The line `ℝe₀` as a member of `lineIndexing`.

Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def lineMember : lineIndexing := ⟨ℝ ∙ basisZero, inferInstance, Submodule.mem_span_singleton_self _⟩

/-- The named instance on another indexing set: the action of `ℤˣ` on `S0Prespectrum` over
`lineIndexing`, for the trivial `ℤˣ`-universe `ℝ^∞` (degenerate in its universe, as above).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
def s0ActionLine : FiniteGroupAction (trivialUniverse ℤˣ) (S0Prespectrum lineIndexing) :=
  S0Prespectrum.action _ _

/-- A second instance, at `s0ActionLine`: (1) the action is evaluated, `ζ_{-1}(1, 0) = 1` at
the level `ℝe₀`; (2) its indexing set `lineIndexing` is
neither the indexing spaces of the universe nor the set of all finite-dimensional subspaces
(it leaves out `0`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii)
(pdf p. 47).
Catalogue: ht-con-explicit-description-of-g-actions-on-spectra-for-g-finite. -/
theorem lineIndexing_ne (h : gMap (trivialUniverse ℤˣ) (-1) lineMember.1 ≤ lineMember.1) :
    (s0ActionLine.zeta (-1)).map lineMember lineMember h (true, .some 0) = true ∧
      lineIndexing ≠ (trivialUniverse ℤˣ).indexingSet ∧ lineIndexing ≠ IndexingSet.univ := by
  have hl : gMap (trivialUniverse ℤˣ) (-1) lineMember.1 = lineMember.1 := by
    rw [gMap, show ((trivialUniverse ℤˣ).act (-1)).toLinearIsometry.toLinearMap = LinearMap.id
      from LinearMap.ext fun _ => rfl, Submodule.map_id]
  have hbot : (⊥ : Submodule ℝ realInfty) ∉ lineIndexing.carrier := fun h =>
    basisZero_ne_zero ((Submodule.mem_bot ℝ).1 h.2)
  refine ⟨diagMap_pos (compl_eq_bot_of_eq _ lineMember.1) hl true 0, fun e => hbot ?_,
    fun e => hbot ?_⟩
  · rw [e]
    exact ⟨inferInstance, fun _ _ hv => hv⟩
  · rw [e]
    exact (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ realInfty))

end Instance

end CoordinateFree.FiniteGroupAction.WideningExample
