import Canon.AlgebraicGeometry.Shimura.CanonicalModel
import Canon.AlgebraicGeometry.Shimura.Variety.Sanity
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct LinearMap.GeneralLinearGroup NumberField
open LinearMap (GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "conjℚ" => (Complex.conjAe.toAlgHom.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ)

namespace ShimuraDatum.Sanity

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V} {E : Subfield ℂ}

/-- The point `([h, 1]_K)_K` of `M(G,h)(ℂ)`. -/
def basePoint : InfiniteLevel G h :=
  ⟨fun _ => ShimuraPoints.mkConj 1 1, fun _ _ _ => rfl⟩

/-- `Aut(ℂ/E)` acts on the left on `E`-points: `(στ)x = σ(τx)`.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem galois_mul {X : Scheme.{0}} {f : X ⟶ Spec (.of E)} (σ τ : ℂ ≃ₐ[E] ℂ)
    (x : Scheme.PointsOver E f) : x.galois (σ * τ) = (x.galois τ).galois σ := by
  apply Subtype.ext
  simp only [Scheme.PointsOver.galois, ← Category.assoc, ← Spec.map_comp]
  congr 2

/-- The identity of `Aut(ℂ/E)` fixes every `E`-point.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem galois_one {X : Scheme.{0}} {f : X ⟶ Spec (.of E)} (x : Scheme.PointsOver E f) :
    x.galois 1 = x := by
  apply Subtype.ext
  have e : CommRingCat.ofHom ((1 : ℂ ≃ₐ[E] ℂ) : ℂ →+* ℂ) = 𝟙 _ := rfl
  simp only [Scheme.PointsOver.galois, e, Spec.map_id, Category.id_comp]

variable {G' : AlgebraicSubgroup ℚ V} {hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆}

/-- `K ⊆ L` gives `π₀(K_∞)K̄ ⊆ π₀(K_∞)L̄` in `π(G)`.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem levelComponentSubgroup_mono {K L : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (hKL : K ≤ L) : levelComponentSubgroup h G' hG' K ≤ levelComponentSubgroup h G' hG' L :=
  Subgroup.map_mono fun _ hy => ⟨hy.1, hKL hy.2⟩

/-- `π₀(K_∞)` (level `K = 1`), the target's denominator of `λ_M`, lies in every `π₀(K_∞)K̄`.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem levelComponentSubgroup_bot_le (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    levelComponentSubgroup h G' hG' ⊥ ≤ levelComponentSubgroup h G' hG' K :=
  levelComponentSubgroup_mono bot_le

/-- Every point of `Sh_K(ℂ)` is some `[ghg⁻¹, a]`. -/
theorem exists_mkConj {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (y : ShimuraPoints G h K) : ∃ (g : realPoints G) (a : G.points 𝔸f),
      y = ShimuraPoints.mkConj g a := by
  induction y using Quot.ind with
  | mk p =>
    obtain ⟨⟨_, g, rfl⟩, a⟩ := p
    exact ⟨g, a, rfl⟩

/-- If `σ(μ)` is `G(ℂ)`-conjugate to `μ`, the same holds for `Ad(g) ∘ μ`, `g ∈ G(ℂ)` (`G(ℂ)` stable under `σ`).
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
theorem isReflexConjugate_conj
    (hGσ : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ G.points ℂ, glMap (σ : ℂ →ₐ[ℚ] ℂ) x ∈ G.points ℂ)
    (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) {g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)}
    (hg : g ∈ G.points ℂ) {σ : ℂ ≃ₐ[ℚ] ℂ} (hσ : IsReflexConjugate G μ σ) :
    IsReflexConjugate G ((MulAut.conj g).toMonoidHom.comp μ) σ := by
  obtain ⟨c, hc, hμ⟩ := hσ
  refine ⟨glMap (σ : ℂ →ₐ[ℚ] ℂ) g * c * g⁻¹,
    mul_mem (mul_mem (hGσ σ g hg) hc) (inv_mem hg), fun z => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    hμ z]
  group

/-- The reflex field depends only on the `G(ℂ)`-class of `μ`: `E(G, Ad(g) ∘ μ) = E(G, μ)`,
`g ∈ G(ℂ)`, when `G(ℂ)` is stable under `Aut(ℂ)`.
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
theorem reflexField_conj
    (hGσ : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ G.points ℂ, glMap (σ : ℂ →ₐ[ℚ] ℂ) x ∈ G.points ℂ)
    (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) {g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)}
    (hg : g ∈ G.points ℂ) :
    reflexField G ((MulAut.conj g).toMonoidHom.comp μ) = reflexField G μ := by
  have hset : {σ | IsReflexConjugate G ((MulAut.conj g).toMonoidHom.comp μ) σ} =
      {σ | IsReflexConjugate G μ σ} := by
    ext σ
    refine ⟨fun hσ => ?_, isReflexConjugate_conj hGσ μ hg⟩
    have hμ : (MulAut.conj g⁻¹).toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp μ) = μ := by
      ext z : 1
      simp [MulAut.conj_apply, mul_assoc]
    have := isReflexConjugate_conj hGσ _ (inv_mem hg) hσ
    rwa [hμ] at this
  simp only [reflexField, hset]

/-- A smaller group has a larger reflex field: `H(ℂ) ⊆ G(ℂ)` gives `E(G,μ) ⊆ E(H,μ)`.
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
theorem reflexField_le_of_le (H : AlgebraicSubgroup ℚ V) (hHG : H.points ℂ ≤ G.points ℂ)
    (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : reflexField G μ ≤ reflexField H μ := by
  intro x hx
  have hx' : x ∈ IntermediateField.fixedField
      (Subgroup.closure {σ | IsReflexConjugate G μ σ}) := hx
  show x ∈ IntermediateField.fixedField (Subgroup.closure {σ | IsReflexConjugate H μ σ})
  rw [IntermediateField.mem_fixedField_iff] at hx' ⊢
  intro σ hσ
  refine hx' σ (Subgroup.closure_mono ?_ hσ)
  rintro τ ⟨g, hg, hτ⟩
  exact ⟨g, hHG hg, hτ⟩

/-- The trivial cocharacter is fixed by every `σ`: `E(G, 1)` is the fixed field of all of
`Aut(ℂ)` (degenerate case).
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
theorem reflexField_one :
    reflexField G 1 = (IntermediateField.fixedField (⊤ : Subgroup (ℂ ≃ₐ[ℚ] ℂ))).toSubfield := by
  have hset : {σ | IsReflexConjugate G (1 : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) σ} =
      Set.univ :=
    Set.eq_univ_of_forall fun σ => ⟨1, one_mem _, fun z => by simp⟩
  simp only [reflexField, hset, Subgroup.closure_univ]

/-- For a commutative `G` (through which `h` factors) every point is special.
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
theorem isSpecial_of_comm
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A],
      ∀ x ∈ G.points A, ∀ y ∈ G.points A, x * y = y * x)
    (hh : ∀ z, h.hodgeActionC z ∈ G.points ℂ) {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (g : realPoints G) (a : G.points 𝔸f) :
    (ShimuraPoints.mkConj g a : ShimuraPoints G h K).IsSpecial := by
  have hg : (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) ∈ G.points ℂ := by
    have h₀ := g.2
    unfold realPoints at h₀
    exact h₀.1
  exact ⟨G, g, a, ⟨fun _ _ _ => le_rfl, hG, fun z => mul_mem (mul_mem hg (hh z)) (inv_mem hg)⟩,
    rfl⟩

/-- Special points are stable under the Hecke operators `T(γ)`.
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
theorem isSpecial_hecke {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (γ : G.points 𝔸f)
    (x : ShimuraPoints G h
      (K.map (MulAut.conj (γ : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))).toMonoidHom))
    (hx : x.IsSpecial) : ShimuraPoints.IsSpecial (ShimuraPoints.hecke γ K x) := by
  obtain ⟨H, g, a, hs, rfl⟩ := hx
  exact ⟨H, g, a * γ, hs, rfl⟩

/-- If `G(ℂ)` is trivial and `h_ℂ` is not, no point is special (`H` must lie in `G`).
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
theorem not_isSpecial_of_trivial (hG : G.points ℂ = ⊥) (z₀ : ℂˣ × ℂˣ)
    (hz : h.hodgeActionC z₀ ≠ 1) {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (x : ShimuraPoints G h K) : ¬ x.IsSpecial := by
  rintro ⟨H, g, a, ⟨hHG, -, hH⟩, -⟩
  have h₁ : conjHodge h g z₀ ∈ G.points ℂ := hHG ℂ (hH z₀)
  rw [hG, Subgroup.mem_bot] at h₁
  exact hz (conj_eq_one_iff.1 h₁)

end ShimuraDatum.Sanity

namespace ShimuraDatum.Sanity.Projective

open ComplementaryLemmas ComplementaryLemmas.ProjectiveLinear

/-- `PGL₂` has a level at which two points `[h, 1]` and `[h, a]` have different classes: its
Shimura variety is not connected there.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem exists_notMem (h : HodgeStructure ℚ (Fin 3 → ℚ)) :
    ∃ (K : levels projective) (a : projective.points 𝔸f),
      componentClass projective points_eq_commutator 1 a ∉
        levelComponentSubgroup h projective points_eq_commutator K.1 := by
  have := AdelicPoints.t2Space_generalLinearGroup (Fin 3 → ℚ) 𝔸f
  have := AdelicPoints.totallyDisconnectedSpace_generalLinearGroup (Fin 3 → ℚ) 𝔸f
  have := AdelicPoints.locallyCompactSpace_generalLinearGroup (Fin 3 → ℚ) 𝔸f
  have : LocallyCompactSpace (projective.points 𝔸f) :=
    (AdelicPoints.isClosed_points 𝔸f projective).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let i : projective.points 𝔸f →* adelicPoints projective :=
    ((MonoidHom.inr _ _).comp (projective.points 𝔸f).subtype).codRestrict _
      fun g => ⟨one_mem _, g.2⟩
  have hi : Continuous i :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
  obtain ⟨H, hH, hHU⟩ := TotallyDisconnected.exists_openSubgroup_subset
    ((isOpen_adelicSigns.preimage hi).mem_nhds
      (by simp only [Set.mem_preimage, map_one]; exact one_mem _))
  obtain ⟨x, hx⟩ := exists_notMem_signGroup
  refine ⟨⟨H.toSubgroup.map (projective.points 𝔸f).subtype, Subgroup.map_subtype_le _,
    hH.image continuous_subtype_val, ?_⟩, pointsEquiv 𝔸f x, ?_⟩
  · convert H.isOpen
    exact Set.preimage_image_eq _ Subtype.val_injective
  · rintro ⟨p, hp, h1⟩
    obtain ⟨k, hk, hk'⟩ := (Subgroup.mem_prod.1 (Subgroup.mem_subgroupOf.1 hp)).2
    have hf : finitePart p ∈ signGroup :=
      (congrArg (pointsEquiv 𝔸f).symm (Subtype.ext hk'.symm) : finitePart p = finitePart (i k)) ▸
        hHU hk
    have h3 := componentKernel_le (QuotientGroup.eq.1 h1)
    rw [adelicSigns, Subgroup.mem_comap, map_mul, map_inv] at h3
    have h4 := mul_mem hf h3
    rw [mul_inv_cancel_left, finitePart_eq _ (x := x) rfl] at h4
    exact hx h4

/-- A group with `G = G'` may have points with different classes at some level.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem exists_componentClass_notMem (h : HodgeStructure ℚ (Fin 3 → ℚ)) :
    ∃ (G : AlgebraicSubgroup ℚ (Fin 3 → ℚ)) (hG : G.points ℂ = ⁅G.points ℂ, G.points ℂ⁆)
      (K : levels G) (a : G.points 𝔸f),
        componentClass G hG 1 a ∉ levelComponentSubgroup h G hG K.1 :=
  ⟨projective, points_eq_commutator, exists_notMem h⟩

end ShimuraDatum.Sanity.Projective

namespace ShimuraDatum.Sanity.Degenerate

variable (E : Subfield ℂ)

/-- `GL(A ⊗ 0)` is trivial. -/
instance gl_subsingleton (A : Type) [CommRing A] [Algebra ℚ A] :
    Subsingleton (GeneralLinearGroup A (A ⊗[ℚ] PUnit.{1})) :=
  ⟨fun _ _ => Units.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- `GL(0)` as an algebraic subgroup of itself (no equations). -/
def glZero : AlgebraicSubgroup ℚ PUnit.{1} where
  equations := ∅
  one_mem _ _ _ f hf := absurd hf (Set.notMem_empty f)
  mul_mem _ _ _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)
  inv_mem _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)

/-- The Hodge structure of type `(0,0)` on `0`. -/
abbrev hZero : HodgeStructure ℚ PUnit.{1} := HodgeStructure.pureOfType ℚ PUnit.{1} 0

instance levels_subsingleton : Subsingleton (levels glZero) :=
  ⟨fun K L => Subtype.ext (Subgroup.ext fun x => by
    rw [Subsingleton.elim x 1]; exact ⟨fun _ => L.1.one_mem, fun _ => K.1.one_mem⟩)⟩

/-- `K = 1` is a level of `GL(0)`. -/
theorem bot_mem_levels : (⊥ : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] PUnit.{1}))) ∈
    levels glZero :=
  ⟨bot_le, by simp, isOpen_discrete _⟩

instance : Nonempty (levels glZero) := ⟨⟨⊥, bot_mem_levels⟩⟩

instance shimuraPoints_subsingleton (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] PUnit.{1}))) :
    Subsingleton (ShimuraPoints glZero hZero K) :=
  ⟨fun x y => by
    induction x using Quot.ind with | mk p =>
    induction y using Quot.ind with | mk q =>
    have e₁ : p.1 = q.1 := Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)
    have e₂ : p.2 = q.2 := Subtype.ext (Subsingleton.elim _ _)
    rw [Prod.ext e₁ e₂]⟩

instance infiniteLevel_subsingleton : Subsingleton (InfiniteLevel glZero hZero) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

instance pointsOver_subsingleton : Subsingleton (Scheme.PointsOver E (𝟙 (Spec (.of E)))) :=
  ⟨fun x y => Subtype.ext (by rw [← Category.comp_id x.1, ← Category.comp_id y.1, x.2, y.2])⟩

/-- The `ℂ`-point of `Spec E` over `E`. -/
def specPt : Scheme.PointsOver E (𝟙 (Spec (.of E))) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap E ℂ)), Category.comp_id _⟩

/-- Two points. -/
def pointEquiv {X Y : Type} [Subsingleton X] [Subsingleton Y] (x : X) (y : Y) : X ≃ Y where
  toFun _ := y
  invFun _ := x
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- `G' = G`, as `[G(ℂ), G(ℂ)] = G(ℂ)` (both trivial). -/
theorem glZero_derived : glZero.points ℂ = ⁅glZero.points ℂ, glZero.points ℂ⁆ :=
  Subgroup.ext fun x => by
    rw [Subsingleton.elim x 1]; exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩

/-- `ℚ → ⊥` is onto (`⊥ ⊆ ℂ` is the prime field). -/
theorem algebraMap_bot_surjective : Function.Surjective (algebraMap ℚ (⊥ : Subfield ℂ)) :=
  fun x => by
    obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange) x.2
    exact ⟨q, Subtype.ext (by simpa using hq)⟩

/-- `⊥ ⊆ ℂ` (that is, `ℚ`) is a number field. -/
instance numberField_bot : NumberField (⊥ : Subfield ℂ) :=
  haveI : Module.Finite ℚ (⊥ : Subfield ℂ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ (⊥ : Subfield ℂ)) algebraMap_bot_surjective
  NumberField.of_module_finite ℚ _

end ShimuraDatum.Sanity.Degenerate

namespace ShimuraDatum.Sanity.Gm

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module.Free

/-- A generator of `v ⊆ ℤ`. -/
def gen (v : HeightOneSpectrum ℤ) : ℤ := Submodule.IsPrincipal.generator v.asIdeal

theorem span_gen (v : HeightOneSpectrum ℤ) : Ideal.span {gen v} = v.asIdeal :=
  Ideal.span_singleton_generator _

theorem gen_ne_zero (v : HeightOneSpectrum ℤ) : gen v ≠ 0 := fun h =>
  v.ne_bot (by rw [← span_gen, h, Ideal.span_singleton_eq_bot])

open scoped Classical in
theorem val_gen (v w : HeightOneSpectrum ℤ) :
    v.valuation ℚ (gen w : ℚ) = if w = v then WithZero.exp (-1 : ℤ) else 1 := by
  rw [show (gen w : ℚ) = algebraMap ℤ ℚ (gen w) by simp, valuation_of_algebraMap]
  split_ifs with h
  · subst h; exact intValuation_singleton _ (gen_ne_zero w) (span_gen w).symm
  · rw [intValuation_eq_one_iff]
    intro hm
    apply h
    have hle : w.asIdeal ≤ v.asIdeal := by
      rw [← span_gen w, Ideal.span_le, Set.singleton_subset_iff]; exact hm
    exact HeightOneSpectrum.ext ((w.isPrime.isMaximal w.ne_bot).eq_of_le v.isPrime.ne_top hle)

/-- `𝔸_f^× = ℚ^× Ẑ^×` (class number one): some `q ∈ ℚ^×` makes every `|q a|_v = 1`. -/
theorem exists_rat_mul (a : 𝔸fˣ) :
    ∃ q : ℚˣ, ∀ v, Valued.v (((algebraMap ℚ 𝔸f q) * a : 𝔸f) v) = 1 := by
  classical
  obtain ⟨h0, hfin⟩ := FiniteAdeleRing.isUnit_iff.1 a.isUnit
  set S := (Filter.eventually_cofinite.1 hfin).toFinset
  set n : HeightOneSpectrum ℤ → ℤ := fun w => WithZero.log (Valued.v ((a : 𝔸f) w))
  let q : ℚ := ∏ w ∈ S, (gen w : ℚ) ^ n w
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ =>
    zpow_ne_zero _ (Int.cast_ne_zero.2 (gen_ne_zero w))
  refine ⟨Units.mk0 q hq0, fun v => ?_⟩
  have e : ((algebraMap ℚ 𝔸f (Units.mk0 q hq0 : ℚ) * a : 𝔸f) v) =
      algebraMap ℚ 𝔸f q v * (a : 𝔸f) v := rfl
  rw [e, FiniteAdeleRing.algebraMap_apply, map_mul, valuedAdicCompletion_eq_valuation', map_prod]
  simp only [map_zpow₀, val_gen, S]
  have hp : ∀ x, (if x = v then WithZero.exp (-1 : ℤ) else 1) ^ n x =
      if x = v then WithZero.exp (-1 : ℤ) ^ n x else 1 := fun x => by split_ifs <;> simp
  simp only [hp]
  rw [Finset.prod_ite_eq']
  split_ifs with hv
  · have hv' : Valued.v ((a : 𝔸f) v) ≠ 0 := by simpa using h0 v
    rw [← WithZero.exp_log hv', ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp [n]
  · simpa using hv

open ShimuraDatum RestrictedProduct

/-- `GL(A ⊗ ℚ)` is commutative (`1 × 1` matrices). -/
theorem gl_comm (A : Type) [CommRing A] [Algebra ℚ A] (a b : GeneralLinearGroup A (A ⊗[ℚ] ℚ)) :
    a * b = b * a := by
  apply (toMatrixGL A).injective
  rw [map_mul, map_mul]
  have hc : Fintype.card (ChooseBasisIndex ℚ ℚ) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self]
  have : Subsingleton (ChooseBasisIndex ℚ ℚ) :=
    Fintype.card_le_one_iff_subsingleton.1 hc.le
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Subsingleton.elim i k, Subsingleton.elim j k, mul_comm]

instance (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set p := Rat.HeightOneSpectrum.primesEquiv v
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (R := ℤ) v
  generalize Rat.HeightOneSpectrum.adicCompletion.padicEquiv (R := ℤ) v = e at hb
  have hs : (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 1 := by
    ext x
    simp
  have hc : IsCompact (e.toHomeomorph ⁻¹' (PadicInt.subring p : Set ℚ_[p])) :=
    e.toHomeomorph.isCompact_preimage.2 (hs ▸ isCompact_closedBall 0 1)
  refine isCompact_iff_compactSpace.1 ?_
  convert hc using 1
  ext x
  refine ⟨fun hx => hb.mapsTo hx, fun hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hb.surjOn hx
  exact (e.injective hyx) ▸ hy

/-- The structure map `∏_v O_v → 𝔸_f`. -/
abbrev sMap : (Π v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ) → 𝔸f :=
  structureMap (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) Filter.cofinite

theorem sMap_apply (y : Π v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ) (v) :
    sMap y v = y v := rfl

/-- `Ẑ = ∏_v O_v ⊆ 𝔸_f`. -/
def zhat : Set 𝔸f := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}

theorem isOpen_zhat : IsOpen zhat :=
  RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)

theorem isCompact_zhat : IsCompact zhat := by
  have e : zhat = Set.range sMap := by
    ext x
    refine ⟨fun hx => ⟨fun v => ⟨x v, hx v⟩, FiniteAdeleRing.ext ℚ fun v => rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩ v
    exact (y v).2
  rw [e]
  exact isCompact_range (isEmbedding_structureMap).continuous

/-- `Ẑ^× ⊆ 𝔸_f^×`. -/
def zhatUnits : Subgroup 𝔸fˣ where
  carrier := {u | (u : 𝔸f) ∈ zhat ∧ ((u⁻¹ : 𝔸fˣ) : 𝔸f) ∈ zhat}
  mul_mem' {u w} hu hw := ⟨fun v => mul_mem (hu.1 v) (hw.1 v), by
    rw [mul_inv_rev]; exact fun v => mul_mem (hw.2 v) (hu.2 v)⟩
  one_mem' := ⟨fun v => one_mem _, by rw [inv_one]; exact fun v => one_mem _⟩
  inv_mem' {u} hu := ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem zhatUnits_eq : (zhatUnits : Set 𝔸fˣ) =
    Units.embedProduct 𝔸f ⁻¹' (zhat ×ˢ (MulOpposite.unop ⁻¹' zhat)) := rfl

theorem isOpen_zhatUnits : IsOpen (zhatUnits : Set 𝔸fˣ) := by
  rw [zhatUnits_eq]
  exact (isOpen_zhat.prod (isOpen_zhat.preimage MulOpposite.continuous_unop)).preimage
    Units.continuous_embedProduct

/-- The pairs `(y, y⁻¹)` in `∏_v O_v`. -/
def zhatPairs : Set ((Π v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ) ×
    (Π v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)) :=
  {p | p.1 * p.2 = 1}

theorem sMap_mul_eq_one (p : zhatPairs) : sMap p.1.1 * sMap p.1.2 = 1 :=
  FiniteAdeleRing.ext ℚ fun v => congrArg (fun z => (z v : v.adicCompletion ℚ)) p.2

/-- `(y, y⁻¹) ↦ y ∈ 𝔸_f^×`. -/
def pairUnit (p : zhatPairs) : 𝔸fˣ :=
  ⟨sMap p.1.1, sMap p.1.2, sMap_mul_eq_one p, (mul_comm _ _).trans (sMap_mul_eq_one p)⟩

theorem isCompact_zhatUnits : IsCompact (zhatUnits : Set 𝔸fˣ) := by
  have hC : IsCompact zhatPairs :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).isCompact
  have : CompactSpace zhatPairs := isCompact_iff_compactSpace.1 hC
  have hφ : Continuous pairUnit := Units.continuous_iff.2
    ⟨(isEmbedding_structureMap).continuous.comp (continuous_fst.comp continuous_subtype_val),
      (isEmbedding_structureMap).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  have e : Set.range pairUnit = zhatUnits := by
    ext u
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨fun v => (p.1.1 v).2, fun v => (p.1.2 v).2⟩
    · intro hu
      refine ⟨⟨((fun v => ⟨(u : 𝔸f) v, hu.1 v⟩), (fun v => ⟨((u⁻¹ : 𝔸fˣ) : 𝔸f) v, hu.2 v⟩)),
        funext fun v => Subtype.ext (congrArg (fun z : 𝔸f => z v) u.mul_inv)⟩, ?_⟩
      exact Units.ext (FiniteAdeleRing.ext ℚ fun v => rfl)
  rw [← e]
  exact isCompact_range hφ

/-- The scalar of `g ∈ GL(𝔸_f ⊗ ℚ)` (its determinant). -/
def scalOf : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ) →* 𝔸fˣ :=
  (Units.map (Matrix.detMonoidHom : Matrix _ _ 𝔸f →* 𝔸f)).comp (toMatrixGL 𝔸f).toMonoidHom

theorem index_subsingleton : Subsingleton (ChooseBasisIndex ℚ ℚ) := by
  have hc : Fintype.card (ChooseBasisIndex ℚ ℚ) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self]
  exact Fintype.card_le_one_iff_subsingleton.1 hc.le

theorem index_nonempty : Nonempty (ChooseBasisIndex ℚ ℚ) := by
  have hc : Fintype.card (ChooseBasisIndex ℚ ℚ) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self]
  exact Fintype.card_pos_iff.1 (by omega)

open scoped Classical in
theorem scalOf_scal (c : 𝔸fˣ) : scalOf (scal 𝔸f c) = c := by
  have hc : Fintype.card (ChooseBasisIndex ℚ ℚ) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self]
  refine Units.ext ?_
  simp only [scalOf, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.coe_map,
    Matrix.coe_detMonoidHom, toMatrixGL_scal, Matrix.scalar_apply, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, hc, pow_one]

open scoped Classical in
theorem scal_scalOf (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)) : scal 𝔸f (scalOf g) = g := by
  have := index_subsingleton
  obtain ⟨i₀⟩ := index_nonempty
  have : Unique (ChooseBasisIndex ℚ ℚ) := uniqueOfSubsingleton i₀
  apply (toMatrixGL 𝔸f).injective
  refine Units.ext ?_
  rw [toMatrixGL_scal]
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp [scalOf, Matrix.det_unique]

theorem isInducing_toMatrixGL : Topology.IsInducing (toMatrixGL (V := ℚ) 𝔸f) := ⟨rfl⟩

theorem continuous_scalOf : Continuous scalOf := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val.comp isInducing_toMatrixGL.continuous).matrix_det
  · have e : (fun g => ((scalOf g)⁻¹ : 𝔸fˣ).1) =
        fun g => (((toMatrixGL 𝔸f g)⁻¹ : GL (ChooseBasisIndex ℚ ℚ) 𝔸f).val).det := by
      funext g
      simp [scalOf]
    rw [e]
    exact (Units.continuous_coe_inv.comp isInducing_toMatrixGL.continuous).matrix_det

open scoped Classical in
theorem continuous_scal : Continuous (scal 𝔸f) := by
  refine isInducing_toMatrixGL.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · convert (continuous_pi fun _ => Units.continuous_val (M := 𝔸f)).matrix_diagonal using 1
    funext c
    simp [toMatrixGL_scal, Matrix.scalar_apply]
    exact Classical.decEq _
  · convert (continuous_pi fun _ => Units.continuous_coe_inv (M := 𝔸f)).matrix_diagonal using 1
    funext c
    simp [← map_inv, toMatrixGL_scal, Matrix.scalar_apply]
    exact Classical.decEq _

/-- The level `K₀ = Ẑ^×` of `GL₁`. -/
def zhatGL : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)) := zhatUnits.map (scal 𝔸f)

theorem mem_zhatGL (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)) : g ∈ zhatGL ↔ scalOf g ∈ zhatUnits :=
  ⟨fun ⟨u, hu, e⟩ => by rw [← e, scalOf_scal]; exact hu, fun h => ⟨_, h, scal_scalOf g⟩⟩

theorem isCompact_zhatGL : IsCompact (zhatGL : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ))) := by
  rw [zhatGL, Subgroup.coe_map]
  exact isCompact_zhatUnits.image continuous_scal

theorem zhatGL_mem_levels : zhatGL ∈ levels (glGroup ℚ) := by
  refine ⟨fun g _ => mem_glGroup 𝔸f g, isCompact_zhatGL, ?_⟩
  have e : ((↑) ⁻¹' (zhatGL : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ))) :
      Set ((glGroup ℚ).points 𝔸f)) = (fun g => scalOf g.1) ⁻¹' zhatUnits := by
    ext g
    exact mem_zhatGL g.1
  rw [e]
  exact isOpen_zhatUnits.preimage (continuous_scalOf.comp continuous_subtype_val)

/-- Class number one in `GL₁`: `g = q k`, `q ∈ GL₁(ℚ)`, `k ∈ Ẑ^×`. -/
theorem exists_rat_mul_zhatGL (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)) :
    ∃ q ∈ (glGroup ℚ).points ℚ, ∃ k ∈ zhatGL, g = glMap (Algebra.ofId ℚ 𝔸f) q * k := by
  obtain ⟨q, hq⟩ := exists_rat_mul (scalOf g)
  set q' : 𝔸fˣ := Units.map (algebraMap ℚ 𝔸f).toMonoidHom q
  have hu : q' * scalOf g ∈ zhatUnits := by
    have h1 : ∀ v, Valued.v (((q' * scalOf g : 𝔸fˣ) : 𝔸f) v) = 1 := hq
    have h2 : ∀ v, Valued.v ((((q' * scalOf g)⁻¹ : 𝔸fˣ) : 𝔸f) v) = 1 := fun v => by
      have e := congrArg (fun z : 𝔸f => Valued.v (z v)) (q' * scalOf g).mul_inv
      have e' : Valued.v (((q' * scalOf g : 𝔸fˣ) : 𝔸f) v) *
          Valued.v ((((q' * scalOf g)⁻¹ : 𝔸fˣ) : 𝔸f) v) = 1 := by
        rw [← map_mul]
        exact e.trans (map_one _)
      rwa [h1, one_mul] at e'
    exact ⟨fun v => (mem_adicCompletionIntegers ℤ ℚ v).2 (h1 v).le,
      fun v => (mem_adicCompletionIntegers ℤ ℚ v).2 (h2 v).le⟩
  refine ⟨scal ℚ q⁻¹, mem_glGroup ℚ _, scal 𝔸f (q' * scalOf g), ⟨_, hu, rfl⟩, ?_⟩
  rw [glMap_scal, ← map_mul]
  conv_lhs => rw [← scal_scalOf g]
  congr 1
  ext
  simp [q']

/-- The base point of the one-point `X` (`G(ℂ)` is commutative). -/
def xZero (h : HodgeStructure ℚ ℚ) : shimuraDomain (glGroup ℚ) h := ⟨conjHodge h 1, 1, rfl⟩

theorem eq_xZero (h : HodgeStructure ℚ ℚ) (x : shimuraDomain (glGroup ℚ) h) : x = xZero h := by
  obtain ⟨_, g, rfl⟩ := x
  refine Subtype.ext (MonoidHom.ext fun z => ?_)
  simp [xZero, conjHodge, MulAut.conj_apply, gl_comm ℂ (g : GeneralLinearGroup ℂ _)]

/-- `Sh_K(ℂ) = ℚ^×\𝔸_f^×/K` is finite: `𝔸_f^× = ℚ^× Ẑ^×` and `Ẑ^×/(Ẑ^× ∩ K)` is finite. -/
theorem finite_sh (h : HodgeStructure ℚ ℚ) (K : levels (glGroup ℚ)) :
    Finite (ShimuraPoints (glGroup ℚ) h K.1) := by
  set T := (glGroup ℚ).points 𝔸f
  set Kt : Subgroup T := zhatGL.subgroupOf T
  have hKt : IsCompact (Kt : Set T) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_zhatGL
      fun x _ => ⟨⟨x, mem_glGroup 𝔸f x⟩, rfl⟩
  have : CompactSpace Kt := isCompact_iff_compactSpace.1 hKt
  set U : Subgroup Kt := (K.1.subgroupOf T).subgroupOf Kt
  have hU : IsOpen (U : Set Kt) := K.2.2.2.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen U hU
  let F : Kt ⧸ U → ShimuraPoints (glGroup ℚ) h K.1 :=
    Quotient.lift (s := QuotientGroup.leftRel U) (fun a => Quot.mk _ (xZero h, (a : T)))
      fun a b hab => by
        have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 hab
        refine Quot.sound ⟨1, one_mem _, (((a⁻¹ * b : Kt) : T) : GeneralLinearGroup 𝔸f _), hab',
          ?_, ?_⟩
        · ext z : 1
          simp
        · simp
  refine Finite.of_surjective F fun z => ?_
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨x, a⟩ := p
    obtain ⟨q, hq, k, hk, hak⟩ := exists_rat_mul_zhatGL (a : GeneralLinearGroup 𝔸f _)
    refine ⟨QuotientGroup.mk ⟨⟨k, mem_glGroup 𝔸f k⟩, hk⟩, ?_⟩
    change Quot.mk _ (xZero h, _) = _
    rw [eq_xZero h x]
    refine Quot.sound ⟨q, hq, 1, one_mem _, ?_, ?_⟩
    · ext z : 1
      simp [MulAut.conj_apply, gl_comm ℂ (glMap (Algebra.ofId ℚ ℂ) q)]
    · simp [hak]

instance : Nonempty (levels (glGroup ℚ)) := ⟨⟨_, zhatGL_mem_levels⟩⟩

section Torus

open ShimuraDatum

/-- The Hodge structure `h` on `ℚ` pure of type `(-1,-1)` (the norm datum of `GL₁`). -/
abbrev hGm : HodgeStructure ℚ ℚ := HodgeStructure.pureOfType ℚ ℚ (-1)

/-- `GL(𝔸_f ⊗ ℚ)`. -/
abbrev GA : Type := GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)

/-- `M(GL₁, h)(ℂ)`. -/
abbrev S₀ : Type := InfiniteLevel (glGroup ℚ) hGm

theorem map_conj (g : GA) (K : Subgroup GA) : K.map (MulAut.conj g).toMonoidHom = K := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [gl_comm 𝔸f g y, mul_assoc, mul_inv_cancel, mul_one]
  · intro hx
    exact ⟨x, hx, by rw [gl_comm 𝔸f g x, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Right translation `[x, a] ↦ [x, am]` on `Sh_L(ℂ)` (well defined, `G` commutative). -/
def rt (L : Subgroup GA) (m : (glGroup ℚ).points 𝔸f) :
    ShimuraPoints (glGroup ℚ) hGm L → ShimuraPoints (glGroup ℚ) hGm L :=
  Quot.lift (fun p => Quot.mk _ (p.1, p.2 * m)) fun _ _ ⟨q, hq, l, hl, h₁, h₂⟩ =>
    Quot.sound ⟨q, hq, l, hl, h₁, by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, h₂]
      simp only [mul_assoc]
      rw [gl_comm 𝔸f l]⟩

theorem rt_mk (L : Subgroup GA) (m : (glGroup ℚ).points 𝔸f) (p) :
    rt L m (Quot.mk _ p) = Quot.mk _ (p.1, p.2 * m) := rfl

theorem rt_one (L : Subgroup GA) (z : ShimuraPoints (glGroup ℚ) hGm L) : rt L 1 z = z := by
  induction z using Quot.ind
  rw [rt_mk, mul_one]

theorem rt_mul (L : Subgroup GA) (m m' : (glGroup ℚ).points 𝔸f)
    (z : ShimuraPoints (glGroup ℚ) hGm L) :
    rt L (m * m') z = rt L m' (rt L m z) := by
  induction z using Quot.ind
  rw [rt_mk, rt_mk, rt_mk, mul_assoc]

theorem rt_of_mem (L : Subgroup GA) (m : (glGroup ℚ).points 𝔸f) (hm : (m : GA) ∈ L)
    (z : ShimuraPoints (glGroup ℚ) hGm L) : rt L m z = z := by
  induction z using Quot.ind with
  | mk p =>
    refine Quot.sound ⟨1, one_mem _, (m : GA)⁻¹, inv_mem hm, ?_, ?_⟩
    · ext z : 1
      simp
    · simp

theorem rt_map {L L' : Subgroup GA} (hL : L' ≤ L) (m : (glGroup ℚ).points 𝔸f)
    (z : ShimuraPoints (glGroup ℚ) hGm L') :
    ShimuraPoints.map hL (rt L' m z) = rt L m (ShimuraPoints.map hL z) := by
  induction z using Quot.ind
  rfl

theorem val_eq (x : S₀) {L L' : levels (glGroup ℚ)} (e : L.1 = L'.1) {p}
    (hp : x.1 L = Quot.mk _ p) : x.1 L' = Quot.mk _ p := by
  rw [← x.2 L' L e.le, hp]
  rfl

theorem hecke_val (g : (glGroup ℚ).points 𝔸f) (x : S₀) (K : levels (glGroup ℚ)) :
    (x.hecke g).1 K = rt K.1 g (x.1 K) := by
  obtain ⟨p, hp⟩ := Quot.exists_rep (x.1 K)
  have hm : K.1.map (MulAut.conj (g : GA)).toMonoidHom ∈ levels (glGroup ℚ) := by
    rw [map_conj]
    exact K.2
  have h₁ := val_eq x (L' := ⟨_, hm⟩) (map_conj _ K.1).symm hp.symm
  have e : (x.hecke g).1 K = ShimuraPoints.hecke g K.1 (x.1 ⟨_, hm⟩) := rfl
  rw [e, h₁, ← hp, rt_mk]
  rfl

theorem hecke_one (x : S₀) : x.hecke 1 = x :=
  Subtype.ext (funext fun K => by rw [hecke_val, rt_one])

theorem hecke_mul (g g' : (glGroup ℚ).points 𝔸f) (x : S₀) :
    x.hecke (g * g') = (x.hecke g).hecke g' :=
  Subtype.ext (funext fun K => by rw [hecke_val, hecke_val, hecke_val, rt_mul])

/-- The Hecke permutation of `M(G,h)(ℂ)`. -/
def heckeEquiv (g : (glGroup ℚ).points 𝔸f) : S₀ ≃ S₀ where
  toFun := InfiniteLevel.hecke g
  invFun := InfiniteLevel.hecke g⁻¹
  left_inv x := by rw [← hecke_mul, mul_inv_cancel, hecke_one]
  right_inv x := by rw [← hecke_mul, inv_mul_cancel, hecke_one]

/-- The constant family `([p]_K)_K`. -/
def cst (p : shimuraDomain (glGroup ℚ) hGm × (glGroup ℚ).points 𝔸f) : S₀ :=
  ⟨fun _ => Quot.mk _ p, fun _ _ _ => rfl⟩

theorem exists_rt {K L : Subgroup GA} (hKG : K ≤ (glGroup ℚ).points 𝔸f)
    {p p' : shimuraDomain (glGroup ℚ) hGm × (glGroup ℚ).points 𝔸f}
    (h : (Quot.mk _ p : ShimuraPoints (glGroup ℚ) hGm K) = Quot.mk _ p') :
    ∃ k : (glGroup ℚ).points 𝔸f, (k : GA) ∈ K ∧
      (Quot.mk _ p' : ShimuraPoints (glGroup ℚ) hGm L) = rt L k (Quot.mk _ p) := by
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab =>
    obtain ⟨q, hq, k, hk, h₁, h₂⟩ := hab
    refine ⟨⟨k, hKG hk⟩, hk, (Quot.sound ⟨q, hq, 1, one_mem _, h₁, ?_⟩).symm⟩
    rw [h₂, mul_one, Subgroup.coe_mul, mul_assoc]
  | refl a => exact ⟨1, one_mem _, (rt_one _ _).symm⟩
  | symm a b _ ih =>
    obtain ⟨k, hk, e⟩ := ih
    refine ⟨k⁻¹, by simpa using inv_mem hk, ?_⟩
    rw [e]
    exact ((rt_mul L k k⁻¹ _).symm.trans ((congrArg (fun m => rt L m _) (mul_inv_cancel k)).trans
      (rt_one L _))).symm
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁, e₁⟩ := ih₁
    obtain ⟨k₂, hk₂, e₂⟩ := ih₂
    exact ⟨k₁ * k₂, mul_mem hk₁ hk₂,
      e₂.trans ((congrArg (rt L k₂) e₁).trans (rt_mul L k₁ k₂ _).symm)⟩

/-- `G(𝔸_f)`-points. -/
abbrev T₀ : Type := (glGroup ℚ).points 𝔸f

theorem levels_inf (L₁ L₂ : levels (glGroup ℚ)) : L₁.1 ⊓ L₂.1 ∈ levels (glGroup ℚ) := by
  obtain ⟨h1, c1, o1⟩ := L₁.2
  obtain ⟨-, -, o2⟩ := L₂.2
  refine ⟨inf_le_left.trans h1, ?_, ?_⟩
  · have hc1 : IsCompact (((↑) : T₀ → GA) ⁻¹' (L₁.1 : Set GA)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' c1 fun x hx => ⟨⟨x, h1 hx⟩, rfl⟩
    have hcl2 : IsClosed (((↑) : T₀ → GA) ⁻¹' (L₂.1 : Set GA)) :=
      Subgroup.isClosed_of_isOpen (L₂.1.subgroupOf _) o2
    have := (hc1.inter_right hcl2).image continuous_subtype_val
    convert this using 1
    ext x
    simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_image,
      Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun hx => ⟨⟨h1 hx.1, hx.1⟩, hx.2⟩, fun ⟨⟨_, h⟩, h'⟩ => ⟨h, h'⟩⟩
  · rw [Subgroup.coe_inf, Set.preimage_inter]
    exact o1.inter o2

/-- The levels inside `K`. -/
abbrev Sub (K : levels (glGroup ℚ)) : Type := {L : levels (glGroup ℚ) // L.1 ≤ K.1}

/-- The fibres of `M(G,h)(ℂ) → Sh_K(ℂ)` are the `K`-orbits (Deligne 2.1, `K` compact). -/
theorem exists_hecke_of_eq (K : levels (glGroup ℚ)) (x y : S₀) (hab : x.1 K = y.1 K) :
    ∃ k : (glGroup ℚ).points 𝔸f, (k : GA) ∈ K.1 ∧ y = x.hecke k := by
  obtain ⟨-, hKc, hKo⟩ := K.2
  let Ks : Set T₀ := (↑) ⁻¹' (K.1 : Set GA)
  have hKcpt : IsCompact Ks :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hKc fun x hx => ⟨⟨x, K.2.1 hx⟩, rfl⟩
  have hKcl : IsClosed Ks := Subgroup.isClosed_of_isOpen (K.1.subgroupOf _) hKo
  let t : Sub K → Set T₀ := fun L => Ks ∩ {k | rt L.1.1 k (x.1 L.1) = y.1 L.1}
  have hmono : ∀ L L' : Sub K, L'.1.1 ≤ L.1.1 → t L' ⊆ t L := by
    rintro L L' hL k ⟨hk, e⟩
    refine ⟨hk, ?_⟩
    have := congrArg (ShimuraPoints.map hL) e
    rwa [rt_map, x.2 L.1 L'.1 hL, y.2 L.1 L'.1 hL] at this
  have : Nonempty (Sub K) := ⟨⟨K, le_rfl⟩⟩
  have hD : ∀ L : Sub K, IsClosed {k : T₀ | rt L.1.1 k (x.1 L.1) = y.1 L.1} := by
    intro L
    refine IsLocallyConstant.isClosed_fiber ?_ _
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun k₀ => ?_
    obtain ⟨-, -, hLo⟩ := L.1.2
    have hU : IsOpen {k : T₀ | k₀⁻¹ * k ∈ ((↑) ⁻¹' (L.1.1 : Set GA) : Set T₀)} :=
      hLo.preimage (continuous_const.mul continuous_id)
    refine Filter.eventually_of_mem (hU.mem_nhds (by simp [one_mem])) fun k hk => ?_
    have e : k = k₀ * (k₀⁻¹ * k) := by group
    rw [e, rt_mul, rt_of_mem _ _ hk]
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun L₁ L₂ => by
      let L₃ : Sub K := ⟨⟨_, levels_inf L₁.1 L₂.1⟩, inf_le_left.trans L₁.2⟩
      exact ⟨L₃, hmono L₁ L₃ inf_le_left, hmono L₂ L₃ inf_le_right⟩)
    (fun L => by
      obtain ⟨p, hp⟩ := Quot.exists_rep (x.1 L.1)
      obtain ⟨p', hp'⟩ := Quot.exists_rep (y.1 L.1)
      have hx : x.1 K = Quot.mk _ p := by rw [← x.2 K L.1 L.2, ← hp]; rfl
      have hy : y.1 K = Quot.mk _ p' := by rw [← y.2 K L.1 L.2, ← hp']; rfl
      obtain ⟨k, hk, e⟩ := exists_rt (L := L.1.1) K.2.1 (hx.symm.trans (hab.trans hy))
      exact ⟨k, hk, ((congrArg (rt L.1.1 k) hp.symm).trans e.symm).trans hp'⟩)
    (fun L => hKcpt.of_isClosed_subset (hKcl.inter (hD L)) Set.inter_subset_left)
    (fun L => hKcl.inter (hD L))
  have hk' := Set.mem_iInter.1 hk
  refine ⟨k, (hk' ⟨K, le_rfl⟩).1, Subtype.ext (funext fun L => ?_)⟩
  let L' : Sub K := ⟨⟨_, levels_inf L K⟩, inf_le_right⟩
  have e := (hk' L').2
  rw [hecke_val, ← y.2 L L' inf_le_left, ← e, rt_map, x.2 L L' inf_le_left]

end Torus

section Ext

open Limits

/-- Two morphisms out of a reduced scheme agreeing after a point-surjective family. -/
theorem ext_of_points {X Y : Scheme.{0}} [IsReduced X] {ι : Type} (W : ι → Scheme.{0})
    (w : ∀ i, W i ⟶ X) (hw : ∀ x : X, ∃ i y, w i y = x) (u v : X ⟶ Y)
    (h : ∀ i, w i ≫ u = w i ≫ v) : u = v := by
  let ρ : ∐ W ⟶ X := Sigma.desc w
  have hρ : Surjective ρ := ⟨fun x => by
    obtain ⟨i, y, rfl⟩ := hw x
    exact ⟨Sigma.ι W i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩⟩
  have hρu : ρ ≫ u = ρ ≫ v := Sigma.hom_ext _ _ fun i => by simp [ρ, h i]
  have hpt : ∀ x, u x = v x := by
    intro x
    obtain ⟨z, rfl⟩ := hρ.surj x
    rw [← Scheme.Hom.comp_apply, hρu, Scheme.Hom.comp_apply]
  refine Scheme.hom_ext_of_forall u v fun x => ?_
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (u x))
  let U := u ⁻¹ᵁ V ⊓ v ⁻¹ᵁ V
  have hxU : x ∈ U := ⟨hxV, by simpa [hpt x] using hxV⟩
  refine ⟨U, hxU, ?_⟩
  have hu : U.ι ≫ u = u.resLE V U inf_le_left ≫ V.ι := (Scheme.Hom.resLE_comp_ι _ _).symm
  have hv : U.ι ≫ v = v.resLE V U inf_le_right ≫ V.ι := (Scheme.Hom.resLE_comp_ι _ _).symm
  rw [hu, hv]
  congr 1
  have : IsAffine V := hV
  have : Surjective (ρ ∣_ U) := IsZariskiLocalAtTarget.restrict hρ U
  refine ext_of_isDominant_of_isSeparated (terminal.from V.toScheme) (terminal.hom_ext _ _)
    (ρ ∣_ U) ?_
  rw [← cancel_mono V.ι, Category.assoc, Category.assoc, ← hu, ← hv, ← Category.assoc,
    ← Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc, hρu]

end Ext

section Model

open ShimuraDatum Limits

variable (E : Subfield ℂ)

/-- `Sh_K(ℂ)`. -/
abbrev Sh (K : levels (glGroup ℚ)) : Type := ShimuraPoints (glGroup ℚ) hGm K.1

instance (K : levels (glGroup ℚ)) : Finite (Sh K) := finite_sh hGm K

instance (K : levels (glGroup ℚ)) : Fintype (Sh K) := Fintype.ofFinite _

instance (K : levels (glGroup ℚ)) : DecidableEq (Sh K) := Classical.decEq _

theorem map_refl (K : levels (glGroup ℚ)) (q : Sh K) : ShimuraPoints.map (le_refl K.1) q = q := by
  induction q using Quot.ind
  rfl

theorem map_map {K L N : levels (glGroup ℚ)} (h₁ : K.1 ≤ L.1) (h₂ : L.1 ≤ N.1) (q : Sh K) :
    ShimuraPoints.map h₂ (ShimuraPoints.map h₁ q) = ShimuraPoints.map (h₁.trans h₂) q := by
  induction q using Quot.ind
  rfl

theorem exists_pt (K : levels (glGroup ℚ)) (q : Sh K) : ∃ x : S₀, x.1 K = q := by
  induction q using Quot.ind with
  | mk p => exact ⟨cst p, rfl⟩

/-- A point of `M(G,h)(ℂ)` over `q ∈ Sh_K(ℂ)`. -/
def secPt (K : levels (glGroup ℚ)) (q : Sh K) : S₀ := (exists_pt K q).choose

theorem secPt_spec (K : levels (glGroup ℚ)) (q : Sh K) : (secPt K q).1 K = q :=
  (exists_pt K q).choose_spec

/-- `ψ ↦ ψ ∘ π_K`. -/
def pull (K : levels (glGroup ℚ)) : (Sh K → E) →+* (S₀ → E) :=
  RingHom.pi fun x => Pi.evalRingHom (fun _ => E) (x.1 K)

theorem pull_apply (K : levels (glGroup ℚ)) (ψ : Sh K → E)
    (x : S₀) : pull E K ψ x = ψ (x.1 K) := rfl

/-- `ψ ↦ ψ ∘ (Sh_K → Sh_L)`, `K ⊆ L`. -/
def pullMap {K L : levels (glGroup ℚ)} (h : K ≤ L) : (Sh L → E) →+* (Sh K → E) :=
  RingHom.pi fun q => Pi.evalRingHom (fun _ => E) (ShimuraPoints.map h q)

theorem pull_pullMap {K L : levels (glGroup ℚ)} (h : K ≤ L) (ψ : Sh L → E) :
    pull E K (pullMap E h ψ) = pull E L ψ :=
  funext fun x => congrArg ψ (x.2 L K h)

theorem directed_range : Directed (· ≤ ·) fun K : levels (glGroup ℚ) => (pull E K).range := by
  intro K L
  refine ⟨⟨_, levels_inf K L⟩, ?_, ?_⟩
  · rintro _ ⟨ψ, rfl⟩
    exact ⟨pullMap E (K := ⟨_, levels_inf K L⟩) (inf_le_left : K.1 ⊓ L.1 ≤ K.1) ψ,
      pull_pullMap E _ ψ⟩
  · rintro _ ⟨ψ, rfl⟩
    exact ⟨pullMap E (K := ⟨_, levels_inf K L⟩) (inf_le_right : K.1 ⊓ L.1 ≤ L.1) ψ,
      pull_pullMap E _ ψ⟩

/-- `A_∞`: the functions `M(G,h)(ℂ) → E` factoring through some `Sh_K(ℂ)`. -/
def Ainf : Subring (S₀ → E) := ⨆ K : levels (glGroup ℚ), (pull E K).range

theorem mem_Ainf {φ : S₀ → E} : φ ∈ Ainf E ↔ ∃ K ψ, pull E K ψ = φ := by
  rw [Ainf, Subring.mem_iSup_of_directed (directed_range E)]
  rfl

/-- `Sh_K → E` into `A_∞`. -/
def incl (K : levels (glGroup ℚ)) : (Sh K → E) →+* Ainf E :=
  (pull E K).codRestrict _ fun ψ => (mem_Ainf E).2 ⟨K, ψ, rfl⟩

theorem incl_apply (K : levels (glGroup ℚ)) (ψ : Sh K → E)
    (x : S₀) : (incl E K ψ).1 x = ψ (x.1 K) :=
  rfl

theorem exists_incl (φ : Ainf E) : ∃ K ψ, incl E K ψ = φ := by
  obtain ⟨K, ψ, h⟩ := (mem_Ainf E).1 φ.2
  exact ⟨K, ψ, Subtype.ext h⟩

/-- Evaluation `A_∞ → E` at a point of `M(G,h)(ℂ)`. -/
def ev (x : S₀) : Ainf E →+* E := (Pi.evalRingHom (fun _ => E) x).comp (Ainf E).subtype

/-- The diagram `K ↦ (Sh_K(ℂ) → E)`. -/
def diagram : (levels (glGroup ℚ))ᵒᵖ ⥤ CommRingCat.{0} where
  obj K := CommRingCat.of (Sh K.unop → E)
  map f := CommRingCat.ofHom (pullMap E f.unop.le)
  map_id K := CommRingCat.hom_ext (RingHom.ext fun ψ => funext fun q => congrArg ψ (map_refl _ q))
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun ψ => funext fun q =>
    congrArg ψ (map_map _ _ q).symm)

/-- The cocone `(Sh_K(ℂ) → E) → A_∞`. -/
def cocone : Cocone (diagram E) where
  pt := CommRingCat.of (Ainf E)
  ι :=
    { app K := CommRingCat.ofHom (incl E K.unop)
      naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun ψ =>
        Subtype.ext (pull_pullMap E f.unop.le ψ)) }

instance : IsCodirectedOrder (levels (glGroup ℚ)) :=
  ⟨fun K L => ⟨⟨_, levels_inf K L⟩, (inf_le_left : K.1 ⊓ L.1 ≤ K.1),
    (inf_le_right : K.1 ⊓ L.1 ≤ L.1)⟩⟩

/-- The meet of two levels. -/
abbrev meet (K L : levels (glGroup ℚ)) : levels (glGroup ℚ) := ⟨_, levels_inf K L⟩

theorem incl_eq {K L : levels (glGroup ℚ)} {ψ : Sh K → E} {ψ' : Sh L → E}
    (h : incl E K ψ = incl E L ψ') :
    pullMap E (K := meet K L) (inf_le_left : K.1 ⊓ L.1 ≤ K.1) ψ =
      pullMap E (K := meet K L) (inf_le_right : K.1 ⊓ L.1 ≤ L.1) ψ' := by
  funext q
  obtain ⟨x, rfl⟩ := exists_pt (meet K L) q
  have := congrArg (fun φ : Ainf E => φ.1 x) h
  exact (congrArg ψ (x.2 K (meet K L) inf_le_left)).trans
    (this.trans (congrArg ψ' (x.2 L (meet K L) inf_le_right)).symm)

theorem s_w (s : Cocone (diagram E)) {N K : levels (glGroup ℚ)} (h : N ≤ K) (ψ : Sh K → E) :
    (s.ι.app (Opposite.op N)).hom (pullMap E h ψ) = (s.ι.app (Opposite.op K)).hom ψ :=
  congrArg (fun g => g.hom ψ) (s.w (homOfLE h).op)

/-- The map `A_∞ → s` of a cocone. -/
def descFun (s : Cocone (diagram E)) (φ : Ainf E) : s.pt :=
  (s.ι.app (Opposite.op (exists_incl E φ).choose)).hom (exists_incl E φ).choose_spec.choose

theorem descFun_eq (s : Cocone (diagram E)) {K : levels (glGroup ℚ)} (ψ : Sh K → E) :
    descFun E s (incl E K ψ) = (s.ι.app (Opposite.op K)).hom ψ := by
  have h := (exists_incl E (incl E K ψ)).choose_spec.choose_spec
  rw [descFun, ← s_w E s (N := meet _ K) (inf_le_left : _ ⊓ K.1 ≤ _), incl_eq E h, s_w]

theorem exists_incl₂ (φ φ' : Ainf E) :
    ∃ N ψ ψ', incl E N ψ = φ ∧ incl E N ψ' = φ' := by
  obtain ⟨K, ψ, rfl⟩ := exists_incl E φ
  obtain ⟨L, ψ', rfl⟩ := exists_incl E φ'
  exact ⟨meet K L, pullMap E (inf_le_left : K.1 ⊓ L.1 ≤ K.1) ψ,
    pullMap E (inf_le_right : K.1 ⊓ L.1 ≤ L.1) ψ', Subtype.ext (pull_pullMap E _ ψ),
    Subtype.ext (pull_pullMap E _ ψ')⟩

/-- The ring map `A_∞ → s` of a cocone. -/
def descHom (s : Cocone (diagram E)) : Ainf E →+* s.pt where
  toFun := descFun E s
  map_one' := by
    obtain ⟨K⟩ := (inferInstance : Nonempty (levels (glGroup ℚ)))
    rw [← map_one (incl E K), descFun_eq]
    exact map_one _
  map_mul' φ φ' := by
    obtain ⟨N, ψ, ψ', rfl, rfl⟩ := exists_incl₂ E φ φ'
    rw [← map_mul, descFun_eq, descFun_eq, descFun_eq]
    exact map_mul _ _ _
  map_zero' := by
    obtain ⟨K⟩ := (inferInstance : Nonempty (levels (glGroup ℚ)))
    rw [← map_zero (incl E K), descFun_eq]
    exact map_zero _
  map_add' φ φ' := by
    obtain ⟨N, ψ, ψ', rfl, rfl⟩ := exists_incl₂ E φ φ'
    rw [← map_add, descFun_eq, descFun_eq, descFun_eq]
    exact map_add _ _ _

/-- `A_∞ = colim_K (Sh_K(ℂ) → E)`. -/
def isColimit : IsColimit (cocone E) where
  desc s := CommRingCat.ofHom (descHom E s)
  fac s K := CommRingCat.hom_ext (RingHom.ext fun ψ => descFun_eq E s ψ)
  uniq s m hm := CommRingCat.hom_ext (RingHom.ext fun φ => by
    obtain ⟨K, ψ, rfl⟩ := exists_incl E φ
    change m.hom (incl E K ψ) = descFun E s (incl E K ψ)
    rw [descFun_eq, ← hm (Opposite.op K)]
    rfl)

end Model

section Points

variable (E : Subfield ℂ)

theorem preimage_comp {R S : CommRingCat.{0}} (x : Spec (.of ℂ) ⟶ Spec R) (f : S ⟶ R) :
    Spec.preimage (x ≫ Spec.map f) = f ≫ Spec.preimage x :=
  Spec.map_injective (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage])

theorem preimage_over {A : Type} [CommRing A] [Algebra E A]
    (x : Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E A)))) (e : E) :
    (Spec.preimage x.1).hom (algebraMap E A e) = (e : ℂ) := by
  have h := congrArg Spec.preimage x.2
  rw [preimage_comp, Spec.preimage_map] at h
  exact congrArg (fun g => g.hom e) h

theorem exists_eval {S : Type} [Fintype S] (φ : (S → E) →+* ℂ)
    (hφ : ∀ e : E, φ (algebraMap E (S → E) e) = e) : ∃ q, ∀ ψ, φ ψ = ((ψ q : E) : ℂ) := by
  classical
  have hs : ∑ q, (Pi.single q (1 : E) : S → E) = 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ q, φ (Pi.single q 1) = 1 := by rw [← map_sum, hs, map_one]
  obtain ⟨q, hq⟩ : ∃ q, φ (Pi.single q 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h1
  refine ⟨q, fun ψ => ?_⟩
  have e1 : ψ * Pi.single q 1 = algebraMap E (S → E) (ψ q) * Pi.single q 1 := by
    funext i
    by_cases hi : i = q
    · subst hi
      simp
    · simp [Pi.single_apply, hi]
  have := congrArg φ e1
  rw [map_mul, map_mul, hφ] at this
  exact mul_right_cancel₀ hq this

theorem eval_inj {S : Type} {q q' : S} (h : ∀ ψ : S → E, ψ q = ψ q') : q = q' := by
  classical
  by_contra hne
  have := h (Pi.single q 1)
  simp [Pi.single_apply, Ne.symm hne] at this

/-- The point `q` of a finite constant `E`-scheme from a `ℂ`-point over `E`. -/
def sel {S : Type} [Fintype S]
    (x : Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E (S → E))))) : S :=
  (exists_eval E (Spec.preimage x.1).hom (preimage_over E x)).choose

theorem sel_spec {S : Type} [Fintype S]
    (x : Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E (S → E))))) (ψ : S → E) :
    (Spec.preimage x.1).hom ψ = ((ψ (sel E x) : E) : ℂ) :=
  (exists_eval E (Spec.preimage x.1).hom (preimage_over E x)).choose_spec ψ

theorem sel_eq {S : Type} [Fintype S]
    (x : Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E (S → E))))) (q : S)
    (h : ∀ ψ : S → E, (Spec.preimage x.1).hom ψ = ((ψ q : E) : ℂ)) : sel E x = q :=
  eval_inj E fun ψ => Subtype.ext ((sel_spec E x ψ).symm.trans (h ψ))

/-- The `ℂ`-point over `E` of a finite constant `E`-scheme at `q`. -/
def ptOf {S : Type} [Fintype S] (q : S) :
    Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E (S → E)))) :=
  ⟨Spec.map (CommRingCat.ofHom ((algebraMap E ℂ).comp (Pi.evalRingHom (fun _ => E) q))), by
    rw [← Spec.map_comp]
    rfl⟩

/-- The `ℂ`-points over `E` of `Spec (S → E)`, `S` finite, are `S`. -/
def pointsEquiv (S : Type) [Fintype S] :
    Scheme.PointsOver E (Spec.map (CommRingCat.ofHom (algebraMap E (S → E)))) ≃ S where
  toFun := sel E
  invFun := ptOf E
  left_inv x := Subtype.ext (by
    change Spec.map (CommRingCat.ofHom
      ((algebraMap E ℂ).comp (Pi.evalRingHom (fun _ => E) (sel E x)))) = x.1
    conv_rhs => rw [← Spec.map_preimage x.1]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun ψ => ?_)
    exact (sel_spec E x ψ).symm)
  right_inv q := sel_eq E _ q fun ψ => by
    rw [ptOf, Spec.preimage_map]
    rfl

end Points

section Model

open ShimuraDatum Limits

variable (E : Subfield ℂ)

/-- The maximal level. -/
abbrev K₀ : levels (glGroup ℚ) := ⟨_, zhatGL_mem_levels⟩

/-- `E → A_∞`, the constants. -/
def constHom : E →+* Ainf E := (incl E K₀).comp (algebraMap E (Sh K₀ → E))

instance : Algebra E (Ainf E) := (constHom E).toAlgebra

instance : IsReduced (Ainf E) := isReduced_of_injective (Ainf E).subtype Subtype.val_injective

/-- `φ ↦ φ ∘ (· g)`. -/
def heckeFun (g : (glGroup ℚ).points 𝔸f) : (S₀ → E) →+* (S₀ → E) :=
  RingHom.pi fun x => Pi.evalRingHom (fun _ => E) (x.hecke g)

theorem heckeFun_pull (g : (glGroup ℚ).points 𝔸f) (K : levels (glGroup ℚ)) (ψ : Sh K → E) :
    heckeFun E g (pull E K ψ) = pull E K (fun q => ψ (rt K.1 g q)) :=
  funext fun x => congrArg ψ (hecke_val g x K)

/-- The action of `g ∈ G(𝔸_f)` on `A_∞`. -/
def sig (g : (glGroup ℚ).points 𝔸f) : Ainf E →+* Ainf E :=
  ((heckeFun E g).comp (Ainf E).subtype).codRestrict _ fun φ => by
    obtain ⟨K, ψ, h⟩ := (mem_Ainf E).1 φ.2
    exact (mem_Ainf E).2 ⟨K, _, (heckeFun_pull E g K ψ).symm.trans (congrArg _ h)⟩

theorem sig_incl (g : (glGroup ℚ).points 𝔸f) (K : levels (glGroup ℚ)) (ψ : Sh K → E) :
    sig E g (incl E K ψ) = incl E K (fun q => ψ (rt K.1 g q)) :=
  Subtype.ext (heckeFun_pull E g K ψ)

theorem sig_mul (g g' : (glGroup ℚ).points 𝔸f) : sig E (g * g') = (sig E g).comp (sig E g') :=
  RingHom.ext fun φ => Subtype.ext (funext fun x => congrArg φ.1 (hecke_mul g g' x))

theorem sig_one : sig E 1 = RingHom.id _ :=
  RingHom.ext fun φ => Subtype.ext (funext fun x => congrArg φ.1 (hecke_one x))

/-- `sig g` as an isomorphism. -/
def sigIso (g : (glGroup ℚ).points 𝔸f) : CommRingCat.of (Ainf E) ≅ CommRingCat.of (Ainf E) where
  hom := CommRingCat.ofHom (sig E g)
  inv := CommRingCat.ofHom (sig E g⁻¹)
  hom_inv_id := CommRingCat.hom_ext (by
    change (sig E g⁻¹).comp (sig E g) = _
    rw [← sig_mul, inv_mul_cancel, sig_one]
    rfl)
  inv_hom_id := CommRingCat.hom_ext (by
    change (sig E g).comp (sig E g⁻¹) = _
    rw [← sig_mul, mul_inv_cancel, sig_one]
    rfl)

/-- The scheme `M = Spec A_∞`. -/
abbrev Msch : Scheme.{0} := Spec (CommRingCat.of (Ainf E))

/-- The right action of `G(𝔸_f)` on `M`. -/
def act : ((glGroup ℚ).points 𝔸f)ᵐᵒᵖ →* Aut (Msch E) where
  toFun g := Scheme.Spec.mapIso (sigIso E g.unop).op
  map_one' := Iso.ext (by
    change Spec.map (CommRingCat.ofHom (sig E 1)) = 𝟙 _
    rw [sig_one]
    exact Spec.map_id _)
  map_mul' a b := Iso.ext (by
    change Spec.map (CommRingCat.ofHom (sig E (b.unop * a.unop))) =
      Spec.map (CommRingCat.ofHom (sig E b.unop)) ≫ Spec.map (CommRingCat.ofHom (sig E a.unop))
    rw [← Spec.map_comp, sig_mul]
    rfl)

theorem act_hom (g : (glGroup ℚ).points 𝔸f) :
    (act E (.op g)).hom = Spec.map (CommRingCat.ofHom (sig E g)) := rfl

/-- `M → Spec E`. -/
abbrev Mover : Msch E ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E (Ainf E)))

/-- `K\M → Spec E`. -/
abbrev levelOver (K : levels (glGroup ℚ)) : Spec (CommRingCat.of (Sh K → E)) ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E (Sh K → E)))

/-- `M → K\M`. -/
abbrev proj (K : levels (glGroup ℚ)) : Msch E ⟶ Spec (CommRingCat.of (Sh K → E)) :=
  Spec.map (CommRingCat.ofHom (incl E K))

theorem proj_over (K : levels (glGroup ℚ)) : proj E K ≫ levelOver E K = Mover E := by
  rw [← Spec.map_comp]
  rfl

theorem act_proj (K : levels (glGroup ℚ)) (k : (glGroup ℚ).points 𝔸f) (hk : (k : GA) ∈ K.1) :
    (act E (.op k)).hom ≫ proj E K = proj E K := by
  rw [act_hom, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun ψ => ?_)
  change sig E k (incl E K ψ) = incl E K ψ
  rw [sig_incl]
  exact congrArg (incl E K) (funext fun q => congrArg ψ (rt_of_mem K.1 k hk q))

/-- Evaluation at `x ∈ M(G,h)(ℂ)` as an `E`-point of `M`. -/
abbrev pt (x : S₀) : Spec (.of E) ⟶ Msch E := Spec.map (CommRingCat.ofHom (ev E x))

/-- The section `K\M → M` through the points `secPt`. -/
def secHom (K : levels (glGroup ℚ)) : Ainf E →+* (Sh K → E) :=
  RingHom.pi fun q => ev E (secPt K q)

theorem sec_proj (K : levels (glGroup ℚ)) :
    Spec.map (CommRingCat.ofHom (secHom E K)) ≫ proj E K = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun ψ => funext fun q => congrArg ψ (secPt_spec K q))

theorem pt_proj_sec (K : levels (glGroup ℚ)) (x : S₀) :
    pt E x ≫ proj E K ≫ Spec.map (CommRingCat.ofHom (secHom E K)) = pt E (secPt K (x.1 K)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem pt_act (x : S₀) (k : (glGroup ℚ).points 𝔸f) :
    pt E x ≫ (act E (.op k)).hom = pt E (x.hecke k) := by
  rw [act_hom, ← Spec.map_comp]
  rfl

/-- The indicator of `q ∈ Sh_K(ℂ)`. -/
def δ (K : levels (glGroup ℚ)) (q : Sh K) : Sh K → E := Pi.single q 1

theorem δ_apply (K : levels (glGroup ℚ)) (q q' : Sh K) : δ E K q q' = if q' = q then 1 else 0 :=
  Pi.single_apply _ _ _

/-- The idempotent of `q ∈ Sh_K(ℂ)` in `A_∞`. -/
def idem (K : levels (glGroup ℚ)) (q : Sh K) : Ainf E := incl E K (δ E K q)

theorem sum_idem (K : levels (glGroup ℚ)) : ∑ q, idem E K q = 1 := by
  have hs : ∑ q, δ E K q = 1 := by
    ext i
    simp [Finset.sum_apply, δ_apply]
  simp only [idem]
  rw [← map_sum, hs, map_one]

theorem idem_mul_ne (K : levels (glGroup ℚ)) {q q' : Sh K} (h : q ≠ q') :
    idem E K q * idem E K q' = 0 := by
  refine Subtype.ext (funext fun y => ?_)
  change δ E K q (y.1 K) * δ E K q' (y.1 K) = 0
  by_cases hy : y.1 K = q
  · rw [hy]
    simp [δ_apply, h]
  · simp [δ_apply, hy]

/-- Every prime of `A_∞` is the kernel of an evaluation. -/
theorem exists_ker (𝔭 : Ideal (Ainf E)) [h𝔭 : 𝔭.IsPrime] :
    ∃ x : S₀, RingHom.ker (ev E x) = 𝔭 := by
  have hex : ∀ K : levels (glGroup ℚ), ∃ q, idem E K q ∉ 𝔭 := fun K => by
    by_contra hc
    push Not at hc
    exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).2
      (sum_idem E K ▸ Ideal.sum_mem _ fun q _ => hc q))
  have huniq : ∀ K q q', idem E K q ∉ 𝔭 → idem E K q' ∉ 𝔭 → q = q' := fun K q q' h h' => by
    by_contra hne
    rcases h𝔭.mem_or_mem (by rw [idem_mul_ne E K hne]; exact 𝔭.zero_mem) with h₁ | h₁
    exacts [h h₁, h' h₁]
  choose c hc using hex
  have hcompat : ∀ K K' : levels (glGroup ℚ), ∀ hK : K'.1 ≤ K.1,
      ShimuraPoints.map hK (c K') = c K := by
    intro K K' hK
    refine huniq K _ _ (fun hm => hc K' ?_) (hc K)
    have e : idem E K' (c K') * idem E K (ShimuraPoints.map hK (c K')) = idem E K' (c K') :=
      Subtype.ext (funext fun y => by
        change δ E K' (c K') (y.1 K') * δ E K (ShimuraPoints.map hK (c K')) (y.1 K) =
          δ E K' (c K') (y.1 K')
        by_cases hy : y.1 K' = c K'
        · rw [← y.2 K K' hK, hy]
          simp [δ_apply]
        · simp [δ_apply, hy])
    rw [← e]
    exact 𝔭.mul_mem_left _ hm
  let x : S₀ := ⟨c, hcompat⟩
  have hle : RingHom.ker (ev E x) ≤ 𝔭 := by
    intro φ hφ
    obtain ⟨K, ψ, rfl⟩ := exists_incl E φ
    have h0 : incl E K ψ * idem E K (c K) = 0 := Subtype.ext (funext fun y => by
      change ψ (y.1 K) * δ E K (c K) (y.1 K) = 0
      by_cases hy : y.1 K = c K
      · rw [hy]
        rw [δ_apply, if_pos rfl, mul_one]
        exact RingHom.mem_ker.1 hφ
      · simp [δ_apply, hy])
    rcases h𝔭.mem_or_mem (h0 ▸ 𝔭.zero_mem) with h₁ | h₁
    · exact h₁
    · exact absurd h₁ (hc K)
  have hmax : (RingHom.ker (ev E x)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun e => ⟨algebraMap E (Ainf E) e, rfl⟩
  exact ⟨x, hmax.eq_of_le h𝔭.ne_top hle⟩

theorem pt_surjective (y : Msch E) : ∃ (x : S₀) (z : Spec (.of E)), pt E x z = y := by
  have := y.isPrime
  obtain ⟨x, hx⟩ := exists_ker E y.asIdeal
  refine ⟨x, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
  change Ideal.comap (ev E x) ⊥ = y.asIdeal
  rw [← RingHom.ker_eq_comap_bot, hx]

theorem isQuotient (K : levels (glGroup ℚ)) (Y : Scheme.{0}) (f : Msch E ⟶ Y)
    (hf : ∀ k : (glGroup ℚ).points 𝔸f, (k : GA) ∈ K.1 → (act E (.op k)).hom ≫ f = f) :
    ∃! f' : Spec (CommRingCat.of (Sh K → E)) ⟶ Y, proj E K ≫ f' = f := by
  refine ⟨Spec.map (CommRingCat.ofHom (secHom E K)) ≫ f, ?_, fun f' hf' => ?_⟩
  · refine ext_of_points (fun _ : S₀ => Spec (.of E)) (pt E) (fun y => pt_surjective E y) _ _
      fun x => ?_
    obtain ⟨k, hk, hx⟩ := exists_hecke_of_eq K x (secPt K (x.1 K)) (secPt_spec K _).symm
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pt E x), pt_proj_sec, hx,
      ← pt_act, Category.assoc, hf k hk]
  · rw [← hf', ← Category.assoc, sec_proj, Category.id_comp]

end Model

section Assemble

open ShimuraDatum Limits

variable (E : Subfield ℂ)

theorem preimage_proj (x : Spec (.of ℂ) ⟶ Msch E) (K : levels (glGroup ℚ)) (ψ : Sh K → E) :
    (Spec.preimage (x ≫ proj E K)).hom ψ = (Spec.preimage x).hom (incl E K ψ) := by
  rw [preimage_comp]
  rfl

theorem sel_proj (x : Scheme.PointsOver E (Mover E)) (K : levels (glGroup ℚ)) (ψ : Sh K → E) :
    (Spec.preimage (x.1 ≫ proj E K)).hom ψ =
      ((ψ (sel E (S := Sh K)
        ⟨x.1 ≫ proj E K, by rw [Category.assoc, proj_over, x.2]⟩) : E) : ℂ) := by
  have := sel_spec E (S := Sh K) ⟨x.1 ≫ proj E K, by rw [Category.assoc, proj_over, x.2]⟩ ψ
  exact this

/-- `m` on `ℂ`-points: the family of the images in every `Sh_K(ℂ)`. -/
def unifFun (x : Scheme.PointsOver E (Mover E)) : S₀ :=
  ⟨fun K => sel E (S := Sh K) ⟨x.1 ≫ proj E K, by rw [Category.assoc, proj_over, x.2]⟩,
    fun K K' hK => (sel_eq E _ _ fun ψ => by
      rw [preimage_proj, ← congrArg (fun φ => (Spec.preimage x.1).hom φ)
        (Subtype.ext (pull_pullMap E hK ψ) : incl E K' (pullMap E hK ψ) = incl E K ψ),
        ← preimage_proj, sel_proj]
      rfl).symm⟩

/-- The `ℂ`-point of `M` at `t ∈ M(G,h)(ℂ)`. -/
def unifInv (t : S₀) : Scheme.PointsOver E (Mover E) :=
  ⟨Spec.map (CommRingCat.ofHom ((algebraMap E ℂ).comp (ev E t))), by
    rw [← Spec.map_comp]
    rfl⟩

/-- `m : M(ℂ) ≅ M(G,h)(ℂ)`. -/
def unif : Scheme.PointsOver E (Mover E) ≃ S₀ where
  toFun := unifFun E
  invFun := unifInv E
  left_inv x := Subtype.ext (by
    change Spec.map (CommRingCat.ofHom ((algebraMap E ℂ).comp (ev E (unifFun E x)))) = x.1
    conv_rhs => rw [← Spec.map_preimage x.1]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun φ => ?_)
    obtain ⟨K, ψ, rfl⟩ := exists_incl E φ
    rw [← preimage_proj, sel_proj]
    rfl)
  right_inv t := Subtype.ext (funext fun K => sel_eq E _ _ fun ψ => by
    rw [preimage_proj]
    simp only [unifInv, Spec.preimage_map]
    rfl)

theorem levelLFT (K : levels (glGroup ℚ)) : LocallyOfFiniteType (levelOver E K) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap E (Sh K → E)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

end Assemble

section Character

theorem coord_one (A : Type) [CommRing A] [Algebra ℚ A] (i j : ChooseBasisIndex ℚ ℚ) :
    coord A 1 (i, j) = if i = j then 1 else 0 := by
  simp only [coord, Units.val_one, Module.End.one_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs <;> simp_all

theorem eq_of_coord (A : Type) [CommRing A] [Algebra ℚ A] {g g' : GeneralLinearGroup A (A ⊗[ℚ] ℚ)}
    (h : ∀ i j, coord A g (i, j) = coord A g' (i, j)) : g = g' := by
  set b := Algebra.TensorProduct.basis A (chooseBasis ℚ ℚ)
  exact Units.ext (b.ext fun j => b.ext_elem fun i => h i j)

/-- The equations `x_{ij} = δ_{ij}` of `g = 1`. -/
def oneEq : Set (MvPolynomial (ChooseBasisIndex ℚ ℚ × ChooseBasisIndex ℚ ℚ) ℚ) :=
  Set.range fun ij : ChooseBasisIndex ℚ ℚ × ChooseBasisIndex ℚ ℚ =>
    MvPolynomial.X ij - MvPolynomial.C (if ij.1 = ij.2 then 1 else 0)

theorem mem_one_iff (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] ℚ)) :
    g ∈ zeroLocus ℚ oneEq A ↔ g = 1 := by
  simp only [zeroLocus, oneEq, Set.mem_ofPred_eq, Set.forall_mem_range, map_sub,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero, Prod.forall]
  constructor
  · intro h
    refine eq_of_coord A fun i j => ?_
    rw [coord_one, h i j]
    split_ifs <;> simp
  · rintro rfl i j
    rw [coord_one]
    split_ifs <;> simp

/-- The trivial subgroup `1 ⊆ GL₁`, the derived group of `GL₁`. -/
def trivSub : AlgebraicSubgroup ℚ ℚ where
  equations := oneEq
  one_mem A _ _ := (mem_one_iff A 1).2 rfl
  mul_mem A _ _ g g' hg hg' := (mem_one_iff A _).2 (by
    rw [(mem_one_iff A g).1 hg, (mem_one_iff A g').1 hg', one_mul])
  inv_mem A _ _ g hg := (mem_one_iff A _).2 (by rw [(mem_one_iff A g).1 hg, inv_one])

theorem trivSub_derived : trivSub.points ℂ = ⁅(glGroup ℚ).points ℂ, (glGroup ℚ).points ℂ⁆ :=
  le_antisymm (fun g hg => by rw [(mem_one_iff ℂ g).1 hg]; exact one_mem _)
    (Subgroup.commutator_le.2 fun a _ b _ => (mem_one_iff ℂ _).2
      (commutatorElement_eq_one_iff_commute.2 (gl_comm ℂ a b)))

theorem glMap_rational_real (q : GeneralLinearGroup ℚ (ℚ ⊗[ℚ] ℚ)) :
    glMap conjℚ (glMap (Algebra.ofId ℚ ℂ) q) = glMap (Algebra.ofId ℚ ℂ) q := by
  simp only [glMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  congr 1
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
  exact AlgHom.commutes _ _

set_option maxRecDepth 8000 in
theorem rational_mem_adelic (q : GeneralLinearGroup ℚ (ℚ ⊗[ℚ] ℚ)) :
    (glMap (Algebra.ofId ℚ ℂ) q, glMap (Algebra.ofId ℚ 𝔸f) q) ∈ adelicPoints (glGroup ℚ) := by
  refine ⟨⟨mem_glGroup ℂ _, ?_⟩, mem_glGroup 𝔸f _⟩
  change glMap conjℚ (glMap (Algebra.ofId ℚ ℂ) q) = glMap (Algebra.ofId ℚ ℂ) q
  exact glMap_rational_real q

/-- `[x, a] ↦ [(1, a)]` modulo `π₀(K_∞)K̄` on `Sh_K(ℂ)` (well defined: `G` commutative). -/
def compClass (K : Subgroup GA) : ShimuraPoints (glGroup ℚ) hGm K →
    ComponentGroup (glGroup ℚ) trivSub trivSub_derived ⧸
      levelComponentSubgroup hGm trivSub trivSub_derived K :=
  Quot.lift (fun p => (ComponentGroup.ofFinite trivSub trivSub_derived p.2 : _ ⧸ _))
    fun p p' ⟨q, _, k, hk, _, h₂⟩ => by
      refine (QuotientGroup.eq (s := levelComponentSubgroup hGm trivSub trivSub_derived K)).2 ?_
      have hc : (glMap (Algebra.ofId ℚ ℂ) q)⁻¹ ∈ centralizerReal (glGroup ℚ) hGm := by
        rw [centralizerReal_pure]
        exact inv_mem (rational_mem_adelic q).1
      have hm : ((glMap (Algebra.ofId ℚ ℂ) q)⁻¹, (k : GA)) ∈ adelicPoints (glGroup ℚ) :=
        Subgroup.mem_prod.2 ⟨(Subgroup.mem_inf.1 hc).1, mem_glGroup 𝔸f _⟩
      have e : (ComponentGroup.ofFinite trivSub trivSub_derived p.2)⁻¹ *
          ComponentGroup.ofFinite trivSub trivSub_derived p'.2 =
          ComponentGroup.mk trivSub trivSub_derived ⟨_, rational_mem_adelic q⟩ *
            ComponentGroup.mk trivSub trivSub_derived ⟨_, hm⟩ := by
        simp only [ComponentGroup.ofFinite, MonoidHom.comp_apply, ← map_inv, ← map_mul]
        congr 1
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show (1 : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))⁻¹ * 1 =
            glMap (Algebra.ofId ℚ ℂ) q * (glMap (Algebra.ofId ℚ ℂ) q)⁻¹
          simp
        · show (p.2 : GA)⁻¹ * (p'.2 : GA) = glMap (Algebra.ofId ℚ 𝔸f) q * k
          rw [h₂, gl_comm 𝔸f _ (p.2 : GA)]
          group
      rw [e, ComponentGroup.mk_rational _ _ _ (mem_glGroup ℚ q), one_mul]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 ⟨hc, hk⟩)

theorem compClass_mkConj (K : Subgroup GA) (g : realPoints (glGroup ℚ))
    (a : (glGroup ℚ).points 𝔸f) :
    compClass K (ShimuraPoints.mkConj g a) =
      (componentClass trivSub trivSub_derived g a : _ ⧸ _) := by
  refine (QuotientGroup.eq (s := levelComponentSubgroup hGm trivSub trivSub_derived K)).2 ?_
  have hg : (g : GeneralLinearGroup ℂ _) ∈ centralizerReal (glGroup ℚ) hGm := by
    rw [centralizerReal_pure]
    exact g.2
  have hm : ((g : GeneralLinearGroup ℂ _), (1 : GA)) ∈ adelicPoints (glGroup ℚ) :=
    Subgroup.mem_prod.2 ⟨g.2, one_mem _⟩
  have e : (ComponentGroup.ofFinite trivSub trivSub_derived a)⁻¹ *
      componentClass trivSub trivSub_derived g a =
        ComponentGroup.mk trivSub trivSub_derived ⟨_, hm⟩ := by
    simp only [ComponentGroup.ofFinite, componentClass, MonoidHom.comp_apply, ← map_inv, ← map_mul]
    congr 1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show (1 : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))⁻¹ * (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)) =
        (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))
      simp
    · show (a : GA)⁻¹ * (a : GA) = 1
      simp
  rw [e]
  exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 ⟨hg, one_mem _⟩)

theorem preimage_galois {R : CommRingCat.{0}} (x : Spec (.of ℂ) ⟶ Spec R) (σ : ℂ →+* ℂ) :
    Spec.preimage (Spec.map (CommRingCat.ofHom σ) ≫ x) = Spec.preimage x ≫ CommRingCat.ofHom σ :=
  Spec.map_injective (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage])

/-- `Aut(ℂ/E)` fixes every `ℂ`-point of the split `K\M = Spec (Sh_K(ℂ) → E)`. -/
theorem sel_galois (E : Subfield ℂ) (K : levels (glGroup ℚ))
    (x : Scheme.PointsOver E (levelOver E K)) (σ : ℂ ≃ₐ[E] ℂ) :
    sel E (x.galois σ) = sel E x :=
  sel_eq E _ _ fun ψ => by
    change (Spec.preimage (Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ x.1)).hom ψ = _
    rw [preimage_galois, CommRingCat.hom_comp, RingHom.comp_apply, sel_spec]
    exact σ.commutes (ψ (sel E x))

end Character

section EpsTwo

/-- The place `p` of `ℚ`, `p` prime. -/
def placeOf (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp), by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero⟩

theorem valued_algebraMap (v : HeightOneSpectrum ℤ) (r : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) r) = v.valuation ℚ r :=
  valuedAdicCompletion_eq_valuation' v r

/-- `p⁻¹ ∉ O_p`. -/
theorem inv_not_mem_placeOf (p : ℕ) (hp : p.Prime) :
    algebraMap ℚ ((placeOf p hp).adicCompletion ℚ) (p : ℚ)⁻¹ ∉
      (placeOf p hp).adicCompletionIntegers ℚ := by
  rw [mem_adicCompletionIntegers, valued_algebraMap, map_inv₀,
    show ((p : ℚ)) = algebraMap ℤ ℚ (p : ℤ) by simp, valuation_of_algebraMap,
    intValuation_singleton _ (by exact_mod_cast hp.ne_zero) rfl, ← WithZero.exp_neg, neg_neg]
  exact fun h => absurd (WithZero.exp_le_exp.1 (h.trans_eq WithZero.exp_zero.symm)) (by norm_num)

/-- The place `2` of `ℚ`. -/
abbrev placeTwo : HeightOneSpectrum ℤ := placeOf 2 Nat.prime_two

/-- The place `3` of `ℚ`. -/
abbrev placeThree : HeightOneSpectrum ℤ := placeOf 3 Nat.prime_three

theorem placeThree_ne_placeTwo : placeThree ≠ placeTwo := fun e => by
  have h3 : (3 : ℤ) ∈ placeTwo.asIdeal := e ▸ Ideal.subset_span (by simp)
  rw [show placeTwo.asIdeal = Ideal.span {((2 : ℕ) : ℤ)} from rfl, Ideal.mem_span_singleton]
    at h3
  omega

open scoped Classical in
/-- The finite idèle `(-1)_2`: `-1` at `2`, `1` elsewhere. -/
def epsTwo : 𝔸f :=
  ⟨fun v => if v = placeTwo then -1 else 1, Filter.Eventually.of_forall fun v => by
    show (if v = placeTwo then (-1 : v.adicCompletion ℚ) else 1) ∈ v.adicCompletionIntegers ℚ
    split_ifs
    · exact neg_mem (one_mem _)
    · exact one_mem _⟩

open scoped Classical in
theorem epsTwo_apply (v : HeightOneSpectrum ℤ) :
    epsTwo v = if v = placeTwo then -1 else 1 := rfl

theorem epsTwo_mul_self (v : HeightOneSpectrum ℤ) : epsTwo v * epsTwo v = 1 := by
  classical
  rw [epsTwo_apply]
  split_ifs <;> simp

theorem epsTwo_mem (v : HeightOneSpectrum ℤ) : epsTwo v ∈ v.adicCompletionIntegers ℚ := by
  classical
  rw [epsTwo_apply]
  split_ifs
  · exact neg_mem (one_mem _)
  · exact one_mem _

/-- `(-1)_2 ∈ 𝔸_f^×`. -/
def epsTwoUnit : 𝔸fˣ :=
  ⟨epsTwo, epsTwo, FiniteAdeleRing.ext ℚ fun v => epsTwo_mul_self v,
    FiniteAdeleRing.ext ℚ fun v => epsTwo_mul_self v⟩

/-- The order-two idèle `ε = (-1)_2 ∈ GL₁(𝔸_f)`. -/
def epsTwoGL : (glGroup ℚ).points 𝔸f := ⟨scal 𝔸f epsTwoUnit, mem_glGroup 𝔸f _⟩

/-- `x ≡ 1 mod c` in `O_v`, i.e. `(x - 1)/c ∈ O_v`. -/
def CongOne (v : HeightOneSpectrum ℤ) (c : ℚ) (x : v.adicCompletion ℚ) : Prop :=
  (x - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹ ∈ v.adicCompletionIntegers ℚ

theorem congOne_one (v : HeightOneSpectrum ℤ) (c : ℚ) : CongOne v c 1 := by
  rw [CongOne, sub_self, zero_mul]
  exact zero_mem _

theorem congOne_mul {v : HeightOneSpectrum ℤ} {c : ℚ} {x y : v.adicCompletion ℚ}
    (hx : x ∈ v.adicCompletionIntegers ℚ) (hx' : CongOne v c x) (hy' : CongOne v c y) :
    CongOne v c (x * y) := by
  have e : (x * y - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹ =
      x * ((y - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹) +
        (x - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹ := by ring
  rw [CongOne, e]
  exact add_mem (mul_mem hx hy') hx'

theorem congOne_inv {v : HeightOneSpectrum ℤ} {c : ℚ} {x x' : v.adicCompletion ℚ}
    (hx' : x' ∈ v.adicCompletionIntegers ℚ) (hxx : x' * x = 1) (h : CongOne v c x) :
    CongOne v c x' := by
  have e : (x' - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹ =
      -(x' * ((x - 1) * algebraMap ℚ (v.adicCompletion ℚ) c⁻¹)) := by
    linear_combination algebraMap ℚ (v.adicCompletion ℚ) c⁻¹ * hxx
  rw [CongOne, e]
  exact neg_mem (mul_mem hx' h)

theorem val_inv_mul (u : 𝔸fˣ) (v : HeightOneSpectrum ℤ) :
    ((u⁻¹ : 𝔸fˣ) : 𝔸f) v * (u : 𝔸f) v = 1 :=
  congrArg (fun z : 𝔸f => z v) u.inv_mul

/-- The open subgroup of `u ∈ Ẑ^×` with `u ≡ 1 mod 4` at `2` and `u ≡ 1 mod 3` at `3`. -/
def congUnits : Subgroup 𝔸fˣ where
  carrier := {u | u ∈ zhatUnits ∧ CongOne placeTwo 4 ((u : 𝔸f) placeTwo) ∧
    CongOne placeThree 3 ((u : 𝔸f) placeThree)}
  mul_mem' hu hw := ⟨mul_mem hu.1 hw.1, congOne_mul (hu.1.1 _) hu.2.1 hw.2.1,
    congOne_mul (hu.1.1 _) hu.2.2 hw.2.2⟩
  one_mem' := ⟨one_mem _, congOne_one _ _, congOne_one _ _⟩
  inv_mem' {u} hu := ⟨inv_mem hu.1, congOne_inv (hu.1.2 _) (val_inv_mul u _) hu.2.1,
    congOne_inv (hu.1.2 _) (val_inv_mul u _) hu.2.2⟩

theorem continuous_evalUnit (v : HeightOneSpectrum ℤ) : Continuous fun u : 𝔸fˣ => (u : 𝔸f) v :=
  (show Continuous fun x : 𝔸f => x v from RestrictedProduct.continuous_eval v).comp
    Units.continuous_val

theorem isOpen_congUnits : IsOpen (congUnits : Set 𝔸fˣ) := by
  have hc : ∀ v c, IsOpen {u : 𝔸fˣ | CongOne v c ((u : 𝔸f) v)} := fun v c =>
    (Valued.isOpen_valuationSubring _).preimage
      (((continuous_evalUnit v).sub continuous_const).mul continuous_const)
  exact isOpen_zhatUnits.inter ((hc _ _).inter (hc _ _))

/-- `ℚ^× · U ⊆ 𝔸_f^×`, `U = congUnits`; an open, hence closed, subgroup. -/
def ratCongUnits : Subgroup 𝔸fˣ :=
  congUnits ⊔ (Units.map (algebraMap ℚ 𝔸f).toMonoidHom).range

theorem isClosed_ratCongUnits : IsClosed (ratCongUnits : Set 𝔸fˣ) :=
  Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left isOpen_congUnits)

/-- The key computation: `(-1)_2 ∉ ℚ^× U`. A `q ∈ ℚ^×` with `q (-1)_2 ∈ Ẑ^×` is `±1`; `q = 1`
fails at `2` (`-1 ≢ 1 mod 4`), `q = -1` at `3` (`-1 ≢ 1 mod 3`). -/
theorem epsTwoUnit_not_mem : epsTwoUnit ∉ ratCongUnits := by
  intro hW
  obtain ⟨u, hu, _, ⟨q, rfl⟩, e⟩ := Subgroup.mem_sup.1 hW
  set ι : ∀ v : HeightOneSpectrum ℤ, ℚ →+* v.adicCompletion ℚ :=
    fun v => algebraMap ℚ (v.adicCompletion ℚ)
  have ev : ∀ v, (u : 𝔸f) v * ι v q = epsTwo v := fun v =>
    congrArg (fun z : 𝔸fˣ => (z : 𝔸f) v) e
  have hq : ∀ v, ι v q ∈ v.adicCompletionIntegers ℚ := fun v => by
    have e' : ι v q = epsTwo v * ((u⁻¹ : 𝔸fˣ) : 𝔸f) v := by
      linear_combination ((u⁻¹ : 𝔸fˣ) : 𝔸f) v * ev v - ι v q * val_inv_mul u v
    rw [e']
    exact mul_mem (epsTwo_mem v) (hu.1.2 v)
  have hq' : ∀ v, ι v (q : ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := fun v => by
    have hqq : ι v (q : ℚ)⁻¹ * ι v q = 1 := by rw [← map_mul, inv_mul_cancel₀ q.ne_zero, map_one]
    have e' : ι v (q : ℚ)⁻¹ = (u : 𝔸f) v * epsTwo v := by
      linear_combination (u : 𝔸f) v * epsTwo v * hqq - ι v (q : ℚ)⁻¹ * epsTwo v * ev v -
        ι v (q : ℚ)⁻¹ * epsTwo_mul_self v
    rw [e']
    exact mul_mem (hu.1.1 v) (epsTwo_mem v)
  have hint : ∀ r : ℚ, (∀ v, ι v r ∈ v.adicCompletionIntegers ℚ) → r ∈ (algebraMap ℤ ℚ).range :=
    fun r hr => mem_integers_of_valuation_le_one ℚ r fun v =>
      (valued_algebraMap v r).symm.le.trans (hr v)
  obtain ⟨m, hm⟩ := hint _ hq
  obtain ⟨n, hn⟩ := hint _ hq'
  have hmn : m * n = 1 := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_one]
    change algebraMap ℤ ℚ m * algebraMap ℤ ℚ n = 1
    rw [hm, hn, mul_inv_cancel₀ q.ne_zero])
  have h2 : ι placeTwo ((2 : ℕ) : ℚ)⁻¹ = -((-1 - 1) * ι placeTwo (4 : ℚ)⁻¹) := by
    rw [show ((2 : ℕ) : ℚ)⁻¹ = 2 * (4 : ℚ)⁻¹ by norm_num, map_mul, map_ofNat]
    ring
  have h3 : ι placeThree ((3 : ℕ) : ℚ)⁻¹ = 1 + (-1 - 1) * ι placeThree (3 : ℚ)⁻¹ := by
    have h : ι placeThree 3 * ι placeThree (3 : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    rw [map_ofNat] at h
    push_cast
    linear_combination h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with rfl | rfl
  · have hq1 : (q : ℚ) = 1 := by simpa using hm.symm
    have hu2 : (u : 𝔸f) placeTwo = -1 := by
      have := ev placeTwo
      rw [hq1, map_one, mul_one, epsTwo_apply, if_pos rfl] at this
      exact this
    have hc := hu.2.1
    rw [CongOne, hu2] at hc
    exact inv_not_mem_placeOf 2 Nat.prime_two (h2 ▸ neg_mem hc)
  · have hq1 : (q : ℚ) = -1 := by simpa using hm.symm
    have hu3 : (u : 𝔸f) placeThree = -1 := by
      have := ev placeThree
      rw [hq1, map_neg, map_one, mul_neg_one, epsTwo_apply, if_neg placeThree_ne_placeTwo,
        neg_eq_iff_eq_neg] at this
      exact this
    have hc := hu.2.2
    rw [CongOne, hu3] at hc
    exact inv_not_mem_placeOf 3 Nat.prime_three (h3 ▸ add_mem (one_mem _) hc)

/-- `(x_∞, x_f) ↦ det x_f`, continuous on `GL₁(ℝ) × GL₁(𝔸_f)`. -/
def finScal : adelicPoints (glGroup ℚ) →* 𝔸fˣ :=
  scalOf.comp ((MonoidHom.snd _ _).comp (adelicPoints (glGroup ℚ)).subtype)

theorem continuous_finScal : Continuous finScal :=
  continuous_scalOf.comp (continuous_snd.comp continuous_subtype_val)

/-- The determinant `GL(ℚ ⊗ ℚ) → ℚ^×`. -/
def detQ : GeneralLinearGroup ℚ (ℚ ⊗[ℚ] ℚ) →* ℚˣ :=
  (Units.map (Matrix.detMonoidHom : Matrix _ _ ℚ →* ℚ)).comp (toMatrixGL ℚ).toMonoidHom

theorem scalOf_glMap (q : GeneralLinearGroup ℚ (ℚ ⊗[ℚ] ℚ)) :
    scalOf (glMap (Algebra.ofId ℚ 𝔸f) q) = Units.map (algebraMap ℚ 𝔸f).toMonoidHom (detQ q) := by
  refine Units.ext ?_
  simp only [scalOf, detQ, glMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, Units.coe_map, Matrix.coe_detMonoidHom]
  exact (RingHom.map_det _ _).symm

open scoped commutatorElement in
/-- `N' ⊆ finScal⁻¹(ℚ^× U)`: the generators of `N'` lie in this closed subgroup. -/
theorem componentKernel_le :
    componentKernel (glGroup ℚ) trivSub ≤ ratCongUnits.comap finScal := by
  have hX : (((glGroup ℚ).points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸f))) ⊔
      ((Subgroup.connectedComponentOfOne (realPoints (glGroup ℚ))).map
        (realPoints (glGroup ℚ)).subtype).prod ⊥ ⊔
      (⊥ : Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))).prod
        (ComplementaryLemmas.AlgebraicSubgroup.simplyConnectedPoints trivSub 𝔸f)) ≤
      ratCongUnits.comap (scalOf.comp (MonoidHom.snd _ _)) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [Subgroup.map_le_iff_le_comap]
      intro q _
      rw [Subgroup.mem_comap, Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.prod_apply,
        MonoidHom.coe_snd, scalOf_glMap]
      exact Subgroup.mem_sup_right ⟨_, rfl⟩
    · intro x hx
      change scalOf x.2 ∈ ratCongUnits
      rw [Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hx).2, map_one]
      exact one_mem _
    · intro x hx
      change scalOf x.2 ∈ ratCongUnits
      rw [(mem_one_iff 𝔸f x.2).1 (Subgroup.map_subtype_le _ (Subgroup.mem_prod.1 hx).2), map_one]
      exact one_mem _
  refine Subgroup.topologicalClosure_minimal _ (sup_le (fun p hp => hX
    (Subgroup.mem_subgroupOf.1 hp)) (Subgroup.commutator_le.2 fun a _ b _ => ?_))
    (isClosed_ratCongUnits.preimage continuous_finScal)
  change finScal ⁅a, b⁆ ∈ ratCongUnits
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
  exact one_mem _

/-- The class of `(1, (-1)_2)` in `π(GL₁) = ℚ^×\𝔸^×/ℝ_{>0}` is not in `π₀(K_∞) = ℝ^×`: `λ_M(σ)`
of the twisted `GL₁` model is non-trivial, `[(-1)_2] ≠ 1` in `π(GL₁)/π₀(K_∞) ≅ Ẑ^×/{±1}`.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem ofFinite_epsTwoGL_not_mem :
    ComponentGroup.ofFinite trivSub trivSub_derived epsTwoGL ∉
      levelComponentSubgroup hGm trivSub trivSub_derived ⊥ := by
  rintro ⟨p, hp, e⟩
  have hp2 : (p : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ) × GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)).2 = 1 :=
    Subgroup.mem_bot.1 (Subgroup.mem_prod.1 (Subgroup.mem_subgroupOf.1 hp)).2
  have hk := componentKernel_le ((QuotientGroup.eq (s := componentKernel (glGroup ℚ) trivSub)).1 e)
  apply epsTwoUnit_not_mem
  rw [Subgroup.mem_comap, map_mul, map_inv] at hk
  change (scalOf (p : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ) × GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)).2)⁻¹ *
    scalOf (scal 𝔸f epsTwoUnit) ∈ ratCongUnits at hk
  rwa [hp2, map_one, inv_one, one_mul, scalOf_scal] at hk

/-- `[(-1)_2] ≠ 1` in `π(GL₁)/π₀(K_∞)`, the target of `λ_M`.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
theorem epsTwoClass_ne_one :
    (ComponentGroup.ofFinite trivSub trivSub_derived epsTwoGL :
      _ ⧸ levelComponentSubgroup hGm trivSub trivSub_derived ⊥) ≠ 1 :=
  fun h => ofFinite_epsTwoGL_not_mem ((QuotientGroup.eq_one_iff _).1 h)

end EpsTwo

end ShimuraDatum.Sanity.Gm
