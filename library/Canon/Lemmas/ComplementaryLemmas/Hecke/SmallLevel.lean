import Canon.Lemmas.SingularCohomology.Simplex
import Canon.NumberTheory.Automorphic.LocallySymmetric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Singular simplices of `X_K` for a small level

Let `D = GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞`.  An open level `K` is small if `GL_n(F)` acts on
`D × GL_n(𝔸_{F,f})/K` freely and properly discontinuously.  Then this space is a covering of `X_K`,
and a singular simplex of `X_K` is given by one of `D` and an element of `GL_n(𝔸_{F,f})`.
-/

open CategoryTheory Opposite AlgebraicTopology NumberField IsDedekindDomain Topology

noncomputable section

namespace ComplementaryLemmas.LocallySymmetricSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  (K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))

/-- The symmetric space `D = GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞`. -/
abbrev SymmetricSpace : Type :=
  GL (Fin n) (InfiniteAdeleRing F) ⧸ glArchimedeanLevel F n Kinf

/-- A level `K` is small if each point of `D × GL_n(𝔸_{F,f})/K` has a neighbourhood that is disjoint
from its translates by the elements `γ ≠ 1` of `GL_n(F)`. -/
def IsSmallLevel : Prop :=
  ∀ (a : GL (Fin n) (InfiniteAdeleRing F)) (b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)), ∃ U ∈ 𝓝 a,
    ∀ γ : GL (Fin n) F, b⁻¹ * (glDiagonal F n γ).2 * b ∈ K → ∀ u ∈ U, ∀ v ∈ U,
      u⁻¹ * (glDiagonal F n γ).1 * v ∈ glArchimedeanLevel F n Kinf → γ = 1

/-- The action of `GL_n(F)` on `D`. -/
local instance actionInf : MulAction (GL (Fin n) F) (SymmetricSpace Kinf) :=
  MulAction.compHom _ ((MonoidHom.fst _ _).comp (glDiagonal F n))

/-- The action of `GL_n(F)` on `GL_n(𝔸_{F,f})/K`. -/
local instance actionFin : MulAction (GL (Fin n) F) (GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ⧸ K) :=
  MulAction.compHom _ ((MonoidHom.snd _ _).comp (glDiagonal F n))

/-- The projection `D × GL_n(𝔸_{F,f})/K → X_K`. -/
def proj (p : SymmetricSpace Kinf × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ⧸ K) :
    NumberField.LocallySymmetricSpace Kinf K :=
  Quotient.map₂ (fun a b => (a, b)) (fun a a' ha b b' hb => DoubleCoset.rel_iff.2
    ⟨1, one_mem _, (a⁻¹ * a', b⁻¹ * b'), Subgroup.mem_prod.2
      ⟨QuotientGroup.leftRel_apply.1 ha, QuotientGroup.leftRel_apply.1 hb⟩, by simp⟩) p.1 p.2

variable {Kinf K}

/-- Two points have the same image in `X_K` when they lie in one orbit of `GL_n(F)`. -/
theorem proj_eq_iff (p q : SymmetricSpace Kinf × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ⧸ K) :
    proj Kinf K p = proj Kinf K q ↔ p ∈ MulAction.orbit (GL (Fin n) F) q := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  induction p₁ using QuotientGroup.induction_on with | H a => ?_
  induction p₂ using QuotientGroup.induction_on with | H b => ?_
  induction q₁ using QuotientGroup.induction_on with | H a' => ?_
  induction q₂ using QuotientGroup.induction_on with | H b' => ?_
  refine Quotient.eq.trans (DoubleCoset.rel_iff.trans ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨γ, rfl⟩, y, hy, e⟩
    have e₁ : a' = (glDiagonal F n γ).1 * a * y.1 := congrArg Prod.fst e
    have e₂ : b' = (glDiagonal F n γ).2 * b * y.2 := congrArg Prod.snd e
    have h₁ : ((glDiagonal F n γ⁻¹).1 * a' : GL (Fin n) (InfiniteAdeleRing F))⁻¹ * a = y.1⁻¹ := by
      rw [e₁, map_inv, Prod.fst_inv]
      group
    have h₂ : ((glDiagonal F n γ⁻¹).2 * b' : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))⁻¹ * b =
        y.2⁻¹ := by
      rw [e₂, map_inv, Prod.snd_inv]
      group
    exact ⟨γ⁻¹, Prod.ext (QuotientGroup.eq.2 (h₁ ▸ inv_mem (Subgroup.mem_prod.1 hy).1))
      (QuotientGroup.eq.2 (h₂ ▸ inv_mem (Subgroup.mem_prod.1 hy).2))⟩
  · rintro ⟨γ, e⟩
    have e₁ : ((glDiagonal F n γ).1 * a')⁻¹ * a ∈ glArchimedeanLevel F n Kinf :=
      QuotientGroup.eq.1 (congrArg Prod.fst e)
    have e₂ : ((glDiagonal F n γ).2 * b')⁻¹ * b ∈ K := QuotientGroup.eq.1 (congrArg Prod.snd e)
    refine ⟨glDiagonal F n γ⁻¹, ⟨_, rfl⟩, (_, _), Subgroup.mem_prod.2 ⟨inv_mem e₁, inv_mem e₂⟩, ?_⟩
    rw [map_inv]
    ext1 <;> simp [mul_assoc]

variable (Kinf K) in
/-- The projection `D × GL_n(𝔸_{F,f})/K → X_K` is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap (proj Kinf K) := by
  have h₁ : IsOpenQuotientMap (Prod.map (QuotientGroup.mk (s := glArchimedeanLevel F n Kinf))
      (QuotientGroup.mk (s := K))) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  have h₂ : IsQuotientMap (proj Kinf K ∘ Prod.map
      (QuotientGroup.mk (s := glArchimedeanLevel F n Kinf)) (QuotientGroup.mk (s := K))) :=
    isQuotientMap_quotient_mk'
  exact h₂.of_comp h₁.continuous (h₁.isQuotientMap.continuous_iff.2 h₂.continuous)

variable (hK : IsOpen (K : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))) (h : IsSmallLevel Kinf K)

include hK h in
/-- For a small level, `D × GL_n(𝔸_{F,f})/K` is a covering of `X_K` with the group `GL_n(F)`. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj Kinf K) (GL (Fin n) F) where
  __ := isQuotientMap_proj Kinf K
  continuous_const_smul γ :=
    ((continuous_const_smul (glDiagonal F n γ).1).comp continuous_fst).prodMk
      ((continuous_const_smul (glDiagonal F n γ).2).comp continuous_snd)
  apply_eq_iff_mem_orbit := proj_eq_iff _ _
  disjoint := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    obtain ⟨U, hU, h⟩ := h a b
    have := QuotientGroup.discreteTopology hK
    refine ⟨(QuotientGroup.mk '' U) ×ˢ {(b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ⧸ K)},
      prod_mem_nhds (QuotientGroup.isOpenMap_coe.image_mem_nhds hU)
        (mem_nhds_discrete.2 (Set.mem_singleton _)), fun γ => ?_⟩
    rintro ⟨_, ⟨⟨_, _⟩, ⟨⟨u, hu, rfl⟩, rfl⟩, rfl⟩, ⟨v, hv, hv'⟩, hb⟩
    have h₁ : v⁻¹ * ((glDiagonal F n γ).1 * u) ∈ glArchimedeanLevel F n Kinf :=
      QuotientGroup.eq.1 hv'
    have h₂ : b⁻¹ * ((glDiagonal F n γ).2 * b) ∈ K :=
      QuotientGroup.eq.1 (Set.mem_singleton_iff.1 hb).symm
    exact h γ (by rwa [mul_assoc]) v hv u hu (by rwa [mul_assoc])

variable (Kinf K) in
/-- The map `D → X_K`, `d ↦ [d, x]`. -/
def slice (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    C(SymmetricSpace Kinf, NumberField.LocallySymmetricSpace Kinf K) where
  toFun d := proj Kinf K (d, x)
  continuous_toFun := (isQuotientMap_proj Kinf K).continuous.comp (by fun_prop)

variable {i : ℕ}

include hK h in
/-- For a small level a simplex of `X_K` lifts to `D`, with a given lift of one of its points. -/
theorem exists_slice_comp_eq
    (σ : C(stdSimplex ℝ (Fin (i + 1)), NumberField.LocallySymmetricSpace Kinf K))
    (t : stdSimplex ℝ (Fin (i + 1))) (d : SymmetricSpace Kinf)
    (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) (hd : slice Kinf K x d = σ t) :
    ∃ s : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf),
      s t = d ∧ (slice Kinf K x).comp s = σ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (i + 1))) :=
    (convex_stdSimplex ℝ (Fin (i + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (i + 1))) :=
    (convex_stdSimplex ℝ (Fin (i + 1))).locallyPathConnectedSpace
  have := QuotientGroup.discreteTopology hK
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ :=
    (isQuotientCoveringMap_proj hK h).isCoveringMap.existsUnique_continuousMap_lifts σ t (d, x) hd
  refine ⟨ContinuousMap.fst.comp f, congrArg Prod.fst hf0, ContinuousMap.ext fun u => ?_⟩
  have hu : (f u).2 = x := (PreconnectedSpace.constant inferInstance
    (continuous_snd.comp f.continuous) (y := t)).trans (congrArg Prod.snd hf0)
  exact (congrArg (fun c => proj Kinf K ((f u).1, c)) hu.symm).trans (congrFun hf u)

include hK h in
/-- For a small level the lift to `D` of a simplex of `X_K` is determined by one of its points. -/
theorem eq_of_slice_comp_eq {s s' : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf)}
    {x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hs : (slice Kinf K x).comp s = (slice Kinf K x).comp s') {t : stdSimplex ℝ (Fin (i + 1))}
    (ht : s t = s' t) : s = s' := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (i + 1))) :=
    (convex_stdSimplex ℝ (Fin (i + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have hx : ∀ s : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf),
      Continuous fun u => (s u, (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ⧸ K)) := fun s =>
    s.continuous.prodMk continuous_const
  have h' := (isQuotientCoveringMap_proj hK h).isCoveringMap.eq_of_comp_eq (hx s) (hx s')
    (funext fun u => DFunLike.congr_fun hs u) t (Prod.ext ht rfl)
  exact ContinuousMap.ext fun u => congrArg Prod.fst (congrFun h' u)

/-- The map `D → X_K` of `xk`, `k ∈ K`, is that of `x`. -/
theorem slice_mul_of_mem (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) {k} (hk : k ∈ K) :
    slice Kinf K (x * k) = slice Kinf K x :=
  ContinuousMap.ext fun d => congrArg (fun c => proj Kinf K (d, c))
    (QuotientGroup.eq.2 (by simpa using inv_mem hk) :
      ((x * k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) : _ ⧸ K) = x)

variable {K' : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}

/-- The right translation by `g` takes `[d, x]` to `[d, xg]`. -/
theorem translate_comp_slice {g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hg : K' ≤ K.map (MulAut.conj g).toMonoidHom) (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    (translate Kinf g hg).comp (slice Kinf K' x) = slice Kinf K (x * g) := by
  refine ContinuousMap.ext fun d => ?_
  induction d using QuotientGroup.induction_on with | H a => ?_
  exact congrArg (Quotient.mk _) (Prod.ext (mul_one a) rfl)

variable (hle : K' ≤ K)

include hle h in
/-- A subgroup of a small level is a small level. -/
theorem IsSmallLevel.mono : IsSmallLevel Kinf K' := fun a b =>
  let ⟨U, hU, h⟩ := h a b
  ⟨U, hU, fun γ hγ => h γ (hle hγ)⟩

include hle h in
/-- Let `K' ≤ K` be levels, `K` small, and `k, k' ∈ K`. If `[d, xk] = [d, xk']` in `X_{K'}`, then
`kK' = k'K'`. -/
theorem inv_mul_mem_of_slice_eq {d : SymmetricSpace Kinf}
    {x k k' : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ K) (hk' : k' ∈ K)
    (e : slice Kinf K' (x * k) d = slice Kinf K' (x * k') d) : k'⁻¹ * k ∈ K' := by
  obtain ⟨γ, hγ⟩ := (proj_eq_iff _ _).1 e
  induction d using QuotientGroup.induction_on with | H a => ?_
  have e₁ : ((glDiagonal F n γ).1 * a)⁻¹ * a ∈ glArchimedeanLevel F n Kinf :=
    QuotientGroup.eq.1 (congrArg Prod.fst hγ)
  have e₂ : ((glDiagonal F n γ).2 * (x * k'))⁻¹ * (x * k) ∈ K' :=
    QuotientGroup.eq.1 (congrArg Prod.snd hγ)
  obtain ⟨U, hU, h⟩ := h a x
  have hγ1 : γ = 1 := by
    refine h γ ?_ a (mem_of_mem_nhds hU) a (mem_of_mem_nhds hU) ?_
    · have := K.mul_mem (K.mul_mem hk (K.inv_mem (hle e₂))) (K.inv_mem hk')
      convert this using 1
      group
    · convert inv_mem e₁ using 1
      group
  subst hγ1
  convert e₂ using 1
  rw [map_one, Prod.snd_one]
  group

include hle hK h in
/-- Let `K' ≤ K` be open levels, `K` small. The lifts to `X_{K'}` of the simplex `[s, x]` of `X_K`
are the simplices `[s, xk]` with `k ∈ K`. -/
theorem exists_eq_slice_mul_comp (hK' : IsOpen (K' : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))))
    (h₁ : K' ≤ K.map (MulAut.conj 1).toMonoidHom)
    {τ : C(stdSimplex ℝ (Fin (i + 1)), NumberField.LocallySymmetricSpace Kinf K')}
    {s : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf)}
    {x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (e : (translate Kinf 1 h₁).comp τ = (slice Kinf K x).comp s) :
    ∃ k ∈ K, τ = (slice Kinf K' (x * k)).comp s := by
  let t : stdSimplex ℝ (Fin (i + 1)) := ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨k, hk, ht⟩ : ∃ k ∈ K, slice Kinf K' (x * k) (s t) = τ t := by
    have et : translate Kinf 1 h₁ (τ t) = slice Kinf K x (s t) := DFunLike.congr_fun e t
    generalize τ t = p at et
    generalize s t = d at et
    induction d using QuotientGroup.induction_on with | H a => ?_
    induction p using Quotient.inductionOn with | h p => ?_
    obtain ⟨γ, hγ, y, hy, e'⟩ := DoubleCoset.rel_iff.1 (Quotient.exact et)
    have e₁ : a = γ.1 * (p.1 * 1) * y.1 := congrArg Prod.fst e'
    have e₂ : x = γ.2 * (p.2 * 1) * y.2 := congrArg Prod.snd e'
    refine ⟨y.2⁻¹, inv_mem (Subgroup.mem_prod.1 hy).2, (Quotient.sound (DoubleCoset.rel_iff.2
      ⟨γ, hγ, (y.1, 1), Subgroup.mem_prod.2 ⟨(Subgroup.mem_prod.1 hy).1, one_mem _⟩, ?_⟩)).symm⟩
    ext1
    · simpa using e₁
    · simp [e₂]
  obtain ⟨s', hs', hs⟩ := exists_slice_comp_eq hK' (h.mono hle) τ t (s t) (x * k) ht
  refine ⟨k, hk, ?_⟩
  rw [← hs]
  refine congrArg _ (eq_of_slice_comp_eq hK h (x := x) ?_ hs')
  rw [← e, ← hs, ← ContinuousMap.comp_assoc, translate_comp_slice, mul_one, slice_mul_of_mem x hk]

end ComplementaryLemmas.LocallySymmetricSpace
