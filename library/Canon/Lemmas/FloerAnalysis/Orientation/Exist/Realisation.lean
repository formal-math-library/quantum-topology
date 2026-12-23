/-
Operators on spaces of sections realised by Fredholm operators of Banach spaces: framings, their
stability and the existence of transported signs.
-/
import Canon.InstantonFloer.Framing
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Framings of operators with a Banach realisation

Let `U0` and `T0` be spaces of good sections, `W` and `E` Banach spaces in which they lie, `T0`
densely, and let the forms in `Q0` be bounded on `W`.  If a map `D` of good sections is the
restriction of a Fredholm operator `L : W → E` all of whose solutions with good right-hand side
are good, then a border is a framing of `D` exactly when the bordered extension of `L` is
bijective.  So framings exist, persist under norm small changes of `L`, have continuous inverses,
and every norm continuous path of such operators transports orientations.

## Main definitions

* `FloerAnalysis.Orientation.Realisation`: Banach spaces for good sections.
* `FloerAnalysis.Orientation.Realisation.Realises`: an operator of Banach spaces realises a map.

## Main results

* `FloerAnalysis.Orientation.Realisation.exists_framing`: a realised Fredholm map has a framing.
* `FloerAnalysis.Orientation.Realisation.eventually_isFraming`: framings persist.
* `FloerAnalysis.Orientation.Realisation.continuousOn_solve`: their inverses are continuous.
* `FloerAnalysis.Orientation.Realisation.exists_transportSign`: transported signs exist.
-/

open Set Filter Topology SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- Banach spaces `W`, `E` in which the good unknowns `U0` and right-hand sides `T0` lie, the
latter densely, so that the forms in `Q0` are bounded and separate the unknowns. -/
structure Realisation (U0 : Submodule ℝ U) (T0 : Submodule ℝ T) (Q0 : Set (U → ℝ))
    (W E : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The inclusion of the good unknowns. -/
  emb : U0 →ₗ[ℝ] W
  /-- The inclusion of the good right-hand sides. -/
  tgt : T0 →ₗ[ℝ] E
  emb_injective : Function.Injective emb
  tgt_injective : Function.Injective tgt
  denseRange_tgt : DenseRange tgt
  exists_form : ∀ q ∈ Q0, ∃ ℓ : W →L[ℝ] ℝ, ∀ u : U0, q u = ℓ (emb u)
  forms_separate : ∀ u : U0, (∀ q ∈ Q0, q u = 0) → u = 0

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The operator `L` realises the map `D`: it agrees with it on good unknowns, and its solutions
with good right-hand side are good. -/
structure Realisation.Realises (R : Realisation U0 T0 Q0 W E) (D : U → T) (L : W →L[ℝ] E) :
    Prop where
  isLinearMap : IsLinearMap ℝ fun u : U0 => D u
  mapsTo : ∀ u : U0, D u ∈ T0
  comm : ∀ u : U0, L (R.emb u) = R.tgt ⟨D u, mapsTo u⟩
  regular : ∀ (w : W) (f : T0), L w = R.tgt f → w ∈ LinearMap.range R.emb

/-- The bordered extension `(w, p) ↦ (L w + ∑ pⱼ eⱼ, ℓ w + M p)`. -/
def bordered (L : W →L[ℝ] E) {m n : ℕ} (e : Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ) :=
  (L.comp (ContinuousLinearMap.fst ℝ W (Fin m → ℝ)) +
      ∑ j, ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ W (Fin m → ℝ))).smulRight (e j)).prod
    ((ContinuousLinearMap.pi ℓ).comp (ContinuousLinearMap.fst ℝ W (Fin m → ℝ)) +
      (LinearMap.toContinuousLinearMap M.mulVecLin).comp
        (ContinuousLinearMap.snd ℝ W (Fin m → ℝ)))

/-- The value of the bordered extension. -/
theorem bordered_apply (L : W →L[ℝ] E) {m n : ℕ} (e : Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (x : W × (Fin m → ℝ)) :
    bordered L e ℓ M x = (L x.1 + ∑ j, x.2 j • e j, (fun i => ℓ i x.1) + M.mulVec x.2) := by
  simp [bordered]

/-- The bordered extension depends continuously on the operator. -/
theorem continuous_bordered {m n : ℕ} (e : Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun L : W →L[ℝ] E => bordered L e ℓ M := by
  have h1 : Continuous fun L : W →L[ℝ] E => L.comp (ContinuousLinearMap.fst ℝ W (Fin m → ℝ)) :=
    ((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W E).flip
      (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous
  exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    ((h1.add continuous_const).prodMk continuous_const))

/-- A bordered extension of a Fredholm operator is Fredholm. -/
theorem isFredholm_bordered [CompleteSpace W] [CompleteSpace E] {L : W →L[ℝ] E}
    (hL : IsFredholm L) {m n : ℕ} (e : Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : IsFredholm (bordered L e ℓ M) := by
  obtain ⟨v, hv, hv'⟩ := hL.exists_isQuasiInverse
  open LinearMap.FiniteRangeSetoid in
  refine IsFredholm.of_isQuasiInverse
    (v := (v.comp (ContinuousLinearMap.fst ℝ E (Fin n → ℝ))).prod
      (0 : E × (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))) ⟨?_, ?_⟩
  · rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hv ⊢
    let A : W × (Fin m → ℝ) →ₗ[ℝ] W × (Fin m → ℝ) :=
      (LinearMap.inl ℝ W (Fin m → ℝ)) ∘ₗ
          ((v.toLinearMap ∘ₗ L.toLinearMap - LinearMap.id) ∘ₗ LinearMap.fst ℝ W (Fin m → ℝ)) +
        ((LinearMap.inl ℝ W (Fin m → ℝ) ∘ₗ v.toLinearMap ∘ₗ
          (Fintype.linearCombination ℝ e)) - LinearMap.inr ℝ W (Fin m → ℝ)) ∘ₗ
            LinearMap.snd ℝ W (Fin m → ℝ)
    have hA : A.HasFiniteRange :=
      ((hv.comp_right _).comp_left _).add (LinearMap.HasFiniteRange.of_finite_dom.comp_right _)
    suffices h : ((v.comp (ContinuousLinearMap.fst ℝ E (Fin n → ℝ))).prod
        (0 : E × (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))).toLinearMap ∘ₗ (bordered L e ℓ M).toLinearMap -
          LinearMap.id = A from h ▸ hA
    refine LinearMap.ext fun x => ?_
    simp [A, bordered_apply, Fintype.linearCombination_apply, Prod.ext_iff, map_sum, map_add,
      sub_eq_add_neg]
    abel
  · rw [LinearMap.IsRightQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hv' ⊢
    let A : E × (Fin n → ℝ) →ₗ[ℝ] E × (Fin n → ℝ) :=
      (LinearMap.inl ℝ E (Fin n → ℝ)) ∘ₗ
          ((L.toLinearMap ∘ₗ v.toLinearMap - LinearMap.id) ∘ₗ LinearMap.fst ℝ E (Fin n → ℝ)) +
        LinearMap.inr ℝ E (Fin n → ℝ) ∘ₗ
          ((LinearMap.pi fun i => (ℓ i).toLinearMap) ∘ₗ v.toLinearMap ∘ₗ
              LinearMap.fst ℝ E (Fin n → ℝ) - LinearMap.snd ℝ E (Fin n → ℝ))
    have hA : A.HasFiniteRange :=
      ((hv'.comp_right _).comp_left _).add
        (LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _)
    suffices h : (bordered L e ℓ M).toLinearMap ∘ₗ
        ((v.comp (ContinuousLinearMap.fst ℝ E (Fin n → ℝ))).prod
          (0 : E × (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))).toLinearMap -
          LinearMap.id = A from h ▸ hA
    refine LinearMap.ext fun x => ?_
    simp [A, bordered_apply, Prod.ext_iff, funext_iff]

namespace Realisation

variable (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E}

/-- A border whose vectors are good and whose functions are bounded forms is a framing exactly
when the bordered extension of the realisation is bijective. -/
theorem isFraming_iff [CompleteSpace W] [CompleteSpace E] (hR : R.Realises D L)
    (hL : IsFredholm L) (b : Border U T) (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) (ℓ : Fin b.n → W →L[ℝ] ℝ)
    (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) :
    b.IsFraming D U0 T0 Q0 ↔
      Function.Bijective (bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M) := by
  set e : Fin b.m → E := fun j => R.tgt ⟨b.ψ j, hψ j⟩ with he
  have hsum : ∀ p : Fin b.m → ℝ, ∀ h, R.tgt ⟨∑ j, p j • b.ψ j, h⟩ = ∑ j, p j • e j := by
    intro p h
    rw [show (⟨∑ j, p j • b.ψ j, h⟩ : T0) = ∑ j, p j • (⟨b.ψ j, hψ j⟩ : T0) from
      Subtype.ext (by simp)]
    simp [he, map_sum, ← map_smul]
  have hmem : ∀ p : Fin b.m → ℝ, ∑ j, p j • b.ψ j ∈ T0 := fun p =>
    T0.sum_mem fun j _ => T0.smul_mem _ (hψ j)
  have hBu : ∀ (u : U0) (p : Fin b.m → ℝ), bordered L e ℓ b.M (R.emb u, p) =
      (R.tgt ⟨D u + ∑ j, p j • b.ψ j, T0.add_mem (hR.mapsTo u) (hmem p)⟩,
        b.Q u + b.M.mulVec p) := by
    intro u p
    rw [bordered_apply, hR.comm, ← hsum p (hmem p), ← map_add]
    exact Prod.ext rfl (funext fun i => by simp [hℓ])
  -- a solution in `W` with good right-hand side is good
  have hreg : ∀ (x : W × (Fin b.m → ℝ)) (f : T0) (y : Fin b.n → ℝ),
      bordered L e ℓ b.M x = (R.tgt f, y) → ∃ u : U0, R.emb u = x.1 ∧
        Border.extend D b.ψ b.Q b.M ((u : U), x.2) = ((f : T), y) := by
    intro x f y hx
    have h1 := congrArg Prod.fst hx
    rw [bordered_apply] at h1
    obtain ⟨u, hu⟩ := hR.regular x.1 (f - ⟨_, hmem x.2⟩) (by
      rw [map_sub, hsum, eq_sub_iff_add_eq]; exact h1)
    refine ⟨u, hu, ?_⟩
    rw [show x = (R.emb u, x.2) from Prod.ext hu.symm rfl, hBu] at hx
    obtain ⟨h3, h4⟩ := Prod.mk.inj hx
    exact Prod.ext (congrArg Subtype.val (R.tgt_injective h3)) h4
  constructor
  · intro hb
    set B := bordered L e ℓ b.M with hB
    have hinj : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨u, hu, hux⟩ := hreg x 0 0 (by rw [hx, map_zero]; rfl)
      obtain ⟨z, -, hz⟩ := hb.2.2.2.2 0 T0.zero_mem 0
      have h0 : Border.extend D b.ψ b.Q b.M ((0 : U), (0 : Fin b.m → ℝ)) =
          ((0 : T), (0 : Fin b.n → ℝ)) := by
        have hD0 : D 0 = 0 := hR.isLinearMap.map_zero
        have hQ0 : b.Q 0 = 0 := funext fun i => by
          simpa using hℓ i 0
        simp [Border.extend, hD0, hQ0]
      have e1 := (hz ((u : U), x.2) ⟨u.2, hux⟩).trans (hz (0, 0) ⟨U0.zero_mem, h0⟩).symm
      obtain rfl : u = 0 := Subtype.ext (congrArg Prod.fst e1)
      exact Prod.ext (by rw [← hu, map_zero]; rfl) (congrArg Prod.snd e1 :)
    refine ⟨hinj, fun z => ?_⟩
    have hcl : IsClosed (Set.range B) := by
      have := (isFredholm_bordered hL e ℓ b.M).isClosed_range
      simpa [hB, LinearMap.coe_range] using this
    have hdense : DenseRange fun a : T0 × (Fin b.n → ℝ) => (R.tgt a.1, a.2) :=
      R.denseRange_tgt.prodMap (Function.surjective_id.denseRange)
    have hsub : Set.range (fun a : T0 × (Fin b.n → ℝ) => (R.tgt a.1, a.2)) ⊆ Set.range B := by
      rintro - ⟨⟨f, y⟩, rfl⟩
      obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hb.2.2.2.2 f f.2 y
      refine ⟨(R.emb ⟨u, hu⟩, p), ?_⟩
      rw [hB, hBu]
      exact Prod.ext (congrArg R.tgt (Subtype.ext (congrArg Prod.fst hx :)))
        (congrArg Prod.snd hx :)
    exact (hcl.closure_subset_iff.2 hsub) (hdense z)
  · intro hbij
    refine ⟨hψ, hQ, fun u hu v hv => funext fun i => ?_, fun c u hu => funext fun i => ?_,
      fun f hf y => ?_⟩
    · have := hℓ i (⟨u, hu⟩ + ⟨v, hv⟩)
      simp only [map_add, ← hℓ] at this
      exact this
    · have := hℓ i (c • ⟨u, hu⟩)
      simp only [map_smul, ← hℓ] at this
      exact this
    obtain ⟨x, hx⟩ := hbij.2 (R.tgt ⟨f, hf⟩, y)
    obtain ⟨u, hu, hux⟩ := hreg x ⟨f, hf⟩ y hx
    refine ⟨((u : U), x.2), ⟨u.2, hux⟩, ?_⟩
    rintro ⟨u', p'⟩ ⟨hu', hux'⟩
    have : bordered L e ℓ b.M (R.emb ⟨u', hu'⟩, p') = bordered L e ℓ b.M x := by
      rw [hBu, hx]
      exact Prod.ext (congrArg R.tgt (Subtype.ext (congrArg Prod.fst hux' :)))
        (congrArg Prod.snd hux' :)
    have h2 := hbij.1 this
    rw [show x = (R.emb u, x.2) from Prod.ext hu.symm rfl] at h2
    exact Prod.ext (congrArg Subtype.val (R.emb_injective (congrArg Prod.fst h2 :)))
      (congrArg Prod.snd h2 :)

/-- The bounded forms of a border on good unknowns. -/
theorem exists_borderForms {b : Border U T} (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) :
    ∃ ℓ : Fin b.n → W →L[ℝ] ℝ, ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u) :=
  ⟨fun i => (R.exists_form _ (hQ i)).choose, fun i => (R.exists_form _ (hQ i)).choose_spec⟩

/-- A realised Fredholm map has a framing. -/
theorem exists_framing [CompleteSpace W] [CompleteSpace E] (hR : R.Realises D L)
    (hL : IsFredholm L) : ∃ b : Border U T, b.IsFraming D U0 T0 Q0 := by
  -- good vectors that span a complement of the range
  have hfin : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  have hspan : LinearMap.range (L.range.mkQ ∘ₗ R.tgt) = ⊤ := by
    have hd : DenseRange (L.range.mkQ ∘ₗ R.tgt) :=
      (Submodule.Quotient.mk_surjective L.range).denseRange.comp R.denseRange_tgt
        continuous_quot_mk
    have hc := (LinearMap.range (L.range.mkQ ∘ₗ R.tgt)).closed_of_finiteDimensional
    exact eq_top_iff.2 fun z _ => (hc.closure_subset_iff.2 le_rfl) (by
      simpa [LinearMap.coe_range] using hd z)
  let β := Module.finBasis ℝ (E ⧸ L.range)
  have hψ0 : ∀ j, ∃ f : T0, L.range.mkQ (R.tgt f) = β j := fun j =>
    LinearMap.range_eq_top.1 hspan (β j)
  choose f hf using hψ0
  -- forms that separate the kernel
  have hkfin : FiniteDimensional ℝ L.ker := hL.finite_ker
  let S : Set (Module.Dual ℝ L.ker) := {φ | ∃ q ∈ Q0, ∃ ℓ : W →L[ℝ] ℝ,
    (∀ u : U0, q u = ℓ (R.emb u)) ∧ φ = ℓ.toLinearMap ∘ₗ L.ker.subtype}
  have hS : Submodule.span ℝ S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ S)]
    suffices h : (Submodule.span ℝ S).dualCoannihilator = ⊥ by simp [h]
    rw [Submodule.eq_bot_iff]
    intro k hk
    rw [Submodule.mem_dualCoannihilator] at hk
    obtain ⟨u, hu⟩ := hR.regular (k : W) 0 (by rw [map_zero]; exact k.2)
    have : u = 0 := R.forms_separate u fun q hq => by
      obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
      rw [hℓ u, hu]
      exact hk _ (Submodule.subset_span ⟨q, hq, ℓ, hℓ, rfl⟩)
    exact Subtype.ext (by rw [← hu, this, map_zero]; rfl)
  obtain ⟨s, hsS, hsspan, hsli⟩ := exists_linearIndependent ℝ S
  rw [hS] at hsspan
  let γ := Module.Basis.mk hsli (by simp [hsspan])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex γ
  let en := (Fintype.equivFin s).symm
  choose q hqQ ℓ hℓ hφ using fun i : Fin (Fintype.card s) => hsS (en i).2
  -- the border
  refine ⟨⟨_, Fintype.card s, fun j => (f j : T), fun u i => q i u, 0⟩, ?_⟩
  refine (R.isFraming_iff hR hL ⟨_, Fintype.card s, fun j => (f j : T), fun u i => q i u, 0⟩
    (fun j => (f j).2) hqQ ℓ hℓ).2 ?_
  set Φ : L.ker →ₗ[ℝ] (Fin (Fintype.card s) → ℝ) :=
    LinearMap.pi fun i => (en i).1 with hΦ
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    refine (Module.forall_dual_apply_eq_zero_iff ℝ k).1 fun φ => ?_
    have : φ ∈ Submodule.span ℝ s := hsspan ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem φ hφ =>
      have := congrFun hk (en.symm ⟨φ, hφ⟩)
      simpa [hΦ] using this
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  have hΦsurj : Function.Surjective Φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hΦinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Module.finrank_eq_card_basis γ,
      Subspace.dual_finrank_eq]
  have hmk : ∀ p : Fin (Module.finrank ℝ (E ⧸ L.range)) → ℝ,
      L.range.mkQ (∑ j, p j • R.tgt (f j)) = β.equivFun.symm p := fun p => by
    simp [map_sum, hf]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [bordered_apply] at hx
    have h1 : L x.1 + ∑ j, x.2 j • R.tgt (f j) = 0 := congrArg Prod.fst hx
    have hp : x.2 = 0 := β.equivFun.symm.map_eq_zero_iff.1 (by
      rw [← hmk, eq_neg_of_add_eq_zero_right h1, map_neg, neg_eq_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.1, rfl⟩)
    have hk : x.1 ∈ L.ker := by simpa [hp] using h1
    have : Φ ⟨x.1, hk⟩ = 0 := funext fun i => by
      rw [hΦ, LinearMap.pi_apply, hφ i]
      simpa [hp] using congrFun (congrArg Prod.snd hx :) i
    exact Prod.ext (congrArg Subtype.val (hΦinj (this.trans Φ.map_zero.symm)) :) hp
  · rintro ⟨z, y⟩
    let p := β.equivFun (L.range.mkQ z)
    obtain ⟨w, hw⟩ : z - ∑ j, p j • R.tgt (f j) ∈ L.range := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ((hmk p).trans (β.equivFun.symm_apply_apply _)).symm
    obtain ⟨k, hk⟩ := hΦsurj fun i => y i - ℓ i w
    refine ⟨(w + k, p), ?_⟩
    rw [bordered_apply]
    have hLk : L (k : W) = 0 := k.2
    have hw' : L w = z - ∑ j, p j • R.tgt (f j) := hw
    refine Prod.ext ?_ (funext fun i => ?_)
    · show L (w + (k : W)) + ∑ j, p j • R.tgt (f j) = z
      simp [map_add, hw', hLk]
    · have := congrFun hk i
      rw [hΦ, LinearMap.pi_apply, hφ i] at this
      have e : ℓ i (k : W) = y i - ℓ i w := this
      show ℓ i (w + (k : W)) + (0 : Matrix (Fin (Fintype.card s))
        (Fin (Module.finrank ℝ (E ⧸ L.range))) ℝ).mulVec p i = y i
      simp [map_add, e]

variable {P : Type*} [TopologicalSpace P] {Dp : P → U → T} {Lp : P → W →L[ℝ] E} {S : Set P}

/-- A framing of one map of a continuous family is a framing of the nearby ones. -/
theorem eventually_isFraming [CompleteSpace W] [CompleteSpace E]
    (hR : ∀ τ ∈ S, R.Realises (Dp τ) (Lp τ)) (hL : ∀ τ ∈ S, IsFredholm (Lp τ))
    (hc : ContinuousOn Lp S) {τ₀ : P} (hτ₀ : τ₀ ∈ S) {b : Border U T}
    (hb : b.IsFraming (Dp τ₀) U0 T0 Q0) :
    ∀ᶠ τ in 𝓝[S] τ₀, b.IsFraming (Dp τ) U0 T0 Q0 := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
  set e : Fin b.m → E := fun j => R.tgt ⟨b.ψ j, hb.1 j⟩
  have h0 := (R.isFraming_iff (hR _ hτ₀) (hL _ hτ₀) b hb.1 hb.2.1 ℓ hℓ).1 hb
  have hopen := (ContinuousLinearEquiv.isOpen (E := W × (Fin b.m → ℝ))
    (F := E × (Fin b.n → ℝ)) (𝕜 := ℝ)).mem_nhds
      ⟨ContinuousLinearEquiv.ofBijective (bordered (Lp τ₀) e ℓ b.M)
        (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  filter_upwards [((continuous_bordered e ℓ b.M).comp_continuousOn hc τ₀ hτ₀).eventually hopen,
    self_mem_nhdsWithin] with τ hτ hτS
  obtain ⟨u, hu⟩ := hτ
  refine (R.isFraming_iff (hR _ hτS) (hL _ hτS) b hb.1 hb.2.1 ℓ hℓ).2 ?_
  rw [show bordered (Lp τ) e ℓ b.M = _ from hu.symm]
  exact u.bijective

/-- The solution of a bordered equation depends continuously on the operator and on the
right-hand side. -/
theorem exists_continuousOn_solution [CompleteSpace W] [CompleteSpace E]
    (hR : ∀ τ ∈ S, R.Realises (Dp τ) (Lp τ)) (hL : ∀ τ ∈ S, IsFredholm (Lp τ))
    (hc : ContinuousOn Lp S) {g : Border U T}
    (hg : ∀ τ ∈ S, g.IsFraming (Dp τ) U0 T0 Q0) {f : P → T} (hf : ∀ τ ∈ S, f τ ∈ T0)
    {eF : P → E} (he : ∀ (τ) (hτ : τ ∈ S), eF τ = R.tgt ⟨f τ, hf τ hτ⟩)
    (hF : ContinuousOn eF S) {y : P → Fin g.n → ℝ} (hy : ContinuousOn y S) :
    ∃ x : P → W × (Fin g.m → ℝ), ContinuousOn x S ∧ ∀ τ ∈ S, ∃ u : U0, R.emb u = (x τ).1 ∧
      Border.solve (Dp τ) U0 g.ψ g.Q g.M (f τ, y τ) = ((u : U), (x τ).2) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨τ₁, hτ₁⟩
  · exact ⟨0, continuousOn_empty _, fun τ hτ => hτ.elim⟩
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms (hg τ₁ hτ₁).2.1
  set e : Fin g.m → E := fun j => R.tgt ⟨g.ψ j, (hg τ₁ hτ₁).1 j⟩
  set B : P → _ := fun τ => bordered (Lp τ) e ℓ g.M
  have hbij : ∀ τ ∈ S, Function.Bijective (B τ) := fun τ hτ =>
    (R.isFraming_iff (hR _ hτ) (hL _ hτ) g (hg τ₁ hτ₁).1 (hg τ₁ hτ₁).2.1 ℓ hℓ).1 (hg τ hτ)
  let x : P → W × (Fin g.m → ℝ) := fun τ => (B τ).inverse (eF τ, y τ)
  have hx : ContinuousOn x S := by
    intro τ hτ
    let u := ContinuousLinearEquiv.ofBijective (B τ) (LinearMap.ker_eq_bot.2 (hbij τ hτ).1)
      (LinearMap.range_eq_top.2 (hbij τ hτ).2)
    have hinv : ContinuousAt (ContinuousLinearMap.inverse :
        (W × (Fin g.m → ℝ) →L[ℝ] E × (Fin g.n → ℝ)) → _) (B τ) := by
      rw [← ContinuousLinearEquiv.coe_ofBijective (B τ) (LinearMap.ker_eq_bot.2 (hbij τ hτ).1)
        (LinearMap.range_eq_top.2 (hbij τ hτ).2)]
      exact (contDiffAt_map_inverse (n := 0) u).continuousAt
    exact (hinv.comp_continuousWithinAt
      ((continuous_bordered e ℓ g.M).comp_continuousOn hc τ hτ)).clm_apply
      ((hF τ hτ).prodMk (hy τ hτ))
  have hsolve : ∀ τ ∈ S, ∃ u : U0, R.emb u = (x τ).1 ∧
      Border.solve (Dp τ) U0 g.ψ g.Q g.M (f τ, y τ) = ((u : U), (x τ).2) := by
    intro τ hτ
    obtain ⟨⟨u, p⟩, hup, huniq⟩ := (hg τ hτ).2.2.2.2 (f τ) (hf τ hτ) (y τ)
    have hBu : B τ (R.emb ⟨u, hup.1⟩, p) = (eF τ, y τ) := by
      simp only [B, bordered_apply]
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [he τ hτ, (hR τ hτ).comm]
        simp only [e, ← map_smul, ← map_sum, ← map_add]
        exact congrArg R.tgt (Subtype.ext (by simpa [Border.extend] using
          (congrArg Prod.fst hup.2 :)))
      · have := congrFun (congrArg Prod.snd hup.2 :) i
        simp only [Border.extend, Pi.add_apply] at this ⊢
        rw [← hℓ i ⟨u, hup.1⟩]
        exact this
    refine ⟨⟨u, hup.1⟩, ?_⟩
    have hxe : x τ = (R.emb ⟨u, hup.1⟩, p) := by
      let v := ContinuousLinearEquiv.ofBijective (B τ) (LinearMap.ker_eq_bot.2 (hbij τ hτ).1)
        (LinearMap.range_eq_top.2 (hbij τ hτ).2)
      show (B τ).inverse (eF τ, y τ) = _
      rw [← hBu, ← ContinuousLinearEquiv.coe_ofBijective (B τ)
        (LinearMap.ker_eq_bot.2 (hbij τ hτ).1) (LinearMap.range_eq_top.2 (hbij τ hτ).2),
        ContinuousLinearMap.inverse_equiv]
      exact v.symm_apply_apply _
    rw [hxe]
    exact ⟨rfl, huniq _ (Classical.epsilon_spec (p := fun z : U × (Fin g.m → ℝ) =>
      z.1 ∈ U0 ∧ Border.extend (Dp τ) g.ψ g.Q g.M z = (f τ, y τ)) ⟨_, hup⟩)⟩
  exact ⟨x, hx, hsolve⟩

/-- The inverse of a framing depends continuously on the operator. -/
theorem continuousOn_solve [CompleteSpace W] [CompleteSpace E]
    (hR : ∀ τ ∈ S, R.Realises (Dp τ) (Lp τ)) (hL : ∀ τ ∈ S, IsFredholm (Lp τ))
    (hc : ContinuousOn Lp S) {g : Border U T}
    (hg : ∀ τ ∈ S, g.IsFraming (Dp τ) U0 T0 Q0) (f : T) (hf : f ∈ T0) (y : Fin g.n → ℝ) :
    ContinuousOn (fun τ => (Border.solve (Dp τ) U0 g.ψ g.Q g.M (f, y)).2) S ∧
      ∀ q ∈ Q0,
        ContinuousOn (fun τ => q (Border.solve (Dp τ) U0 g.ψ g.Q g.M (f, y)).1) S := by
  obtain ⟨x, hx, hsolve⟩ := R.exists_continuousOn_solution hR hL hc hg (f := fun _ => f)
    (fun _ _ => hf) (eF := fun _ => R.tgt ⟨f, hf⟩) (fun _ _ => rfl) continuousOn_const
    (y := fun _ => y) continuousOn_const
  refine ⟨hx.snd.congr fun τ hτ => ?_, fun q hq => ?_⟩
  · obtain ⟨u, -, hs⟩ := hsolve τ hτ
    rw [hs]
  · obtain ⟨lq, hlq⟩ := R.exists_form q hq
    refine (lq.continuous.comp_continuousOn hx.fst).congr fun τ hτ => ?_
    obtain ⟨u, hu, hs⟩ := hsolve τ hτ
    rw [hs]
    exact (hlq u).trans (by rw [hu]; rfl)

/-- A realised map is linear on the good unknowns, in the sense of transport. -/
theorem isLinearOn (hR : R.Realises D L) : IsLinearOn D (U0 : Set U) T0 :=
  ⟨⟨U0, rfl, hR.isLinearMap⟩, T0, rfl⟩

/-- A subdivision of the interval so fine that on each part one border frames every map. -/
theorem exists_subdivision {Dt : ℝ → U → T} {Lt : ℝ → W →L[ℝ] E} [CompleteSpace W]
    [CompleteSpace E] (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (Dt τ) (Lt τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (Lt τ)) (hc : ContinuousOn Lt (Icc 0 1)) :
    ∃ N : ℕ, ∀ i : Fin (N + 1), ∃ g : Border U T,
      ∀ τ ∈ Icc ((i : ℝ) / (N + 1)) (((i : ℝ) + 1) / (N + 1)),
        g.IsFraming (Dt τ) U0 T0 Q0 := by
  have : Nonempty (Border U T) := ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩⟩
  choose! g hg using fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => R.exists_framing (hR τ hτ) (hL τ hτ)
  choose! ε hε hball using fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => Metric.mem_nhdsWithin_iff.1
    (R.eventually_isFraming hR hL hc hτ (hg τ hτ))
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun τ : Icc (0 : ℝ) 1 => Metric.ball (τ : ℝ) (ε τ)) (fun _ => Metric.isOpen_ball)
    fun τ hτ => mem_iUnion.2 ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hε τ hτ)⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun i => ?_⟩
  have hi : (i : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast i.isLt.le⟩
  obtain ⟨⟨τ₀, hτ₀⟩, hsub⟩ := hcov _ hi
  refine ⟨g τ₀, fun τ hτ => hball τ₀ hτ₀ ⟨hsub ?_, hi.1.trans hτ.1, hτ.2.trans ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
    have : ((i : ℝ) + 1) / (N + 1) = (i : ℝ) / (N + 1) + 1 / (N + 1) := add_div _ _ _
    linarith [hτ.2]
  · rw [div_le_one (by positivity)]
    have : ((i : ℕ) + 1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact this

/-- A norm continuous path of realised Fredholm maps transports any border to any other by some
sign. -/
theorem exists_transportSign {Dt : ℝ → U → T} {Lt : ℝ → W →L[ℝ] E} [CompleteSpace W]
    [CompleteSpace E] (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (Dt τ) (Lt τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (Lt τ)) (hc : ContinuousOn Lt (Icc 0 1))
    (f₀ f₁ : Border U T) : ∃ s : ℤ, TransportSign Dt (U0 : Set U) T0 Q0 f₀ f₁ s := by
  obtain ⟨N, hN⟩ := R.exists_subdivision hR hL hc
  choose g hg using hN
  let r : Fin (N + 2) → ℝ := fun i => (i : ℝ) / (N + 1)
  have hr : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) =
      Icc ((i : ℝ) / (N + 1)) (((i : ℝ) + 1) / (N + 1)) := fun i => by simp [r]
  refine ⟨_, fun τ hτ => R.isLinearOn (hR τ hτ), N, r, g, by simp [r],
    by simp [r, div_self (show ((N : ℝ) + 1) ≠ 0 by positivity)],
    fun i j hij => div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity),
    fun i τ hτ => hg i τ (hr i ▸ hτ), fun i f hf y => ?_, rfl⟩
  have hsub : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := Icc_subset_Icc (by positivity) (by
    simp only [r, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [div_le_one (by positivity)]
    have : ((i : ℕ) + 1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact this)
  exact R.continuousOn_solve (fun τ hτ => hR τ (hsub hτ)) (fun τ hτ => hL τ (hsub hτ))
    (hc.mono hsub) (fun τ hτ => hg i τ (hr i ▸ hτ)) f hf y

end Realisation

end FloerAnalysis.Orientation
