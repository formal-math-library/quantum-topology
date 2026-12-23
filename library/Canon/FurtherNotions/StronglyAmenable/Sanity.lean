import Canon.FurtherNotions.StronglyAmenable
import Canon.Algebra.Star.TracialState.Sanity
import Canon.Lemmas.Graph.SmallNorm.Main
import Canon.Lemmas.StronglyAmenable.Factor
import Canon.Lemmas.Subfactor.JonesTowerTraceVector
import Canon.Lemmas.Subfactor.LabelGraph.Multiplicity
import Canon.Lemmas.Subfactor.PrincipalGraphConnected
import Canon.FurtherNotions.StronglyAmenable.Witnesses.LamplighterInclusion
import Canon.FurtherNotions.StronglyAmenable.Witnesses.ProductInclusion
import Canon.Published2.GNS
import Canon.Published3.Analysis.ExtremalTrace.Sanity
import Canon.Subfactor.Amenable.Sanity
import Canon.Subfactor.FactorPrincipalGraph.Sanity
import Canon.Subfactor.StronglyAmenable.Sanity
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# Tests for strongly amenable subfactors and their model algebra

The tracial states of a `*`-algebra:

* They form a convex set. The faithful ones are the faithful tracial states of
  `LinearMap.IsFaithfulTracialState`, the extreme points are the extremal traces of
  `Published3.IsExtremalTrace`, and the ones for which left multiplications are bounded are those of
  `Published2.TracialState`.
* Values: the `n × n` matrices have one, the normalised trace; those of `ℂ × ℂ` are the weighted
  means of the two coordinates; an algebra with two isometries of complementary ranges has none.

Strongly amenable subfactors by their model algebra:

* The choices are harmless: any principal graph, any Jones tower and any GNS triple may be used.
* The model algebra may be taken in the representation of the trace of the whole tower.
* Links: with amenable subfactors, and with `Subfactor.IsStronglyAmenable`, where the trace is
  extremal in place of a factor.
* Examples: a hyperfinite factor of type II₁ in itself and in the `n × n` matrices over it; a
  twisted diagonal inclusion of index `4` and infinite depth, whose first relative commutant is not
  a factor.
* Every inclusion of index `4` is amenable.
* Non-examples: an amenable inclusion of hyperfinite factors whose model algebra is not a factor; an
  inclusion of hyperfinite factors whose model algebra is a factor, and that is not amenable; a
  factor of type II₁ that is not hyperfinite, in itself; an inclusion of infinite index; the algebra
  of all operators in itself.
-/

namespace ComparisonTheorems.StronglyAmenable

namespace ModelAlgebraSanity

open Subfactor VonNeumannAlgebra MatrixAmplification GroupVonNeumann

open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace

universe u v w

/-! ### Tracial states -/

section TracialStates

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A tracial state takes conjugate values at adjoint elements. -/
theorem apply_star [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} (h : φ ∈ tracialStates A) (a : A) :
    φ (star a) = conj (φ a) :=
  LinearMap.map_star_of_forall_star_map_star_mul_self φ (fun a => by
    obtain ⟨-, him⟩ := Complex.le_def.1 (h.2.2 a)
    exact Complex.conj_eq_iff_im.2 him.symm) a

/-- **Link with faithful tracial states.** The faithful tracial states of a complex `*`-algebra are
the tracial states that vanish at no `star a * a` with `a ≠ 0`. -/
theorem isFaithfulTracialState_iff [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} :
    φ.IsFaithfulTracialState ↔ φ ∈ tracialStates A ∧ ∀ a, φ (star a * a) = 0 → a = 0 := by
  constructor
  · rintro ⟨h1, ht, -, hp⟩
    refine ⟨⟨h1, ht, fun a => ?_⟩, fun a h0 => by_contra fun ha => (hp a ha).ne' h0⟩
    obtain rfl | ha := eq_or_ne a 0
    · rw [mul_zero, map_zero]
    · exact (hp a ha).le
  · rintro ⟨h, h0⟩
    exact ⟨h.1, h.2.1, apply_star h, fun a ha => (h.2.2 a).lt_of_ne fun h' => ha (h0 a h'.symm)⟩

/-- **Link with tracial states on `L²`.** The functionals of `Published2.TracialState` are the
tracial states for which left multiplications are bounded. -/
theorem exists_tracialState_iff [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} :
    (∃ τ : Published2.TracialState A, τ.toLinearMap = φ) ↔ φ ∈ tracialStates A ∧
      ∀ a, ∃ C : ℝ, ∀ b, φ (star (a * b) * (a * b)) ≤ C * φ (star b * b) :=
  ⟨by rintro ⟨τ, rfl⟩; exact ⟨⟨τ.map_one, τ.map_mul_comm, τ.nonneg⟩, τ.bounded⟩,
    fun ⟨⟨h1, ht, hp⟩, hb⟩ => ⟨⟨⟨φ, hp, hb⟩, h1, ht⟩, rfl⟩⟩

/-- The tracial states form a convex set. -/
theorem convex_tracialStates : Convex ℝ (tracialStates A) := by
  rintro φ ⟨h1, ht, hp⟩ ψ ⟨h1', ht', hp'⟩ s t hs ht0 hst
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, h1', ← add_smul, hst,
      one_smul]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ht, ht']
    rfl
  · exact add_nonneg (smul_nonneg hs (hp x)) (smul_nonneg ht0 (hp' x))

/-- **Link with extremal traces.** The extreme points of the set of tracial states are the extremal
traces. -/
theorem mem_extremePoints_iff_isExtremalTrace [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} :
    φ ∈ (tracialStates A).extremePoints ℝ ↔ Published3.IsExtremalTrace φ :=
  (Published3.ExtremalTraceSanity.isExtremalTrace_iff_mem_extremePoints φ).symm

/-- **Value.** The algebra of `n × n` matrices has one tracial state, the normalised trace. -/
theorem tracialStates_matrix (n : ℕ) [NeZero n] :
    tracialStates (Matrix (Fin n) (Fin n) ℂ) =
      {(n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ} := by
  refine Set.Subset.antisymm (fun φ h => ?_) (Set.singleton_subset_iff.2
    (Published3.ExtremalTraceSanity.isExtremalTrace_matrix n).1)
  have h0 : ∀ i j, i ≠ j → φ (Matrix.single i j 1) = 0 := fun i j hij => by
    have := h.2.1 (Matrix.single i i 1) (Matrix.single i j 1)
    rwa [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      map_zero] at this
  have hd : ∀ i, φ (Matrix.single i i 1) = φ (Matrix.single 0 0 1) := fun i => by
    have := h.2.1 (Matrix.single i 0 1) (Matrix.single 0 i 1)
    rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at this
  have key : φ = φ (Matrix.single 0 0 1) • Matrix.traceLinearMap (Fin n) ℂ ℂ := by
    refine Matrix.ext_linearMap ℂ fun i j => LinearMap.ext_ring ?_
    by_cases hij : i = j
    · subst hij
      simp [hd i]
    · simp [h0 i j hij, Matrix.trace_single_eq_of_ne _ _ _ hij]
  have h1 : φ (Matrix.single 0 0 1) * n = 1 := by
    simpa using (LinearMap.congr_fun key 1).symm.trans h.1
  rw [Set.mem_singleton_iff, ← eq_inv_of_mul_eq_one_left h1]
  exact key

/-- **Value.** The tracial states of `ℂ × ℂ` are the weighted means of the two coordinates. -/
theorem mem_tracialStates_prod_iff (φ : ℂ × ℂ →ₗ[ℂ] ℂ) :
    φ ∈ tracialStates (ℂ × ℂ) ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      φ = (t : ℂ) • LinearMap.fst ℂ ℂ ℂ + (1 - t : ℂ) • LinearMap.snd ℂ ℂ ℂ := by
  constructor
  · intro h
    have h1 : 0 ≤ φ (1, 0) := by simpa [Prod.star_def] using h.2.2 (1, 0)
    have h2 : 0 ≤ φ (0, 1) := by simpa [Prod.star_def] using h.2.2 (0, 1)
    have h3 : φ (1, 0) + φ (0, 1) = 1 :=
      (map_add φ _ _).symm.trans ((congrArg φ (by ext <;> simp)).trans h.1)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, φ (1, 0) = t :=
      ⟨(φ (1, 0)).re, Complex.ext rfl (Complex.le_def.1 h1).2.symm⟩
    rw [ht] at h1 h3
    have h4 : φ (0, 1) = 1 - t := by linear_combination h3
    rw [h4, sub_nonneg] at h2
    exact ⟨t, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by ext <;> simp [ht, h4]⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨by simp, fun x y => by rw [mul_comm], fun x => ?_⟩
    have h2 : (0 : ℂ) ≤ 1 - t := by
      rw [sub_nonneg]
      exact_mod_cast h1
    exact add_nonneg (mul_nonneg (by exact_mod_cast h0) (star_mul_self_nonneg x.1))
      (mul_nonneg h2 (star_mul_self_nonneg x.2))

/-- **An algebra without tracial states.** If `s` and `t` are isometries of `A` whose ranges are
complementary, then `A` has no tracial state: its value at the unit would be twice itself. The
bounded operators on an infinite-dimensional Hilbert space are an example. -/
theorem tracialStates_eq_empty {s t : A} (hs : star s * s = 1) (ht : star t * t = 1)
    (hst : s * star s + t * star t = 1) : tracialStates A = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun φ h => ?_
  have h1 := congrArg φ hst
  rw [map_add, h.2.1 s, h.2.1 t, hs, ht, h.1] at h1
  norm_num at h1

end TracialStates

/-! ### The choices are harmless -/

section Choices

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The algebra that a subalgebra `U` of `V` generates in a GNS representation of a trace of `V` is
a factor exactly when the trace is extremal on `U`. -/
theorem isFactorB_comp_inclusion_iff {U V : StarSubalgebra ℂ B} (hU : U ≤ V)
    {π : V →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ω : K} (hπ : π.IsGNSTriple (tr ∘ₗ (V.subtype : V →ₗ[ℂ] B)) Ω)
    (h1 : tr 1 = 1) (htr : ∀ x ∈ V, ∀ y ∈ V, tr (x * y) = tr (y * x)) :
    (π.comp (StarSubalgebra.inclusion hU)).generatedVonNeumannAlgebra.IsFactorB ↔
      IsExtremalTraceOn tr U := by
  have hτ : ∀ x y : V, (tr ∘ₗ (V.subtype : V →ₗ[ℂ] B)) (x * y) =
      (tr ∘ₗ (V.subtype : V →ₗ[ℂ] B)) (y * x) := fun x y => htr x x.2 y y.2
  have hΩ : ∀ x : U, ⟪Ω, (π.comp (StarSubalgebra.inclusion hU)) x Ω⟫_ℂ = tr x :=
    fun x => hπ.inner_apply (StarSubalgebra.inclusion hU x)
  rw [generatedVonNeumannAlgebra_eq_bicommutant,
    isFactor_bicommutant_iff_forall_tracial _ (norm_eq_one_of_isGNSTriple hπ h1)
      (fun x y => by
        rw [hΩ, hΩ]
        exact htr x (hU x.2) y (hU y.2))
      fun m hm h0 => eq_zero_of_apply_eq_zero hπ hτ (bicommutant_le ?_ hm) h0]
  · simp only [hΩ]
    rfl
  · rintro _ ⟨a, rfl⟩
    exact mem_bicommutant_of_mem ⟨StarSubalgebra.inclusion hU a, rfl⟩

/-- In a GNS representation of the trace of a Jones tower on the union `U` of the relative
commutants, `U` generates a factor exactly when the trace is extremal on `U`. -/
theorem isFactorB_iff_isExtremalTraceOn (hT : IsJonesTower N M T e tr)
    {π : ↥(⨆ j, relativeCommutant (T 0) (T j)) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ω : K}
    (hπ : π.IsGNSTriple
      (tr ∘ₗ ((⨆ j, relativeCommutant (T 0) (T j)).subtype : _ →ₗ[ℂ] B)) Ω) :
    π.generatedVonNeumannAlgebra.IsFactorB ↔
      IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) := by
  have h := hT.isAlgebraic
  refine isFactor_iff_forall_dominated hπ h.tr_one fun x y => ?_
  obtain ⟨i, hi⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 x.2
  obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 y.2
  exact h.tr_mul_comm (max i j) _
    (h.mono_le (le_max_left i j) (Tower.mem_relativeCommutant_iff.1 hi).1) _
    (h.mono_le (le_max_right i j) (Tower.mem_relativeCommutant_iff.1 hj).1)

/-- Every inclusion of factors of type II₁ of finite index has a Jones tower whose trace has a GNS
triple on the union of the relative commutants. -/
theorem exists_isJonesTower_isGNSTriple (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (B : Type w) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr ∧
      ∃ (K : Type w) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (π : ↥(⨆ j, relativeCommutant (T 0) (T j)) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K),
        π.IsGNSTriple
          (tr ∘ₗ ((⨆ j, relativeCommutant (T 0) (T j)).subtype : _ →ₗ[ℂ] B)) Ω := by
  obtain ⟨K, _, _, _, L, e, tr, Ω, hT, hΩ, -⟩ :=
    exists_isJonesTower_cyclic_of_jonesIndex_ne_top hN hM hNM h
  exact ⟨_, _, _, _, inferInstance, _, e, tr, hT, StarAlgHom.exists_isGNSTriple_of_vector
    (⨆ j, relativeCommutant (L 0).toStarSubalgebra (L j).toStarSubalgebra).subtype Ω _
    fun b => (hΩ b).symm⟩

/-- **Any Jones tower may be used**, in an algebra of any universe: the inclusion is strongly
amenable exactly when it is amenable, its two algebras are hyperfinite, and the trace of the tower
is extremal on the union of the relative commutants. -/
theorem isStronglyAmenableSubfactor_iff_isExtremalTraceOn (hT : IsJonesTower N M T e tr) :
    IsStronglyAmenableSubfactor N M ↔ IsAmenable N M ∧ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
      IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) := by
  constructor
  · rintro ⟨hN, hM, hNM, hidx, hNf, hMf, ⟨V, Γ, hΓ, hg⟩, B₂, _, _, _, _, T₂, e₂, tr₂, hT₂, K₂, _, _,
      _, π₂, Ω₂, hπ₂, hf⟩
    exact ⟨⟨hN, hM, hNM, hidx, V, Γ, hΓ.2.2.2.2, hg⟩, hNf, hMf,
      (graphNorm_and_isExtremalTraceOn_congr hT₂ hT).2.1
        ((isFactorB_iff_isExtremalTraceOn hT₂ hπ₂).1 hf)⟩
  · rintro ⟨⟨hN, hM, hNM, hidx, V, Γ, hΓ, hg⟩, hNf, hMf, he⟩
    obtain ⟨B₂, i₁, i₂, i₃, i₄, T₂, e₂, tr₂, hT₂, K₂, i₅, i₆, i₇, π₂, Ω₂, hπ₂⟩ :=
      exists_isJonesTower_isGNSTriple hN hM hNM hidx
    exact ⟨hN, hM, hNM, hidx, hNf, hMf, ⟨V, Γ, ⟨hN, hM, hNM, hidx, hΓ⟩, hg⟩, B₂, i₁, i₂, i₃, i₄, T₂,
      e₂, tr₂, hT₂, K₂, i₅, i₆, i₇, π₂, Ω₂, hπ₂, (isFactorB_iff_isExtremalTraceOn hT₂ hπ₂).2
        ((graphNorm_and_isExtremalTraceOn_congr hT hT₂).2.1 he)⟩

/-- **Any principal graph, any Jones tower and any GNS triple may be used.** Of an inclusion of
hyperfinite algebras let `Γ` be a principal graph, `T` a Jones tower with trace `tr` and `π` a GNS
representation of `tr` on the union of the relative commutants. The inclusion is strongly amenable
exactly when `‖Γ‖² = [M : N]` and `π` generates a factor. -/
theorem isStronglyAmenableSubfactor_iff_isFactorB {V : Type*} [Small.{0} V] {Γ : PointedGraph V}
    (hΓ : N.IsPrincipalGraph M Γ) (hN : N.IsHyperfiniteB) (hM : M.IsHyperfiniteB)
    (hT : IsJonesTower N M T e tr)
    {π : ↥(⨆ j, relativeCommutant (T 0) (T j)) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ω : K}
    (hπ : π.IsGNSTriple
      (tr ∘ₗ ((⨆ j, relativeCommutant (T 0) (T j)).subtype : _ →ₗ[ℂ] B)) Ω) :
    IsStronglyAmenableSubfactor N M ↔
      Γ.graphNorm ^ 2 = jonesIndex N M ∧ π.generatedVonNeumannAlgebra.IsFactorB := by
  rw [isStronglyAmenableSubfactor_iff_isExtremalTraceOn hT, isFactorB_iff_isExtremalTraceOn hT hπ,
    AmenableSanity.isAmenable_iff_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 hΓ.2.2.2.2]
  tauto

/-- **The model algebra in the representation of the whole tower.** Let `π` be a GNS representation
of the trace of a Jones tower on the union of all algebras of the tower. There too the union of the
relative commutants generates a factor exactly when the hyperfinite and amenable inclusion is
strongly amenable. -/
theorem isStronglyAmenableSubfactor_iff_isFactorB_comp (hT : IsJonesTower N M T e tr)
    {π : ↥(⨆ j, T j) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ω : K}
    (hπ : π.IsGNSTriple (tr ∘ₗ ((⨆ j, T j).subtype : _ →ₗ[ℂ] B)) Ω)
    (hU : ⨆ j, relativeCommutant (T 0) (T j) ≤ ⨆ j, T j) :
    IsStronglyAmenableSubfactor N M ↔ IsAmenable N M ∧ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
      (π.comp (StarSubalgebra.inclusion hU)).generatedVonNeumannAlgebra.IsFactorB := by
  have h := hT.isAlgebraic
  rw [isStronglyAmenableSubfactor_iff_isExtremalTraceOn hT,
    isFactorB_comp_inclusion_iff hU hπ h.tr_one fun x hx y hy => ?_]
  obtain ⟨i, hi⟩ := h.mem_iSup_iff.1 hx
  obtain ⟨j, hj⟩ := h.mem_iSup_iff.1 hy
  exact h.tr_mul_comm (max i j) _ (h.mono_le (le_max_left i j) hi) _
    (h.mono_le (le_max_right i j) hj)

/-- A strongly amenable subfactor is an amenable inclusion of factors of type II₁ of finite index,
and its two algebras are hyperfinite. -/
theorem isAmenable_and_isHyperfiniteB (h : IsStronglyAmenableSubfactor N M) :
    IsAmenable N M ∧ N.IsHyperfiniteB ∧ M.IsHyperfiniteB := by
  obtain ⟨hN, hM, hNM, hidx, hNf, hMf, ⟨V, Γ, hΓ, hg⟩, -⟩ := h
  exact ⟨⟨hN, hM, hNM, hidx, V, Γ, hΓ.2.2.2.2, hg⟩, hNf, hMf⟩

/-- **Link with the notion by the trace.** An amenable inclusion that satisfies
`Subfactor.IsStronglyAmenable` is strongly amenable by its model algebra. -/
theorem of_isStronglyAmenable (h : Subfactor.IsStronglyAmenable N M) (ha : IsAmenable N M) :
    IsStronglyAmenableSubfactor N M := by
  obtain ⟨-, -, -, -, hN, hM, B, _, _, _, _, T, e, tr, hT, -, he⟩ := h
  exact (isStronglyAmenableSubfactor_iff_isExtremalTraceOn hT).2 ⟨ha, hN, hM, he⟩

/-- **Link with the notion by the trace.** When the graph that `Subfactor.IsStronglyAmenable` reads
off a Jones tower is a principal graph of the inclusion, the two notions of a strongly amenable
subfactor agree. -/
theorem isStronglyAmenableSubfactor_iff_isStronglyAmenable {B : Type} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hT : IsJonesTower N M T e tr) (hΓ : N.IsPrincipalGraph M (principalGraphOfTower hT)) :
    IsStronglyAmenableSubfactor N M ↔ Subfactor.IsStronglyAmenable N M := by
  rw [isStronglyAmenableSubfactor_iff_isExtremalTraceOn hT,
    StronglyAmenableSanity.isStronglyAmenable_iff_of_isJonesTower hT,
    AmenableSanity.isAmenable_iff_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 hΓ.2.2.2.2]
  tauto

end Choices

/-! ### Examples -/

section Examples

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A hyperfinite factor of type II₁ in itself is strongly amenable. -/
theorem isStronglyAmenableSubfactor_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor)
    (hMf : M.IsHyperfiniteB) : IsStronglyAmenableSubfactor M M :=
  of_isStronglyAmenable (StronglyAmenableSanity.isStronglyAmenable_self hM hMf)
    (AmenableSanity.isAmenable_self M hM)

/-- A hyperfinite factor of type II₁, sitting diagonally in the `n × n` matrices over it, is
strongly amenable. -/
theorem isStronglyAmenableSubfactor_matrixAlgebra (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor) (hM₀f : M₀.IsHyperfiniteB) :
    IsStronglyAmenableSubfactor (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) := by
  have h := StronglyAmenableSanity.isStronglyAmenable_matrixAlgebra n hM₀ hM₀f
  have hv := isIsometryFamily_summand (Fin n) H
  exact of_isStronglyAmenable h (AmenableSanity.isAmenable_of_isFiniteDepth h.1 h.2.1 h.2.2.1
    h.2.2.2.1 ⟨Fin 2, inferInstance, _, Subfactor.isPrincipalGraph_unitsCommutant
      (isMatrixUnits_unit hv) (unit_mem_matrices hv _) h.1⟩)

/-- **Index four.** Every inclusion of factors of type II₁ of index `4` is amenable: a connected
graph of norm less than `2` is finite, and for a finite principal graph the square of the norm is
the index. -/
theorem isAmenable_of_jonesIndex_eq_four {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M = 4) : IsAmenable N M := by
  have hidx : jonesIndex N M ≠ ⊤ := h.trans_ne (by norm_num)
  obtain ⟨V, Γ, hΓ⟩ := (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM hidx).1
  obtain ⟨-, hfd⟩ := sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hNM hidx hΓ
  by_cases h2 : Γ.graphNorm < 2
  · refine (hfd ⟨V, ?_, Γ, hΓ⟩).2
    obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
      -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
    obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
    rcases SmallNormGraph.finite_of_graphNorm_lt Γ
      (fun v => TensorPowerSucc.adj_eq_zero_of_isLeft_eq hΓ.2.choose_spec.1 rfl)
      (hΓ.connected hEN hEl hEr b bs hb hbs hPN hPM) h2 with
      ⟨n, -, e, -⟩ | ⟨n, -, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> exact Finite.of_equiv _ e
  · refine (AmenableSanity.isAmenable_iff_jonesIndex_le hN hM hNM hidx hΓ).2 ?_
    rw [h, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num]
    exact pow_le_pow_left' (not_lt.1 h2) 2

/-- **A strongly amenable subfactor of infinite depth.** Let `θ` be the automorphism of the
hyperfinite factor `L(S_∞)` of the finitary permutations of `ℕ` given by conjugation with the left
translation by a shift; no power of `θ` is inner. The inclusion `{diag (x, θ x)} ⊆ M_2(L(S_∞))` is
strongly amenable. -/
theorem isStronglyAmenableSubfactor_twisted :
    IsStronglyAmenableSubfactor TwistedTower.twistedSmall TwistedTower.twistedLarge := by
  obtain ⟨h, hidx⟩ := StronglyAmenableSanity.isStronglyAmenable_twisted
  exact of_isStronglyAmenable h (isAmenable_of_jonesIndex_eq_four h.1 h.2.1 h.2.2.1 hidx)

/-- Strongly amenable subfactors of infinite depth exist: one of index `4` of which no standard
invariant has finite depth. -/
theorem exists_isStronglyAmenableSubfactor_not_hasFiniteDepth :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenableSubfactor N M ∧ jonesIndex N M = 4 ∧
        ∀ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
          (G : LambdaLattice 𝔄),
          IsStandardInvariant N M G.toCommutingSquareLattice → ¬ G.HasFiniteDepth :=
  ⟨_, _, _, _, _, _, isStronglyAmenableSubfactor_twisted,
    StronglyAmenableSanity.isStronglyAmenable_twisted.2, fun _ _ _ _ _ _ hG =>
      (StronglyAmenableSanity.principalGraph_isomorphic_of_isStandardInvariant_twisted hG).1⟩

/-- That the model algebra is a factor is no property of the single relative commutants: there is a
strongly amenable subfactor in whose Jones towers `(T 0)' ∩ T 1` has a central projection other
than `0` and `1`. -/
theorem exists_isStronglyAmenableSubfactor_central_projection :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenableSubfactor N M ∧
        ∀ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
          (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
          ∃ p ∈ relativeCommutant (T 0) (T 1), IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
            ∀ x ∈ relativeCommutant (T 0) (T 1), p * x = x * p := by
  refine ⟨_, _, _, _, _, _, isStronglyAmenableSubfactor_twisted, fun B _ _ _ _ T e tr hT => ?_⟩
  have hG := StandardInvariantSanity.isStandardInvariant_torusLattice
  obtain ⟨p, hp, hpp, hp0, hp1, hpc⟩ :=
    StronglyAmenableSanity.exists_isStarProjection_mem_alg_zero_one_twisted hG
  obtain ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hT₁, φ, hφ, -, -, -⟩ := hG
  obtain ⟨ψ, hψ, -, -, -, -⟩ := hT₁.exists_starAlgEquiv_iSup_relativeCommutant hT
  have hmem : ∀ x, x ∈ LambdaLattice.torusLattice.alg 0 1 ↔
      ((φ.trans ψ) x : B) ∈ relativeCommutant (T 0) (T 1) :=
    fun x => (hφ 0 1 x).trans (hψ 0 1 (φ x)).symm
  refine ⟨(φ.trans ψ) p, (hmem p).1 hp,
    (hpp.map (φ.trans ψ).toStarAlgHom).map (StarSubalgebra.subtype _),
    fun h => hp0 ((φ.trans ψ).injective ((Subtype.ext h).trans (map_zero _).symm)),
    fun h => hp1 ((φ.trans ψ).injective ((Subtype.ext h).trans (map_one _).symm)), fun x hx => ?_⟩
  have hxU := mem_iSup_relativeCommutant_zero hx
  have h := congrArg (φ.trans ψ) (hpc _ ((hmem ((φ.trans ψ).symm ⟨x, hxU⟩)).2 (by
    rw [StarAlgEquiv.apply_symm_apply]
    exact hx)))
  rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- The square of the norm is the index: a strongly amenable subfactor of index `4` whose principal
graphs all have norm `2`. -/
theorem exists_isStronglyAmenableSubfactor_graphNorm_eq_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStronglyAmenableSubfactor N M ∧ jonesIndex N M = 4 ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ → Γ.graphNorm = 2 := by
  have hidx := StronglyAmenableSanity.isStronglyAmenable_twisted.2
  refine ⟨_, _, _, _, _, _, isStronglyAmenableSubfactor_twisted, hidx, fun V Γ hΓ => ?_⟩
  have h := AmenableSanity.IsAmenable.graphNorm_sq_eq
    (isAmenable_and_isHyperfiniteB isStronglyAmenableSubfactor_twisted).1 hΓ.2.2.2.2
  rw [hidx, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num] at h
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h

/-- A closed instance of a hyperfinite factor in itself: the von Neumann algebra of the finitary
permutations of `ℕ`. -/
theorem exists_isStronglyAmenableSubfactor_self :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H), IsStronglyAmenableSubfactor M M :=
  ⟨_, _, _, _, _, isStronglyAmenableSubfactor_self isIIOneFactor_groupVN_finitaryPerm
    isHyperfinite_groupVN_finitaryPerm⟩

end Examples

/-! ### Non-examples -/

section NonExamples

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The model algebra has to be a factor.** Some amenable inclusion of hyperfinite factors of type
II₁ is not strongly amenable. The `32` generators of the lamplighter group over `ℤ⁴` act on the
hyperfinite factor and define a diagonal inclusion of index `32²`. The group is amenable, and so is
the inclusion. But the random walk along the generators comes back to its starting point only
finitely often, so that the lamp there is at last either on or off: this gives a central projection
of the model algebra. -/
theorem exists_isAmenable_and_not_isStronglyAmenableSubfactor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsAmenable N M ∧ N.IsHyperfiniteB ∧ M.IsHyperfiniteB ∧
        ¬ IsStronglyAmenableSubfactor N M := by
  obtain ⟨H, _, _, _, N, M, ha, hN, hM, B, _, _, _, _, T, e, tr, hT, h⟩ :=
    DiagonalTower.exists_isAmenable_and_not_isExtremalTraceOn
  exact ⟨H, _, _, _, N, M, ha, hN, hM, fun h' =>
    h ((isStronglyAmenableSubfactor_iff_isExtremalTraceOn hT).1 h').2.2.2⟩

/-- **The square of the norm has to be the index.** Some inclusion of hyperfinite factors of type
II₁ has a principal graph with `‖Γ‖² < [M : N]` and a Jones tower whose model algebra is a factor,
and is not strongly amenable. A product state on `M₂ ⊗ M₂ ⊗ ⋯`, with the weights `9 / 25` and
`16 / 25` at each site, is a trace on a part of this algebra. The elements of this part at all odd
sites generate `N`, and `M` has the site `0` in addition. The index is `625 / 144`, and `‖Γ‖²` is at
most `4`, the dimension of `M₂`. -/
theorem exists_graphNorm_sq_lt_jonesIndex_and_isFactorB :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V) (B : Type) (_ : Ring B)
      (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B)
      (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (K : Type) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : ↥(⨆ j, relativeCommutant (T 0) (T j)) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K),
      N.IsPrincipalGraph M Γ ∧ Γ.graphNorm ^ 2 < jonesIndex N M ∧ N.IsHyperfiniteB ∧
        M.IsHyperfiniteB ∧ IsJonesTower N M T e tr ∧
        π.IsGNSTriple
          (tr ∘ₗ ((⨆ j, relativeCommutant (T 0) (T j)).subtype : _ →ₗ[ℂ] B)) Ω ∧
        π.generatedVonNeumannAlgebra.IsFactorB ∧ ¬ IsStronglyAmenableSubfactor N M := by
  obtain ⟨H, _, _, _, N, M, ha, hNf, hMf, B₁, _, _, _, _, T₁, e₁, tr₁, hT₁, h⟩ :=
    ProductState.exists_not_isAmenable_and_isExtremalTraceOn
  have hN := hT₁.isIIOneFactor_fst
  have hM := hT₁.isIIOneFactor_snd
  have hidx := hT₁.index_ne_top
  obtain ⟨V, Γ, hΓ⟩ := (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hT₁.le hidx).1
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hT, K, i₅, i₆, i₇, π, Ω, hπ⟩ :=
    exists_isJonesTower_isGNSTriple hN hM hT₁.le hidx
  refine ⟨H, _, _, _, N, M, V, Γ, B, i₁, i₂, i₃, i₄, T, e, tr, K, i₅, i₆, i₇, π, Ω,
    ⟨hN, hM, hT₁.le, hidx, hΓ⟩, lt_of_not_ge fun h' => ha ?_, hNf, hMf, hT, hπ, ?_,
    fun h' => ha (isAmenable_and_isHyperfiniteB h').1⟩
  · exact (AmenableSanity.isAmenable_iff_jonesIndex_le hN hM hT₁.le hidx hΓ).2 h'
  · exact (isFactorB_iff_isExtremalTraceOn hT hπ).2
      ((graphNorm_and_isExtremalTraceOn_congr hT₁ hT).2.1 h)

/-- **Hyperfiniteness is asked.** The von Neumann algebra of all permutations of `ℕ` is a factor of
type II₁, amenable in itself, and its model algebra is a factor; but it is not hyperfinite, so it is
not strongly amenable in itself. -/
theorem not_isStronglyAmenableSubfactor_groupVN_perm_nat :
    IsAmenable (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) ∧
      ¬ IsStronglyAmenableSubfactor (groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) :=
  ⟨AmenableSanity.isAmenable_self _ isIIOneFactor_groupVN_perm_nat, fun h =>
    not_isHyperfinite_groupVN_perm_nat (isAmenable_and_isHyperfiniteB h).2.1⟩

/-- Hyperfiniteness is not read off the graph or the model algebra: some inclusion has a principal
graph with `‖Γ‖² = [M : N]` and a Jones tower whose model algebra is a factor, and is not strongly
amenable. -/
theorem exists_isFactorB_and_not_isStronglyAmenableSubfactor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V) (B : Type) (_ : Ring B)
      (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B)
      (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (K : Type) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : ↥(⨆ j, relativeCommutant (T 0) (T j)) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K),
      N.IsPrincipalGraph M Γ ∧ Γ.graphNorm ^ 2 = jonesIndex N M ∧ IsJonesTower N M T e tr ∧
        π.IsGNSTriple
          (tr ∘ₗ ((⨆ j, relativeCommutant (T 0) (T j)).subtype : _ →ₗ[ℂ] B)) Ω ∧
        π.generatedVonNeumannAlgebra.IsFactorB ∧ ¬ IsStronglyAmenableSubfactor N M := by
  obtain ⟨⟨hN, hM, hNM, hidx, V, Γ, hΓ, hg⟩, hn⟩ :=
    not_isStronglyAmenableSubfactor_groupVN_perm_nat
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hT, K, i₅, i₆, i₇, π, Ω, hπ⟩ :=
    exists_isJonesTower_isGNSTriple hN hM hNM hidx
  refine ⟨_, _, _, _, _, _, V, Γ, B, i₁, i₂, i₃, i₄, T, e, tr, K, i₅, i₆, i₇, π, Ω,
    ⟨hN, hM, hNM, hidx, hΓ⟩, hg, hT, hπ, ?_, hn⟩
  exact (isFactorB_iff_isExtremalTraceOn hT hπ).2 ((tower_conditions_iff_of_isStandardInvariant
    (StandardInvariantSanity.isStandardInvariant_trivial hN) hT).2
      ⟨LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.1,
        LambdaLattice.StronglyAmenableSanity.isStronglyAmenable_trivial.2.1⟩).2

/-- An inclusion of infinite index is not strongly amenable: the von Neumann algebra of the
stabiliser of a point in that of all permutations of an infinite set. -/
theorem not_isStronglyAmenableSubfactor_groupVN_stabilizer {α : Type w} [Infinite α] (a : α) :
    ¬ IsStronglyAmenableSubfactor (groupVN (MulAction.stabilizer (Equiv.Perm α) a))
      (groupVN (⊤ : Subgroup (Equiv.Perm α))) :=
  fun h => (isAmenable_and_isHyperfiniteB h).1.2.2.2.1 (jonesIndex_groupVN_stabilizer a).2.2.2

/-- The algebra of all bounded operators is not strongly amenable in itself: it is not a factor of
type II₁. -/
theorem not_isStronglyAmenableSubfactor_allOperators :
    ¬ IsStronglyAmenableSubfactor (allOperators H) (allOperators H) :=
  fun h => not_isIIOneFactor_allOperators (isAmenable_and_isHyperfiniteB h).1.1

end NonExamples

end ModelAlgebraSanity

end ComparisonTheorems.StronglyAmenable
