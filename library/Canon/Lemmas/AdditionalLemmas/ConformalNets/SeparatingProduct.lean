/-
A product of positive vectors that decides which isomorphism of vacuum sectors is positive.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionSign

/-!
# A product of positive vectors that decides the `1 ⊠ 1` isomorphism

Products of positive vectors span a dense subspace of the fusion of two vacuum sectors. Since the
spaces are separable, one sum of positive multiples of countably many of them is not killed by any
central element of the algebra of the fused defect. An isomorphism that respects the modular
conjugations is the `1 ⊠ 1` isomorphism as soon as it sends this one product into the cone.

## Main results

* `AdditionalLemmas.ConformalNets.exists_separating_product`: the product exists.
* `AdditionalLemmas.ConformalNets.exists_product_forall_eq_hom_iff`: it decides the isomorphism.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets TopologicalSpace
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace AdditionalLemmas.ConformalNets

section Sums

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} {S : StandardForm M} {T : StandardForm N}

/-- A convergent sum of completely positive maps is completely positive. -/
theorem isConeMap_of_hasSum {ι : Type*} {f : ι → S.space →L[ℂ] T.space} {g : S.space →L[ℂ] T.space}
    (hf : ∀ i, IsConeMap S T (f i)) (h : HasSum f g) : IsConeMap S T g := by
  intro P _ y z v hv w hw
  let Λ : (S.space →L[ℂ] T.space) →L[ℂ] ℂ := ∑ p, ∑ q,
    innerSL ℂ (T.rep (z p) (T.J (T.rep (z q) w))) ∘L
      ContinuousLinearMap.apply ℂ T.space (S.rep (y p) (S.J (S.rep (y q) v)))
  have hΛ : ∀ f, Λ f = ∑ p, ∑ q,
      ⟪T.rep (z p) (T.J (T.rep (z q) w)), f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ := fun f => by
    simp [Λ]
  rw [← hΛ]
  exact (h.mapL Λ).nonneg fun i => (hf i y z v hv w hw).trans_eq (hΛ _).symm

/-- The zero map is completely positive. -/
theorem isConeMap_zero : IsConeMap S T 0 := fun _ _ _ _ _ _ => by simp

/-- A positive multiple of a completely positive map is completely positive. -/
theorem isConeMap_smul {f : S.space →L[ℂ] T.space} {t : ℝ} (ht : 0 ≤ t) (hf : IsConeMap S T f) :
    IsConeMap S T ((t : ℂ) • f) := by
  intro P _ y z v hv w hw
  simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
  exact mul_nonneg (by exact_mod_cast ht) (hf y z v hv w hw)

/-- A convergent sum of vectors of the cone lies in the cone. -/
theorem mem_cone_of_hasSum {ι : Type*} {v : ι → S.space} {w : S.space} (hv : ∀ i, v i ∈ S.cone)
    (h : HasSum v w) : w ∈ S.cone :=
  S.isClosed_cone.mem_of_tendsto h <| .of_forall fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using S.zero_mem_cone
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact S.add_mem_cone (hv i) ih

end Sums

section Separating

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (S : StandardForm M)

/-- A central element that kills a vector of the cone kills every summand of it in the cone. -/
theorem rep_star_eq_zero {x : M.toStarSubalgebra} (hx : ∀ y, Commute x y) {v w r : S.space}
    (hv : v ∈ S.cone) (hr : r ∈ S.cone) (hw : w = v + r) (h : S.rep x w = 0) :
    S.rep (star x) v = 0 := by
  have hx' : ∀ y, Commute (star x) y := fun y => by
    have := (hx (star y)).star_star
    rwa [star_star] at this
  have hadj : ∀ (a : M.toStarSubalgebra) (u u' : S.space),
      ⟪S.rep (star a) u, u'⟫_ℂ = ⟪u, S.rep a u'⟫_ℂ := fun a u u' => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hm := S.mul_right_mem_cone x v hv
  rw [right_eq_rep_of_commute S hx'] at hm
  have h₁ : 0 ≤ ⟪S.rep x (S.rep (star x) v), r⟫_ℂ := by
    have := hm
    rw [S.cone_eq] at this
    exact this r hr
  have h₂ : ⟪S.rep x (S.rep (star x) v), w⟫_ℂ = 0 := by
    rw [← S.rep_mul_apply, (hx _).eq, S.rep_mul_apply, hadj, h, inner_zero_right]
  have h₃ : ⟪S.rep x (S.rep (star x) v), v⟫_ℂ = (‖S.rep (star x) v‖ ^ 2 : ℝ) := by
    have := hadj (star x) (S.rep (star x) v) v
    rw [star_star] at this
    rw [this, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hw, inner_add_right, h₃] at h₂
  have h₄ : ((‖S.rep (star x) v‖ ^ 2 : ℝ) : ℂ) ≤ 0 := by
    rw [← h₂]
    exact le_add_of_nonneg_right h₁
  have h₅ : ‖S.rep (star x) v‖ ^ 2 = 0 := le_antisymm (by exact_mod_cast h₄) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₅)

/-- **A bilinear map into a standard space that sends positive pairs into the cone, and onto a total
set, has a positive pair whose value no central element kills.** Positive elements are assumed to
dominate multiples of the terms of any sequence of positive elements. -/
theorem exists_separating [SeparableSpace S.space] {X K : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup K] [Module ℂ K] {b : X → K → S.space}
    (hb₁ : ∀ x x' k, b (x + x') k = b x k + b x' k) (hb₂ : ∀ x k k', b x (k + k') = b x k + b x k')
    (hb₃ : ∀ (t : ℂ) x k, b (t • x) k = t • b x k) (hb₄ : ∀ (t : ℂ) x k, b x (t • k) = t • b x k)
    {P : X → Prop} {Q : K → Prop}
    (hP : ∀ x : ℕ → X, (∀ n, P (x n)) → ∃ s, P s ∧ ∀ n, ∃ (a : ℝ) (r : X), 0 < a ∧ P r ∧
      P ((a : ℂ) • x n) ∧ s = (a : ℂ) • x n + r)
    (hQ : ∀ k : ℕ → K, (∀ n, Q (k n)) → ∃ s, Q s ∧ ∀ n, ∃ (a : ℝ) (r : K), 0 < a ∧ Q r ∧
      Q ((a : ℂ) • k n) ∧ s = (a : ℂ) • k n + r)
    (hB : ∀ x k, P x → Q k → b x k ∈ S.cone) (hne : ∃ x k, P x ∧ Q k)
    (hd : Dense (Submodule.span ℂ {v | ∃ x k, P x ∧ Q k ∧ b x k = v} : Set S.space)) :
    ∃ x k, P x ∧ Q k ∧ ∀ c : M.toStarSubalgebra,
      (∀ y, Commute c y) → S.rep c (b x k) = 0 → c = 0 := by
  obtain ⟨t, htP, htc, htd⟩ := (IsSeparable.of_separableSpace
    {v | ∃ x k, P x ∧ Q k ∧ b x k = v}).exists_countable_dense_subset
  obtain ⟨x₀, k₀, hx₀, hk₀⟩ := hne
  have hne : t.Nonempty := closure_nonempty_iff.1 ⟨_, htd ⟨x₀, k₀, hx₀, hk₀, rfl⟩⟩
  obtain ⟨q, rfl⟩ := htc.exists_eq_range hne
  choose x k hx hk hq using fun n => htP (Set.mem_range_self n)
  obtain ⟨ξ, hξ, hξx⟩ := hP x hx
  obtain ⟨κ, hκ, hκk⟩ := hQ k hk
  refine ⟨ξ, κ, hξ, hκ, fun c hc h => ?_⟩
  have key : ∀ n, S.rep (star c) (q n) = 0 := fun n => by
    obtain ⟨a, r, ha, hr, hax, e⟩ := hξx n
    obtain ⟨a', r', ha', hr', hak, e'⟩ := hκk n
    have h₃ := rep_star_eq_zero S hc (hB _ _ hax hak)
      (S.add_mem_cone (hB _ _ hax hr') (hB _ _ hr hκ)) (by
        rw [← add_assoc, ← hb₂, ← e', ← hb₁, ← e]) h
    rw [hb₃, hb₄, hq, smul_smul, map_smul] at h₃
    exact (smul_eq_zero.1 h₃).resolve_left (mul_ne_zero (by exact_mod_cast ha.ne')
      (by exact_mod_cast ha'.ne'))
  have h0 : S.rep (star c) = 0 := ContinuousLinearMap.ext_on hd fun v hv => by
    have hcl : IsClosed {v | S.rep (star c) v = 0} :=
      isClosed_eq (S.rep (star c)).continuous continuous_const
    exact hcl.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact key n) (htd hv)
  exact star_eq_zero.1 (S.rep_injective (h0.trans (map_zero _).symm))

end Separating

/-- Positive elements that are closed under convergent sums and positive multiples dominate
multiples of the terms of any sequence of positive elements. -/
theorem exists_dominating {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {P : X → Prop} (h0 : P 0) (hP : ∀ (x : ℕ → X) s, (∀ n, P (x n)) → HasSum x s → P s)
    (hPs : ∀ (t : ℝ) x, 0 ≤ t → P x → P ((t : ℂ) • x)) (x : ℕ → X) (hx : ∀ n, P (x n)) :
    ∃ s, P s ∧ ∀ n, ∃ (a : ℝ) (r : X), 0 < a ∧ P r ∧ P ((a : ℂ) • x n) ∧
      s = (a : ℂ) • x n + r := by
  let a : ℕ → ℝ := fun n => (1 / 2) ^ n / (1 + ‖x n‖)
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have hs : Summable fun n => (a n : ℂ) • x n := .of_norm_bounded summable_geometric_two fun n => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha n).le, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x n)]) (by positivity)
  have hax : ∀ n, P ((a n : ℂ) • x n) := fun n => hPs _ _ (ha n).le (hx n)
  exact ⟨_, hP _ _ hax hs.hasSum, fun n => ⟨a n, _, ha n,
    hP _ _ (fun m => by split_ifs; exacts [h0, hax m]) (hasSum_ite_sub_hasSum hs.hasSum n), hax n,
    (add_sub_cancel _ _).symm⟩⟩

/-- **Positive bounded vectors dominate** multiples of the terms of any sequence of them. -/
theorem exists_dominating_boundedVector {H K L G : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {M₀ : VonNeumannAlgebra L} {M₁ : VonNeumannAlgebra G}
    (S : StandardForm N) (X : Bimodule M N) (S₀ : StandardForm M₀) (S₁ : StandardForm M₁)
    (R : S₀.space →L[ℂ] S.space) (u : X.space →L[ℂ] S₁.space) (x : ℕ → S.boundedVectors X)
    (hx : ∀ n, IsConeMap S₀ S₁ (u ∘L (x n).1 ∘L R)) :
    ∃ s : S.boundedVectors X, IsConeMap S₀ S₁ (u ∘L s.1 ∘L R) ∧
      ∀ n, ∃ (a : ℝ) (r : S.boundedVectors X), 0 < a ∧ IsConeMap S₀ S₁ (u ∘L r.1 ∘L R) ∧
        IsConeMap S₀ S₁ (u ∘L ((a : ℂ) • x n : S.boundedVectors X).1 ∘L R) ∧
          s = (a : ℂ) • x n + r := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (S.space →L[ℂ] X.space) →L[ℂ] (S₀.space →L[ℂ] S₁.space),
      ∀ ξ, Φ ξ = u ∘L ξ ∘L R :=
    ⟨ContinuousLinearMap.compL ℂ S₀.space X.space S₁.space u ∘L
      (ContinuousLinearMap.compL ℂ S₀.space S.space X.space).flip R, fun _ => rfl⟩
  have hc : IsClosed (S.boundedVectors X : Set (S.space →L[ℂ] X.space)) := by
    have h : (S.boundedVectors X : Set (S.space →L[ℂ] X.space)) =
        ⋂ y, {ξ | ξ ∘L (S.right y).unop = (X.right y).unop ∘L ξ} := by
      ext ξ
      simp [StandardForm.mem_boundedVectors]
    exact h ▸ isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
  simp only [← hΦ] at hx ⊢
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := exists_dominating
    (P := fun ξ => ξ ∈ S.boundedVectors X ∧ IsConeMap S₀ S₁ (Φ ξ))
    ⟨zero_mem _, by rw [map_zero]; exact isConeMap_zero⟩
    (fun x s hx h => ⟨hc.mem_of_tendsto h (.of_forall fun t => sum_mem fun i _ => (hx i).1),
      isConeMap_of_hasSum (fun i => (hx i).2) (h.mapL Φ)⟩)
    (fun t x ht hx => ⟨Submodule.smul_mem _ _ hx.1, by rw [map_smul]; exact isConeMap_smul ht hx.2⟩)
    (fun n => (x n).1) fun n => ⟨(x n).2, hx n⟩
  refine ⟨⟨s, hs⟩, hs', fun n => ?_⟩
  obtain ⟨a, r, ha, hr, hax, e⟩ := h n
  exact ⟨a, ⟨r, hr.1⟩, ha, hr.2, hax.2, Subtype.ext e⟩

/-- A unitary keeps total sets. -/
theorem dense_span_image {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) {s : Set E}
    (h : Dense (Submodule.span ℂ s : Set E)) : Dense (Submodule.span ℂ (e '' s) : Set F) := by
  refine (e.surjective.denseRange.dense_image e.continuous h).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [← e.coe_toLinearEquiv, ← LinearEquiv.coe_coe, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem hw

variable {O : Operations} {A B C : FiniteNet}
  {R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}

/-- **There is a product of positive vectors that no central element kills**, for every composable
pair of defects. -/
theorem exists_separating_product (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R) :
    ∃ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
      (η : (O.vacuum E).sector.space),
      IsPositiveVector R (O.vacuumIso D) ξ ∧ (O.vacuumIso E).symm η ∈ (O.standard E).cone ∧
        ∀ c : ((O.comp D E).net.alg BiInterval.standard).alg.toStarSubalgebra,
          (∀ y, Commute c y) → (O.standard (O.comp D E)).rep c ((O.vacuumIso (O.comp D E)).symm
            ((Ω.hom D E).toCLM (vacuumProduct O D E ξ η))) = 0 → c = 0 := by
  obtain ⟨W, hW⟩ := Ω.exists_unitary D E
  obtain ⟨-, -, -, hd, -⟩ := Operations.exists_turnedPresentation D E hR
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  have : SeparableSpace (O.vacuum (O.comp D E)).sector.space := (O.vacuum (O.comp D E)).separable
  have : SeparableSpace (O.standard (O.comp D E)).space :=
    (O.vacuumIso (O.comp D E)).symm.surjective.denseRange.separableSpace
      (O.vacuumIso (O.comp D E)).symm.continuous
  obtain ⟨e, he⟩ : ∃ e : (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.toBimodule.space
      ≃ₗᵢ[ℂ] (O.standard (O.comp D E)).space, ∀ ξ η,
        (O.vacuumIso (O.comp D E)).symm ((Ω.hom D E).toCLM (vacuumProduct O D E ξ η)) =
          e ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) :=
    ⟨(O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso.trans
      (W.trans (O.vacuumIso (O.comp D E)).symm),
      fun ξ η => congrArg (O.vacuumIso (O.comp D E)).symm (hW _)⟩
  have hB : ∀ ξ η, IsPositiveVector R (O.vacuumIso D) ξ →
      (O.vacuumIso E).symm η ∈ (O.standard E).cone →
        e ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) ∈
          (O.standard (O.comp D E)).cone :=
    fun ξ η hξ hη => he ξ η ▸ (Ω.isPositiveUnitary D E).2.2 R ξ η hR hξ hη
  have hQ := exists_dominating (P := fun k => (O.vacuumIso E).symm k ∈ (O.standard E).cone)
    (by rw [map_zero]; exact (O.standard E).zero_mem_cone)
    (fun k s hk h => mem_cone_of_hasSum hk
      (h.mapL ((O.vacuumIso E).symm : (O.vacuum E).sector.space →L[ℂ] (O.standard E).space)))
    (fun t k ht hk => by rw [map_smul]; exact (O.standard E).smul_mem_cone ht hk)
  have hP := exists_dominating_boundedVector (O.middle B) (O.vacuum D).sector.firstBimodule
    (O.standard (Defect.identity B)) (O.standard D)
    (R.symm : (O.standard (Defect.identity B)).space →L[ℂ] (O.middle B).space)
    ((O.vacuumIso D).symm : (O.vacuum D).sector.space →L[ℂ] (O.standard D).space)
  simp only [he]
  refine exists_separating (O.standard (O.comp D E)) (P := IsPositiveVector R (O.vacuumIso D))
    (Q := fun k => (O.vacuumIso E).symm k ∈ (O.standard E).cone)
    (b := fun ξ η => e ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η))
    (fun ξ ξ' η => by rw [RelativeTensorProduct.add_tmul, map_add])
    (fun ξ η η' => by rw [RelativeTensorProduct.tmul_add, map_add])
    (fun t ξ η => by rw [RelativeTensorProduct.smul_tmul, map_smul])
    (fun t ξ η => by rw [RelativeTensorProduct.tmul_smul, map_smul]) hP hQ hB ?_ ?_
  · refine ⟨0, 0, ?_, ?_⟩
    · show IsConeMap _ _ (_ ∘L (0 : (O.middle B).space →L[ℂ] (O.vacuum D).sector.space) ∘L _)
      rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact isConeMap_zero
    · exact (congrArg (· ∈ (O.standard E).cone) (map_zero (O.vacuumIso E).symm)).mpr
        (O.standard E).zero_mem_cone
  · refine (dense_span_image e hd).mono (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨ξ, k, hξ, hk, rfl⟩, rfl⟩
    exact ⟨ξ, k, hξ, hk, rfl⟩

/-- **A single product decides which isomorphism is positive.** There are positive vectors `ξ` and
`η` such that a unitary isomorphism that respects the modular conjugations is the `1 ⊠ 1`
isomorphism as soon as it sends `ξ ⊠ η` into the cone. -/
theorem exists_product_forall_eq_hom_iff (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R) :
    ∃ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
      (η : (O.vacuum E).sector.space),
      ∀ f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
          ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩,
        RespectsConjugations O D E R f →
        SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) →
        SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) →
        (∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
          (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v) →
        ((O.vacuumIso (O.comp D E)).symm (f.toCLM (vacuumProduct O D E ξ η)) ∈
          (O.standard (O.comp D E)).cone ↔ f = Ω.hom D E) := by
  obtain ⟨ξ, η, hξ, hη, h⟩ := exists_separating_product Ω D E hR
  refine ⟨ξ, η, fun f hf hu hl hW => ⟨fun hm => hf.eq_hom Ω hR hu hl hW ξ η hξ hη hm h, ?_⟩⟩
  rintro rfl
  exact (Ω.isPositiveUnitary D E).2.2 R ξ η hR hξ hη

end AdditionalLemmas.ConformalNets

end
