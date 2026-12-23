/-
Tests for the transferred double bracket and the transferred self-intersection map.
-/
import Canon.GoldmanTuraev.Expansion.Basic
import Canon.GoldmanTuraev.Expansion.BasedTransfers
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedOperations
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.ExponentialExpansion
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.LowestTransferred

/-!
# Tests for the transferred operations of based loops

Every group-like expansion `θ` carries the double bracket to exactly one operation `κ_θ` and the
self-intersection map to exactly one map `μ_θ`.

* Both lower the degree by at most one.  The lowest part of `κ_θ(xᵢ, xⱼ)` is zero for `i ≠ j` and
  `1 ⊗ xᵢ - xᵢ ⊗ 1` for `i = j`, and that of `μ_θ(xᵢ xⱼ)` is `|1| ⊗ xᵢ - |xᵢ| ⊗ 1` for `i = j`.
* For the exponential expansion, with `θ(γᵢ) = e^{xᵢ}`, one has `κ_θ(e^{xᵢ}, e^{xⱼ}) = 0` for
  `i < j` and `κ_θ(e^{xᵢ}, e^{xᵢ}) = 1 ⊗ e^{2 xᵢ} - e^{xᵢ} ⊗ e^{xᵢ}`.
* Every planar surface has an exponential expansion that carries both operations.
* If the surface has a hole, zero is neither `κ_θ` nor `μ_θ`.
-/

noncomputable section

namespace FurtherTheory.BasedTransfersSanity

open _root_.GoldmanTuraev GradedCompletion KV

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)}
  {κθ : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)}
  {μθ : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)}

/-! ### The transferred double bracket -/

/-- **A group-like expansion carries the double bracket to exactly one operation.** -/
theorem existsUnique_doubleBracket (h : IsGroupLikeExpansion γ θ) :
    ∃! κθ, CarriesDoubleBracket θ κθ :=
  existsUnique_carriesDoubleBracket h.2.1 (coeff_of_isGroupLikeExpansion h)

/-- **The square of the double bracket**: the pair `θ(x)`, `θ(y)` goes to `(θ ⊗ θ)(κ(x, y))`. -/
theorem doubleBracket_apply (h : CarriesDoubleBracket θ κθ)
    {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)} (hκ : IsDoubleBracket K κ) (x y : P.Pi)
    (u v : List (Fin n)) : κθ (θ x) (θ y) (u, v) =
      (κ x y).sum fun z r => r * (Ass.coeff u (θ z.1) * Ass.coeff v (θ z.2)) := by
  obtain ⟨κ', hκ', e, -⟩ := h
  obtain rfl := (existsUnique_isDoubleBracket K P).unique hκ hκ'
  exact e x y u v

/-- **The transferred double bracket has degree `-1`.** -/
theorem doubleBracket_degree (hθ : IsGroupLikeExpansion γ θ) (h : CarriesDoubleBracket θ κθ)
    {p q : ℕ} {a b : Ass K (Fin n)} (ha : ∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0)
    (hb : ∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) {u v : List (Fin n)}
    (huv : u.length + v.length + 1 < p + q) : κθ a b (u, v) = 0 := by
  have hlow := coeff_of_isGroupLikeExpansion hθ
  obtain ⟨T, hT, hdeg⟩ := exists_carriesDoubleBracket hθ.2.1 hlow
  obtain rfl := (existsUnique_carriesDoubleBracket hθ.2.1 hlow).unique h hT
  exact hdeg p q a b ha hb u v huv

/-- **The lowest part of `κ_θ(xᵢ, xⱼ)`**: zero for `i ≠ j`, and `1 ⊗ xᵢ - xᵢ ⊗ 1` for `i = j`. -/
theorem doubleBracket_gen (hθ : IsGroupLikeExpansion γ θ) (h : CarriesDoubleBracket θ κθ)
    (i j k : Fin n) : κθ (Ass.gen i) (Ass.gen j) ([], []) = 0 ∧
      κθ (Ass.gen i) (Ass.gen j) ([], [k]) = (if i = j ∧ i = k then 1 else 0) ∧
      κθ (Ass.gen i) (Ass.gen j) ([k], []) = if i = j ∧ i = k then -1 else 0 := by
  obtain ⟨κ, hκ, hT, -⟩ := id h
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hθ.2.1).1 hκ
  exact transferredKappa_gen hθ.1 (fun i => (coeff_of_isGroupLikeExpansion hθ i).2) hl hr hof hT
    (fun _ _ _ _ ha hb _ _ => doubleBracket_degree hθ h ha hb) i j k

/-- **Any expansion**, with `θ(γᵢ) = 1 + xᵢ` up to longer words, carries the double bracket to
exactly one operation, and this has the values `(θ ⊗ θ)(κ(γᵢ, γⱼ))`. -/
theorem doubleBracket_values (hγ : P.IsStandardSystem γ)
    (hθ : ∀ i, Ass.coeff [] (θ (γ i)) = 1 ∧ ∀ j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0) :
    ∃ κθ, (∀ T, CarriesDoubleBracket θ T ↔ T = κθ) ∧ ∀ i j u v,
      κθ (θ (γ i)) (θ (γ j)) (u, v) =
        if i = j then Ass.coeff u 1 * Ass.coeff v (θ (γ i) * θ (γ i)) -
          Ass.coeff u (θ (γ i)) * Ass.coeff v (θ (γ i))
        else if j < i then Ass.coeff u 1 * Ass.coeff v (θ (γ i) * θ (γ j)) +
          Ass.coeff u (θ (γ j) * θ (γ i)) * Ass.coeff v 1 -
            Ass.coeff u (θ (γ i)) * Ass.coeff v (θ (γ j)) -
              Ass.coeff u (θ (γ j)) * Ass.coeff v (θ (γ i))
        else 0 := by
  obtain ⟨κθ, h, huniq⟩ := existsUnique_carriesDoubleBracket hγ hθ
  refine ⟨κθ, fun T => ⟨huniq T, fun e => e ▸ h⟩, fun i j u v => ?_⟩
  obtain ⟨κ, hκ, hT, -⟩ := h
  rw [hT, ((isDoubleBracket_iff hγ).1 hκ).2.2]
  split_ifs
  · rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
    simp only [Finsupp.sum_single_index, zero_mul, one_mul, map_mul, map_one]
  · rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _,
      Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    simp only [Finsupp.sum_single_index, zero_mul, one_mul, map_mul, map_one]
  · exact Finsupp.sum_zero_index

variable (K) in
/-- **The exponential expansion** of a surface, with `θ(γᵢ) = e^{xᵢ}`: its double bracket has
`κ_θ(e^{xᵢ}, e^{xⱼ}) = 0` for `i < j` and
`κ_θ(e^{xᵢ}, e^{xᵢ}) = 1 ⊗ e^{xᵢ} e^{xᵢ} - e^{xᵢ} ⊗ e^{xᵢ}`. -/
theorem doubleBracket_exponential (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin n))
      (κθ : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)),
      (∀ i, θ (γ i) = exp (Ass.gen i)) ∧ CarriesDoubleBracket θ κθ ∧
        (∀ i j, i < j → κθ (exp (Ass.gen i)) (exp (Ass.gen j)) = 0) ∧
        ∀ i u v, κθ (exp (Ass.gen i)) (exp (Ass.gen i)) (u, v) =
          Ass.coeff u 1 * Ass.coeff v (exp (Ass.gen i) * exp (Ass.gen i)) -
            Ass.coeff u (exp (Ass.gen i)) * Ass.coeff v (exp (Ass.gen i)) := by
  obtain ⟨θ, -, he⟩ := exists_exponentialExpansion K hγ
  obtain ⟨κθ, h, hv⟩ := doubleBracket_values hγ fun i => (he i).symm ▸ coeff_exp_gen i
  simp only [he] at hv
  refine ⟨θ, κθ, he, (h κθ).2 rfl, fun i j hij => funext fun uv => ?_, fun i u v => ?_⟩
  · rw [hv i j, if_neg hij.ne, if_neg hij.not_gt, Pi.zero_apply]
  · rw [hv i i, if_pos rfl]

/-- If the surface has a hole, zero is no transferred double bracket, and neither is `-κ_θ` or
`κ_θ` with the factors exchanged. -/
theorem not_doubleBracket (hθ : IsGroupLikeExpansion γ θ) (h : CarriesDoubleBracket θ κθ)
    (i : Fin n) : ¬CarriesDoubleBracket θ 0 ∧ ¬CarriesDoubleBracket θ (-κθ) ∧
      ¬CarriesDoubleBracket θ
        (κθ.compr₂ (LinearMap.funLeft K K (Prod.swap : List (Fin n) × List (Fin n) → _))) := by
  have key := fun {κθ} (h : CarriesDoubleBracket θ κθ) => (doubleBracket_gen hθ h i i i).2
  simp only [and_self, if_true] at key
  refine ⟨fun h' => zero_ne_one (key h').1, fun h' => ?_, fun h' => ?_⟩
  · have e := (key h').1
    rw [LinearMap.neg_apply, LinearMap.neg_apply, Pi.neg_apply, (key h).1] at e
    norm_num at e
  · have e := (key h').1
    rw [LinearMap.compr₂_apply, LinearMap.funLeft_apply, Prod.swap_prod_mk, (key h).2] at e
    norm_num at e

/-! ### The transferred self-intersection map -/

/-- **A group-like expansion carries the self-intersection map to exactly one map.** -/
theorem existsUnique_selfIntersectionMap (h : IsGroupLikeExpansion γ θ) :
    ∃! μθ, CarriesSelfIntersectionMap θ μθ :=
  existsUnique_carriesSelfIntersectionMap h.2.1 (coeff_of_isGroupLikeExpansion h)

/-- **The square of the self-intersection map**: `θ(x)` goes to `(|θ| ⊗ θ)(μ(x))`, for the map `f`
of free loops that `θ` induces. -/
theorem selfIntersectionMap_apply {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (hf : IsInducedMap θ f) (h : CarriesSelfIntersectionMap θ μθ)
    {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)} (hμ : IsSelfIntersectionMap K μ)
    (x : P.Pi) (c : Cycle (Fin n)) (v : List (Fin n)) :
    μθ (θ x) (c, v) = (μ x).sum fun z r => r * (f z.1 c * Ass.coeff v (θ z.2)) := by
  obtain ⟨μ', hμ', e⟩ := h.exists_apply_eq hf
  obtain rfl := (existsUnique_isSelfIntersectionMap K P).unique hμ hμ'
  exact e x c v

/-- **The transferred self-intersection map has degree `-1`.** -/
theorem selfIntersectionMap_degree (hθ : IsGroupLikeExpansion γ θ)
    (h : CarriesSelfIntersectionMap θ μθ) {p : ℕ} {a : Ass K (Fin n)}
    (ha : ∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) {c : Cycle (Fin n)}
    {v : List (Fin n)} (hcv : c.length + v.length + 1 < p) : μθ a (c, v) = 0 := by
  have hlow := coeff_of_isGroupLikeExpansion hθ
  obtain ⟨T, hT, hdeg⟩ := exists_carriesSelfIntersectionMap hθ.2.1 hlow
  obtain rfl := (existsUnique_carriesSelfIntersectionMap hθ.2.1 hlow).unique h hT
  exact hdeg p a ha c v hcv

/-- **The lowest part of `μ_θ(xᵢ xⱼ)`**: zero for `i ≠ j`, and `|1| ⊗ xᵢ - |xᵢ| ⊗ 1` for `i = j`. -/
theorem selfIntersectionMap_gen_mul_gen (hθ : IsGroupLikeExpansion γ θ)
    (h : CarriesSelfIntersectionMap θ μθ) (i j k : Fin n) :
    μθ (Ass.gen i * Ass.gen j) (Cycle.nil, []) = 0 ∧
      μθ (Ass.gen i * Ass.gen j) (Cycle.nil, [k]) = (if i = j ∧ i = k then 1 else 0) ∧
      μθ (Ass.gen i * Ass.gen j) (([k] : List (Fin n)), []) = if i = j ∧ i = k then -1 else 0 := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  obtain ⟨hl, -, hof⟩ := (isDoubleBracket_iff hθ.2.1).1 hκ
  obtain ⟨f, hf⟩ := exists_freeValue θ
  obtain ⟨μ, hμ, hT⟩ := h.exists_apply_eq hf
  obtain ⟨hμm, hμ0⟩ := (isSelfIntersectionMap_iff hθ.2.1 hκ).1 hμ
  exact transferredMu_gen_mul_gen hθ.1 (fun i => (coeff_of_isGroupLikeExpansion hθ i).2) hl hof hf
    hμm hμ0 hT (fun _ _ ha _ _ => selfIntersectionMap_degree hθ h ha) i j k

/-- **Any expansion**, with `θ(γᵢ) = 1 + xᵢ` up to longer words, carries the self-intersection map
to exactly one map, with `μ_θ(θ(γᵢ)) = 0` and
`μ_θ(θ(γᵢ)²) = |1| ⊗ θ(γᵢ)² - |θ(γᵢ)| ⊗ θ(γᵢ)`. -/
theorem selfIntersectionMap_values (hγ : P.IsStandardSystem γ)
    (hθ : ∀ i, Ass.coeff [] (θ (γ i)) = 1 ∧ ∀ j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0) :
    ∃ μθ, (∀ T, CarriesSelfIntersectionMap θ T ↔ T = μθ) ∧ ∀ i c v,
      μθ (θ (γ i)) (c, v) = 0 ∧
      μθ (θ (γ i) * θ (γ i)) (c, v) = Ass.cyclicClass 1 c * Ass.coeff v (θ (γ i) * θ (γ i)) -
        Ass.cyclicClass (θ (γ i)) c * Ass.coeff v (θ (γ i)) := by
  obtain ⟨μθ, h, huniq⟩ := existsUnique_carriesSelfIntersectionMap hγ hθ
  refine ⟨μθ, fun T => ⟨huniq T, fun e => e ▸ h⟩, fun i c v => ?_⟩
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  obtain ⟨f, hf⟩ := exists_freeValue θ
  obtain ⟨μ, hμ, hT⟩ := h.exists_apply_eq hf
  obtain ⟨hμm, hμ0⟩ := (isSelfIntersectionMap_iff hγ hκ).1 hμ
  rw [← map_mul, hT, hT, hμm, hμ0, ((isDoubleBracket_iff hγ).1 hκ).2.2, if_pos rfl]
  refine ⟨Finsupp.sum_zero_index, ?_⟩
  rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, zero_add, zero_add, Finsupp.mapDomain_sub,
    Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  simp only [Finsupp.mapDomain_single, Finsupp.sum_single_index, zero_mul, one_mul, hf, map_mul,
    map_one]

variable (K) in
/-- **Every planar surface** has loops `γ₁, …, γₙ` around its holes and an expansion `θ` with
`θ(γᵢ) = e^{xᵢ}`, and `θ` carries both operations.  For `j < i` one has
`κ_θ(e^{xᵢ}, e^{xⱼ}) = 1 ⊗ e^{xᵢ} e^{xⱼ} + e^{xⱼ} e^{xᵢ} ⊗ 1 - e^{xᵢ} ⊗ e^{xⱼ} - e^{xⱼ} ⊗ e^{xᵢ}`,
and `μ_θ(e^{xᵢ} e^{xᵢ}) = |1| ⊗ e^{xᵢ} e^{xᵢ} - |e^{xᵢ}| ⊗ e^{xᵢ}`. -/
theorem exists_exponential (P : PlanarSurface n) :
    ∃ (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n))
      (κθ : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K))
      (μθ : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)),
      P.IsStandardSystem γ ∧ (∀ i, θ (γ i) = exp (Ass.gen i)) ∧ CarriesDoubleBracket θ κθ ∧
        CarriesSelfIntersectionMap θ μθ ∧
        (∀ i j, j < i → ∀ u v, κθ (exp (Ass.gen i)) (exp (Ass.gen j)) (u, v) =
          Ass.coeff u 1 * Ass.coeff v (exp (Ass.gen i) * exp (Ass.gen j)) +
            Ass.coeff u (exp (Ass.gen j) * exp (Ass.gen i)) * Ass.coeff v 1 -
              Ass.coeff u (exp (Ass.gen i)) * Ass.coeff v (exp (Ass.gen j)) -
                Ass.coeff u (exp (Ass.gen j)) * Ass.coeff v (exp (Ass.gen i))) ∧
        ∀ i c v, μθ (exp (Ass.gen i) * exp (Ass.gen i)) (c, v) =
          Ass.cyclicClass 1 c * Ass.coeff v (exp (Ass.gen i) * exp (Ass.gen i)) -
            Ass.cyclicClass (exp (Ass.gen i)) c * Ass.coeff v (exp (Ass.gen i)) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨θ, -, he⟩ := exists_exponentialExpansion K hγ
  have hθ := fun i => (he i).symm ▸ coeff_exp_gen (K := K) i
  obtain ⟨κθ, h, hv⟩ := doubleBracket_values hγ hθ
  obtain ⟨μθ, h', hv'⟩ := selfIntersectionMap_values hγ hθ
  simp only [he] at hv hv'
  refine ⟨γ, θ, κθ, μθ, hγ, he, (h κθ).2 rfl, (h' μθ).2 rfl, fun i j hij u v => ?_,
    fun i c v => (hv' i c v).2⟩
  rw [hv i j, if_neg hij.ne', if_pos hij]

/-- If the surface has a hole, zero and `-μ_θ` are no transferred self-intersection maps. -/
theorem not_selfIntersectionMap (hθ : IsGroupLikeExpansion γ θ)
    (h : CarriesSelfIntersectionMap θ μθ) (i : Fin n) :
    ¬CarriesSelfIntersectionMap θ 0 ∧ ¬CarriesSelfIntersectionMap θ (-μθ) := by
  have key := fun {μθ} (h : CarriesSelfIntersectionMap θ μθ) =>
    (selfIntersectionMap_gen_mul_gen hθ h i i i).2.1
  simp only [and_self, if_true] at key
  refine ⟨fun h' => zero_ne_one (key h'), fun h' => ?_⟩
  have e := key h'
  rw [LinearMap.neg_apply, Pi.neg_apply, key h] at e
  norm_num at e

end FurtherTheory.BasedTransfersSanity

end
