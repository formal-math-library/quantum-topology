import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# The product of a family of bordisms and a closed manifold is a family of bordisms

The product of a family of dimension `n` with a closed manifold of dimension `e`, embedded by
putting the two factors in disjoint coordinates, is a family of dimension `e + n` with the same
intervals.

A factor in `ℝ^r` is seen in the ambient space with one more coordinate, the barycentric one of
the point, so the embedding uses one further coordinate for it, which vanishes on the product.

## Main results

* `CobordismSingularities.Collar.isSubmersiveOnAt_prod`: submersivity on a product.
* `CobordismSingularities.Collar.exists_pBordSimplex_sum`: the product family, with its vertical
  tangent spaces.
-/

open Bundle Function Set Filter Topology HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

/-! ### Products of submanifolds -/

section Prod

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Local equations of two sets give one of their product, killing exactly the pairs of killed
vectors. -/
theorem exists_isLocalEquation_prod {M₁ : Set E₁} {M₂ : Set E₂} {x₁ : E₁} {x₂ : E₂}
    {c₁ c₂ : ℕ} {F₁ : E₁ → Fin c₁ → ℝ} {F₂ : E₂ → Fin c₂ → ℝ}
    (h₁ : IsLocalEquation M₁ x₁ F₁) (h₂ : IsLocalEquation M₂ x₂ F₂) :
    ∃ H : E₁ × E₂ → Fin (c₁ + c₂) → ℝ, IsLocalEquation (M₁ ×ˢ M₂) (x₁, x₂) H ∧
      ∀ v, fderiv ℝ H (x₁, x₂) v = 0 ↔ fderiv ℝ F₁ x₁ v.1 = 0 ∧ fderiv ℝ F₂ x₂ v.2 = 0 := by
  obtain ⟨hs₁, ho₁, U₁, hU₁, hx₁, hM₁⟩ := h₁
  obtain ⟨hs₂, ho₂, U₂, hU₂, hx₂, hM₂⟩ := h₂
  let e : ((Fin c₁ → ℝ) × (Fin c₂ → ℝ)) ≃L[ℝ] (Fin (c₁ + c₂) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hd : HasFDerivAt (fun p : E₁ × E₂ ↦ e (F₁ p.1, F₂ p.2))
      ((e : _ →L[ℝ] _).comp (((fderiv ℝ F₁ x₁).comp (ContinuousLinearMap.fst ℝ E₁ E₂)).prod
        ((fderiv ℝ F₂ x₂).comp (ContinuousLinearMap.snd ℝ E₁ E₂)))) (x₁, x₂) :=
    e.hasFDerivAt.comp (x₁, x₂)
      (((hs₁.differentiable (by simp) x₁).hasFDerivAt.comp (x₁, x₂) hasFDerivAt_fst).prodMk
        ((hs₂.differentiable (by simp) x₂).hasFDerivAt.comp (x₁, x₂) hasFDerivAt_snd))
  refine ⟨fun p ↦ e (F₁ p.1, F₂ p.2), ⟨?_, ?_, U₁ ×ˢ U₂, hU₁.prod hU₂, ⟨hx₁, hx₂⟩, ?_⟩, ?_⟩
  · exact e.contDiff.comp ((hs₁.comp contDiff_fst).prodMk (hs₂.comp contDiff_snd))
  · rw [hd.fderiv]
    intro y
    obtain ⟨a, ha⟩ := ho₁ (e.symm y).1
    obtain ⟨b, hb⟩ := ho₂ (e.symm y).2
    exact ⟨(a, b), by simp [ha, hb]⟩
  · ext ⟨a, b⟩
    have h₁ := Set.ext_iff.1 hM₁ a
    have h₂ := Set.ext_iff.1 hM₂ b
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at h₁ h₂
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff,
      EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
    tauto
  · rw [hd.fderiv]
    intro v
    simp [Prod.mk_eq_zero]

/-- A map that reads only the first factor is submersive on a product when it is submersive on
that factor and the second factor is a submanifold. -/
theorem isSubmersiveOnAt_prod [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] {M₁ : Set E₁}
    {M₂ : Set E₂} {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E₁ →ₗ[ℝ] G}
    {T : Submodule ℝ G} {d₁ d₂ : ℕ} {x₁ : E₁} {x₂ : E₂} (h₁ : IsSubmersiveOnAt d₁ M₁ p T x₁)
    (hx₂ : x₂ ∈ M₂) {c : ℕ} {F : E₂ → Fin c → ℝ} (hF : IsLocalEquation M₂ x₂ F)
    (hc : c + d₂ = Module.finrank ℝ E₂) :
    IsSubmersiveOnAt (d₂ + d₁) (M₁ ×ˢ M₂) (p ∘ₗ LinearMap.fst ℝ E₁ E₂) T (x₁, x₂) := by
  obtain ⟨hx₁, c₁, F₁, hc₁, hF₁, hmaps, hT⟩ := h₁
  obtain ⟨H, hH, hker⟩ := exists_isLocalEquation_prod hF₁ hF
  refine ⟨⟨hx₁, hx₂⟩, c₁ + c, H, ?_, hH, fun v hv ↦ hmaps _ ((hker v).1 hv).1, fun w hw ↦ ?_⟩
  · rw [Module.finrank_prod]
    omega
  · obtain ⟨a, ha, hpa⟩ := hT w hw
    exact ⟨(a, 0), (hker _).2 ⟨ha, map_zero _⟩, hpa⟩

/-- The tangent space of a product of submanifolds is the product of the tangent spaces. -/
theorem mem_tangentSpace_prod [CompleteSpace E₁] [CompleteSpace E₂] {M₁ : Set E₁}
    {M₂ : Set E₂} {x₁ : E₁} {x₂ : E₂} (hx₁ : x₁ ∈ M₁) (hx₂ : x₂ ∈ M₂) {c₁ c₂ : ℕ}
    {F₁ : E₁ → Fin c₁ → ℝ} {F₂ : E₂ → Fin c₂ → ℝ} (h₁ : IsLocalEquation M₁ x₁ F₁)
    (h₂ : IsLocalEquation M₂ x₂ F₂) (v : E₁ × E₂) :
    v ∈ tangentSpace (M₁ ×ˢ M₂) (x₁, x₂) ↔
      v.1 ∈ tangentSpace M₁ x₁ ∧ v.2 ∈ tangentSpace M₂ x₂ := by
  obtain ⟨H, hH, hker⟩ := exists_isLocalEquation_prod h₁ h₂
  rw [tangentSpace_eq_ker hH ⟨hx₁, hx₂⟩, tangentSpace_eq_ker h₁ hx₁, tangentSpace_eq_ker h₂ hx₂]
  simpa using hker v

end Prod

/-! ### The embedding in disjoint coordinates -/

section Place

/-- A vector of `ℝ^r` read in the first `N` of the coordinates selected by `ι`. -/
def place (ι : ℕ → ℕ) (r N : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ q : Fin r,
    (if ι q = (i : ℕ) then (1 : ℝ) else 0) • ContinuousLinearMap.proj q

/-- The coordinate `i` of a placed vector is the sum of its coordinates `q` with `ι q = i`. -/
theorem place_apply (ι : ℕ → ℕ) (r N : ℕ) (v : Fin r → ℝ) (i : Fin N) :
    place ι r N v i = ∑ q : Fin r, if ι q = (i : ℕ) then v q else 0 := by
  simp only [place, ite_smul, one_smul, zero_smul, ContinuousLinearMap.pi_apply,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> rfl

variable {ι : ℕ → ℕ} {r N : ℕ}

/-- The placed vector at a selected coordinate. -/
theorem place_apply_mem (hι : Injective ι) (v : Fin r → ℝ) (i : Fin N) (q : Fin r)
    (hq : ι q = (i : ℕ)) : place ι r N v i = v q := by
  rw [place_apply, Finset.sum_eq_single q]
  · rw [if_pos hq]
  · intro b _ hb
    exact if_neg fun h ↦ hb (Fin.ext (hι (h.trans hq.symm)))
  · exact fun h ↦ absurd (Finset.mem_univ q) h

/-- The placed vector away from the selected coordinates. -/
theorem place_apply_notMem (v : Fin r → ℝ) (i : Fin N) (h : ∀ q : Fin r, ι q ≠ (i : ℕ)) :
    place ι r N v i = 0 := by
  rw [place_apply]
  exact Finset.sum_eq_zero fun q _ ↦ if_neg (h q)

/-- When the coordinates fit, placing is `push`. -/
theorem extendZero_place (hι : Injective ι) (hN : ∀ q, q < r → ι q < N) (v : Fin r → ℝ) :
    extendZero N (place ι r N v) = push ι (extendZero r v) := by
  funext i
  by_cases h : ∃ q, ι q = i
  · obtain ⟨q, rfl⟩ := h
    rw [push, hι.extend_apply]
    by_cases hq : q < r
    · simp only [extendZero, dif_pos hq, dif_pos (hN q hq)]
      exact place_apply_mem hι v ⟨ι q, hN q hq⟩ ⟨q, hq⟩ rfl
    · simp only [extendZero, dif_neg hq]
      split_ifs with hi
      · refine place_apply_notMem v _ fun q' hq' ↦ hq ?_
        rw [← hι hq']
        exact q'.2
      · rfl
  · rw [push, extend_apply' _ _ _ h]
    simp only [extendZero, Pi.zero_apply]
    split_ifs with hi
    · exact place_apply_notMem v _ fun q hq ↦ h ⟨q, hq⟩
    · rfl

end Place

/-! ### The sum in disjoint coordinates -/

section Sum

variable {ι L : ℕ → ℕ} {r₁ r₂ N : ℕ}

/-- The coordinates of `x` selected by `ι`, zero beyond `N`. -/
def readBack (ι : ℕ → ℕ) (r N : ℕ) (x : Fin N → ℝ) : Fin r → ℝ := fun q ↦ extendZero N x (ι q)

/-- Reading back is continuous. -/
theorem continuous_readBack (ι : ℕ → ℕ) (r N : ℕ) : Continuous (readBack ι r N) := by
  refine continuous_pi fun q ↦ ?_
  by_cases h : ι q < N
  · simpa [readBack, extendZero, h] using continuous_apply (⟨ι q, h⟩ : Fin N)
  · simpa [readBack, extendZero, h] using continuous_const

/-- Reading back is additive. -/
theorem readBack_map_add (ι : ℕ → ℕ) (r N : ℕ) (x y : Fin N → ℝ) :
    readBack ι r N (x + y) = readBack ι r N x + readBack ι r N y := funext fun q ↦ by
  by_cases h : ι q < N <;> simp [readBack, extendZero, h]

/-- Reading back commutes with scalars. -/
theorem readBack_map_smul (ι : ℕ → ℕ) (r N : ℕ) (a : ℝ) (x : Fin N → ℝ) :
    readBack ι r N (a • x) = a • readBack ι r N x := funext fun q ↦ by
  by_cases h : ι q < N <;> simp [readBack, extendZero, h]

/-- The first summand is read back. -/
theorem readBack_add (hι : Injective ι) (hd : Disjoint (range ι) (range L))
    (hN : ∀ q, q < r₁ → ι q < N) (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) :
    readBack ι r₁ N (place ι r₁ N a + place L r₂ N b) = a := funext fun q ↦ by
  rw [readBack, extendZero, dif_pos (hN q q.2), Pi.add_apply,
    place_apply_mem hι a ⟨ι q, hN q q.2⟩ q rfl,
    place_apply_notMem b ⟨ι q, hN q q.2⟩
      (fun q' h ↦ Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', h⟩), add_zero]

/-- The sum extended by zero is the sum of the pushes. -/
theorem extendZero_place_add (hι : Injective ι) (hL : Injective L)
    (hN : ∀ q, q < r₁ → ι q < N) (hN' : ∀ q, q < r₂ → L q < N) (a : Fin r₁ → ℝ)
    (b : Fin r₂ → ℝ) :
    extendZero N (place ι r₁ N a + place L r₂ N b) =
      push ι (extendZero r₁ a) + push L (extendZero r₂ b) := by
  rw [← extendZero_place hι hN, ← extendZero_place hL hN']
  funext i
  simp only [extendZero, Pi.add_apply]
  split_ifs <;> simp

end Sum

/-! ### The product of families -/

section Family

variable {d l r₁ r₂ e n B : ℕ} {k : Fin d → ℕ} {ι L : ℕ → ℕ}

/-- The last coordinate of a point over the point. -/
theorem apply_zero_eq_one (b : Total r₂ 0 0) : b.2.2.1 0 = 1 := by
  simpa using b.2.2.2

/-- Points over the point are determined by their positions. -/
theorem total_ext_zero {a b : Total r₂ 0 0} (h : a.1 = b.1) : a = b :=
  Prod.ext h (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i ↦ by
    rw [Fin.fin_one_eq_zero i, apply_zero_eq_one a, apply_zero_eq_one b])))

/-- The sum of two sets of points in disjoint coordinates, with the times of the first. -/
def sumSet (ι L : ℕ → ℕ) (B : ℕ) (M : Set (Total r₁ d l)) (P : Set (Total r₂ 0 0)) :
    Set (Total (B + 1) d l) :=
  {x | ∃ a ∈ M, ∃ b ∈ P, x = (place ι r₁ (B + 1) a.1 + place L r₂ (B + 1) b.1, a.2)}

/-- The affine embedding of the product of the ambient spaces, linear part: the barycentric
coordinate of the second factor goes to the last coordinate. -/
def sumLinear (ι L : ℕ → ℕ) (r₁ r₂ B d l : ℕ) :
    Ambient r₁ d l × Ambient r₂ 0 0 →L[ℝ] Ambient (B + 1) d l :=
  (((place ι r₁ (B + 1)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (place L r₂ (B + 1)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
    (((ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).smulRight
        (Pi.single (Fin.last B) (1 : ℝ) : Fin (B + 1) → ℝ))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The linear part adds the placed coordinates and puts the barycentric coordinate of the second
factor last. -/
theorem sumLinear_apply (p : Ambient r₁ d l × Ambient r₂ 0 0) :
    sumLinear ι L r₁ r₂ B d l p = (place ι r₁ (B + 1) p.1.1 + place L r₂ (B + 1) p.2.1 +
      p.2.2.2 0 • Pi.single (Fin.last B) (1 : ℝ), p.1.2) := rfl

/-- The linear part is injective. -/
theorem injective_sumLinear (hι : Injective ι) (hL : Injective L)
    (hd : Disjoint (range ι) (range L)) (hB : ∀ q, q < r₁ → ι q < B)
    (hB' : ∀ q, q < r₂ → L q < B) : Injective (sumLinear ι L r₁ r₂ B d l) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [sumLinear_apply] at hp
  have h1 : place ι r₁ (B + 1) p.1.1 + place L r₂ (B + 1) p.2.1 +
      p.2.2.2 0 • Pi.single (Fin.last B) (1 : ℝ) = 0 := congrArg Prod.fst hp
  have h2 : p.1.2 = 0 := congrArg Prod.snd hp
  have h3 : p.2.2.2 0 = 0 := by
    have h := congrFun h1 (Fin.last B)
    rwa [Pi.add_apply, Pi.add_apply, place_apply_notMem p.1.1 (Fin.last B) (fun q ↦ (hB q q.2).ne),
      place_apply_notMem p.2.1 (Fin.last B) (fun q ↦ (hB' q q.2).ne), add_zero, zero_add,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h
  rw [h3, zero_smul, add_zero] at h1
  have ha := readBack_add hι hd (fun q hq ↦ (hB q hq).trans B.lt_succ_self) p.1.1 p.2.1
  have hb := readBack_add hL hd.symm (fun q hq ↦ (hB' q hq).trans B.lt_succ_self) p.2.1 p.1.1
  rw [add_comm] at hb
  rw [h1] at ha hb
  refine Prod.ext (Prod.ext ?_ h2) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_))
  · rw [← ha]
    exact funext fun q ↦ by simp [readBack, extendZero]
  · rw [← hb]
    exact funext fun q ↦ by simp [readBack, extendZero]
  · exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h3

/-- The affine embedding of the product of the ambient spaces. -/
def sumAffine (ι L : ℕ → ℕ) (r₁ r₂ B d l : ℕ) (p : Ambient r₁ d l × Ambient r₂ 0 0) :
    Ambient (B + 1) d l :=
  sumLinear ι L r₁ r₂ B d l p + (-Pi.single (Fin.last B) (1 : ℝ), 0)

/-- The affine embedding of two points is the sum of their placed coordinates over the first one's
times. -/
theorem sumAffine_apply (a : Total r₁ d l) (b : Total r₂ 0 0) :
    sumAffine ι L r₁ r₂ B d l (a.toAmbient, b.toAmbient) =
      Total.toAmbient ((place ι r₁ (B + 1) a.1 + place L r₂ (B + 1) b.1, a.2) :
        Total (B + 1) d l) := by
  have h : (Total.toAmbient b).2.2 0 = 1 := apply_zero_eq_one b
  rw [sumAffine, sumLinear_apply, h, one_smul]
  refine Prod.ext ?_ ?_
  · exact add_neg_cancel_right _ _
  · exact add_zero _

/-- **The product of a family of bordisms and a closed manifold**, in disjoint coordinates, with
its vertical tangent spaces. -/
theorem exists_pBordSimplex_sum (σ : PBordSimplex r₁ n d k l) (P : PBordSimplex r₂ e 0 ![] 0)
    (hP : IsCompact P.M) (hι : Injective ι) (hL : Injective L)
    (hd : Disjoint (range ι) (range L)) (hB : ∀ q, q < r₁ → ι q < B)
    (hB' : ∀ q, q < r₂ → L q < B) :
    ∃ τ : PBordSimplex (B + 1) (e + n) d k l, τ.I = σ.I ∧ τ.M = sumSet ι L B σ.M P.M ∧
      ∀ a ∈ σ.M, ∀ b ∈ P.M, ∀ v,
        v ∈ verticalSpace τ.M
            ((place ι r₁ (B + 1) a.1 + place L r₂ (B + 1) b.1, a.2) : Total (B + 1) d l) ↔
          ∃ vW ∈ verticalSpace σ.M a, ∃ vE ∈ verticalSpace P.M b,
            v = (place ι r₁ (B + 1) vW.1 + place L r₂ (B + 1) vE.1, vW.2) := by
  have hN : ∀ q, q < r₁ → ι q < B + 1 := fun q hq ↦ (hB q hq).trans B.lt_succ_self
  have hN' : ∀ q, q < r₂ → L q < B + 1 := fun q hq ↦ (hB' q hq).trans B.lt_succ_self
  have hR' : ∀ a b, readBack L r₂ (B + 1) (place ι r₁ (B + 1) a + place L r₂ (B + 1) b) = b :=
    fun a b ↦ (congrArg _ (add_comm _ _)).trans (readBack_add hL hd.symm hN' b a)
  have hinj := injective_sumLinear (d := d) (l := l) hι hL hd hB hB'
  have hΛemb : Topology.IsEmbedding (sumLinear ι L r₁ r₂ B d l) :=
    (LinearMap.isClosedEmbedding_of_injective (f := (sumLinear ι L r₁ r₂ B d l).toLinearMap)
      (LinearMap.ker_eq_bot.2 hinj)).isEmbedding
  have hemb : Topology.IsEmbedding (sumAffine ι L r₁ r₂ B d l) := by
    let o : Ambient (B + 1) d l := (-Pi.single (Fin.last B) (1 : ℝ), 0)
    exact (Homeomorph.addRight o).isEmbedding.comp hΛemb
  have hsm : ContDiff ℝ ∞ (sumAffine ι L r₁ r₂ B d l) :=
    (sumLinear ι L r₁ r₂ B d l).contDiff.add contDiff_const
  have hder : ∀ p, fderiv ℝ (sumAffine ι L r₁ r₂ B d l) p = sumLinear ι L r₁ r₂ B d l :=
    fun p ↦ ((sumLinear ι L r₁ r₂ B d l).hasFDerivAt.add_const _).fderiv
  have himage : Total.toAmbient '' sumSet ι L B σ.M P.M = sumAffine ι L r₁ r₂ B d l ''
      ((Total.toAmbient '' σ.M) ×ˢ (Total.toAmbient '' P.M)) := by
    ext y
    constructor
    · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, sumAffine_apply a b⟩
    · rintro ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨_, ⟨a, ha, b, hb, rfl⟩, (sumAffine_apply a b).symm⟩
  have hnear : ∀ p, ∀ W ∈ 𝓝 p, ∀ᶠ y in 𝓝 (sumAffine ι L r₁ r₂ B d l p),
      y ∈ Total.toAmbient '' sumSet ι L B σ.M P.M → y ∈ sumAffine ι L r₁ r₂ B d l ''
        ((Total.toAmbient '' σ.M) ×ˢ (Total.toAmbient '' P.M) ∩ W) := by
    intro p W hW
    rw [hemb.nhds_eq_comap, mem_comap] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    filter_upwards [hV] with y hy hyM
    rw [himage] at hyM
    obtain ⟨z, hz, rfl⟩ := hyM
    exact ⟨z, ⟨hz, hVW hy⟩, rfl⟩
  have hto : ∀ p, ∀ᶠ z in 𝓝 p, z ∈ (Total.toAmbient '' σ.M) ×ˢ (Total.toAmbient '' P.M) →
      sumAffine ι L r₁ r₂ B d l z ∈ Total.toAmbient '' sumSet ι L B σ.M P.M := fun p ↦
    Eventually.of_forall fun z hz ↦ himage ▸ Set.mem_image_of_mem _ hz
  have hsub : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] {p : Ambient r₁ d l →ₗ[ℝ] G}
      {p' : Ambient (B + 1) d l →ₗ[ℝ] G} {T : Submodule ℝ G}
      (_ : ∀ v, p' (sumLinear ι L r₁ r₂ B d l v) = p v.1) {a : Total r₁ d l}
      {b : Total r₂ 0 0}, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) p T a.toAmbient →
      b ∈ P.M → IsSubmersiveOnAt (e + n + l) (Total.toAmbient '' sumSet ι L B σ.M P.M) p' T
        (Total.toAmbient
          ((place ι r₁ (B + 1) a.1 + place L r₂ (B + 1) b.1, a.2) : Total (B + 1) d l)) := by
    intro G _ _ p p' T hp a b ha hb
    obtain ⟨-, cP, FP, hcP, hFP, -⟩ := P.submersion b hb
    have hbA : b.toAmbient ∈ Total.toAmbient '' P.M := Set.mem_image_of_mem _ hb
    have h := isSubmersiveOnAt_prod (d₂ := e) ha hbA hFP hcP
    rw [← sumAffine_apply a b, add_assoc e]
    exact h.image hsm (by rw [hder]; exact hinj) (hto _) (hnear _)
      (fun v ↦ by rw [hder]; exact hp v)
  refine ⟨
    { I := σ.I
      M := sumSet ι L B σ.M P.M
      subset_box := by
        rintro _ ⟨a, ha, b, -, rfl⟩
        exact σ.subset_box a ha
      isBounded := by
        have h1 := ((σ.isBounded.isCompact_closure.image (place ι r₁ (B + 1)).continuous).prod
          ((hP.image continuous_fst).image (place L r₂ (B + 1)).continuous)).image continuous_add
        refine h1.isBounded.subset ?_
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨(place ι r₁ (B + 1) a.1, place L r₂ (B + 1) b.1),
          ⟨⟨a.1, subset_closure ⟨a, ha, rfl⟩, rfl⟩, ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩⟩, rfl⟩
      isClosed := fun x hx hbox ↦ by
        have hc1 := continuous_readBack ι r₁ (B + 1)
        have hc2 := continuous_readBack L r₂ (B + 1)
        have h1 : ((readBack ι r₁ (B + 1) x.1, x.2) : Total r₁ d l) ∈ closure σ.M :=
          map_mem_closure
            (f := fun x : Total (B + 1) d l ↦
              ((readBack ι r₁ (B + 1) x.1, x.2) : Total r₁ d l))
            ((hc1.comp continuous_fst).prodMk continuous_snd) hx fun y hy ↦ by
            obtain ⟨a, ha, b, -, rfl⟩ := hy
            simpa only [readBack_add hι hd hN] using ha
        have h2 : readBack L r₂ (B + 1) x.1 ∈ Prod.fst '' P.M := by
          rw [← (hP.image continuous_fst).isClosed.closure_eq]
          exact map_mem_closure (f := fun x : Total (B + 1) d l ↦ readBack L r₂ (B + 1) x.1)
            (hc2.comp continuous_fst) hx fun y hy ↦ by
            obtain ⟨a, -, b, hb, rfl⟩ := hy
            exact ⟨b, hb, (hR' _ _).symm⟩
        obtain ⟨b, hb, hb'⟩ := h2
        have h3 : x.1 = place ι r₁ (B + 1) (readBack ι r₁ (B + 1) x.1) +
            place L r₂ (B + 1) (readBack L r₂ (B + 1) x.1) :=
          closure_minimal (t := {x : Total (B + 1) d l |
              x.1 = place ι r₁ (B + 1) (readBack ι r₁ (B + 1) x.1) +
                place L r₂ (B + 1) (readBack L r₂ (B + 1) x.1)})
            (by
              rintro _ ⟨a, -, b, -, rfl⟩
              simp [readBack_add hι hd hN, hR'])
            (isClosed_eq continuous_fst
              (((place ι r₁ (B + 1)).continuous.comp (hc1.comp continuous_fst)).add
                ((place L r₂ (B + 1)).continuous.comp (hc2.comp continuous_fst)))) hx
        refine ⟨(readBack ι r₁ (B + 1) x.1, x.2), σ.isClosed _ h1 hbox, b, hb, ?_⟩
        rw [hb']
        exact Prod.ext h3 rfl
      proper := fun K hK hKc ↦ by
        have hf : Continuous fun p : Total r₁ d l × Total r₂ 0 0 ↦
            ((place ι r₁ (B + 1) p.1.1 + place L r₂ (B + 1) p.2.1, p.1.2) :
              Total (B + 1) d l) :=
          (((place ι r₁ (B + 1)).continuous.comp (continuous_fst.comp continuous_fst)).add
            ((place L r₂ (B + 1)).continuous.comp (continuous_fst.comp continuous_snd))).prodMk
              (continuous_snd.comp continuous_fst)
        convert ((σ.proper K hK hKc).prod hP).image hf using 1
        ext x
        constructor
        · rintro ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
          exact ⟨(a, b), ⟨⟨ha, hx⟩, hb⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hx⟩, hb⟩, rfl⟩
          exact ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
      submersion := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact hsub (fun v ↦ rfl) (σ.submersion a ha) hb
      cut_submersive := by
        rintro i j _ ⟨a, ha, b, hb, rfl⟩ h1 h2
        exact hsub (fun v ↦ rfl) (σ.cut_submersive i j a ha h1 h2) hb }, rfl, rfl, ?_⟩
  intro a ha b hb v
  obtain ⟨-, cP, FP, hcP, hFP, hmaps, -⟩ := P.submersion b hb
  obtain ⟨-, cW, FW, -, hFW, -⟩ := σ.submersion a ha
  have haA : a.toAmbient ∈ Total.toAmbient '' σ.M := Set.mem_image_of_mem _ ha
  have hbA : b.toAmbient ∈ Total.toAmbient '' P.M := Set.mem_image_of_mem _ hb
  obtain ⟨H, hH, -⟩ := exists_isLocalEquation_prod hFW hFP
  have hT := HigherBord.tangentSpace_image hH ⟨haA, hbA⟩ hsm (by rw [hder]; exact hinj)
    (hto _) (hnear _)
  rw [hder, sumAffine_apply a b] at hT
  simp only [verticalSpace, Submodule.mem_comap, hT, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, hpv⟩
    obtain ⟨hp1, hp2⟩ := (mem_tangentSpace_prod haA hbA hFW hFP p).1 hp
    have h3 : p.2.2.2 0 = 0 := by
      have h4 : fderiv ℝ FP b.toAmbient p.2 = 0 := by
        rw [tangentSpace_eq_ker hFP hbA] at hp2
        exact hp2
      simpa [simplexDirection, simplexProj] using hmaps p.2 h4
    rw [ContinuousLinearMap.coe_coe, sumLinear_apply, h3, zero_smul, add_zero] at hpv
    have hv1 : place ι r₁ (B + 1) p.1.1 + place L r₂ (B + 1) p.2.1 = v.1 :=
      congrArg Prod.fst hpv
    have hv2 : p.1.2 = (v.2, 0) := congrArg Prod.snd hpv
    refine ⟨(p.1.1, v.2), ?_, (p.2.1, 0), ?_, Prod.ext hv1.symm rfl⟩
    · change ((p.1.1, v.2, (0 : Fin (l + 1) → ℝ)) : Ambient r₁ d l) ∈ _
      rwa [← hv2]
    · change ((p.2.1, (0 : Fin 0 → ℝ), (0 : Fin 1 → ℝ)) : Ambient r₂ 0 0) ∈ _
      convert hp2 using 1
      exact Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
        (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h3.symm))
  · rintro ⟨vW, hW, vE, hE, rfl⟩
    refine ⟨((vW.1, vW.2, 0), (vE.1, vE.2, 0)),
      (mem_tangentSpace_prod haA hbA hFW hFP _).2 ⟨hW, hE⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, sumLinear_apply]
    simp

end Family

end CobordismSingularities.Collar
