import Canon.Lemmas.Bordism.Higher.ZoomStructure
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.AdditionalLemmas.PlanePullback.BoxMap

/-!
# Structures on pullbacks of bordisms

A bordism with a structure on its tangent bundle is pulled back along a smooth family of maps of the
box coordinates. The derivative of the maps need not identify the tangent spaces, so it is corrected
along a field of tangent vectors, and then the structure is pulled back too.

## Main definitions

* `AdditionalLemmas.strPullback`: the structure pulled back along a map of vertical tangent bundles.
* `AdditionalLemmas.shear`: the map of graphs given by a map of boxes and its correction.
* `AdditionalLemmas.IsField`: the fields of tangent vectors for the corrections.

## Main results

* `AdditionalLemmas.exists_graphInf_eq`: the pullback of a structured bordism, given by its graph.
* `AdditionalLemmas.exists_isField`: there are fields for the corrections.
-/

open Set HigherBord Bundle AdditionalLemmas.PBordSegal
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

variable {r n d l l' : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The pullback of a structure**: a structured family of bordisms gives a structure to every
family with a continuous map to it and injective maps of the vertical tangent spaces. -/
def strPullback (σ : StrSimplex F E r n d k l) (τ : PBordSimplex r n d k' l') {φ : τ.M → σ.M}
    (hφ : Continuous φ) {A : ∀ x : τ.M, verticalSpace τ.M x →ₗ[ℝ] verticalSpace σ.M (φ x)}
    (hA : ∀ x, Function.Injective (A x))
    (hAc : Continuous fun q : verticalBundle τ.M => (A ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).1) :
    StrSimplex F E r n d k' l' :=
  StrSimplex.ofContinuous τ (σ.base ∘ φ) (σ.continuous_base.comp hφ)
    (fun x => (LinearEquiv.ofInjectiveOfFinrankEq (A x) (hA x)
      ((τ.finrank_verticalSpace x.2).trans (σ.finrank_verticalSpace (φ x).2).symm)).trans
        (σ.triv (φ x)))
    (σ.continuous_triv.comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp (hφ.comp ((continuous_fst.comp
        continuous_subtype_val).subtype_mk _))).prodMk hAc)
      fun q => ⟨(φ _).2, (A ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).2⟩))

/-- The derivative of a smooth family of maps of the box coordinates is continuous. -/
theorem IsBoxMap.continuous_fderiv {I : ∀ j, IntSimplex (k j) l} {K : ∀ j, IntSimplex (k' j) l}
    {ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ} (h : IsBoxMap I K ψ) :
    Continuous fun z : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) =>
      fderiv ℝ (ψ · z.1.2) z.1.1 z.2 := by
  obtain ⟨G, hG, hGψ⟩ := h.smooth
  refine (((hG.continuous_fderiv (by simp)).comp (g := fderiv ℝ G)
    (f := fun z : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => (z.1.1, z.1.2.1))
    (by fun_prop)).clm_apply (g := fun z => (z.2, 0)) (by fun_prop)).congr fun z => ?_
  exact fderiv_box hG hGψ _ _ _

/-- The inclusion into the space of sequences is linear. -/
theorem extendZero_add_smul (v w : (Fin r → ℝ) × (Fin d → ℝ)) (a : ℝ) :
    (extendZero r (v + a • w).1, (v + a • w).2) =
      (extendZero r v.1, v.2) + a • (extendZero r w.1, w.2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i < r <;> simp [extendZero, h]

section Graph

/-- The map of graphs given by the maps `ψ` of the box coordinates, with their derivatives
corrected by the multiples `μ` of the field `ε`. -/
def shear (ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ)
    (μ : (Fin d → ℝ) → ExtSimplex l → (Fin d → ℝ) →L[ℝ] ℝ)
    (ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)) (z : GraphInf F E d l) :
    GraphInf F E d 0 :=
  (((z.1.1.1, ψ z.1.1.2.1 z.1.1.2.2, ExtSimplex.vertex 0),
    (z.1.2.1, fderiv ℝ (ψ · z.1.1.2.2) z.1.1.2.1 z.1.2.2) +
      μ z.1.1.2.1 z.1.1.2.2 z.1.2.2 • ε (z.1.1.1, ψ z.1.1.2.1 z.1.1.2.2)), z.2)

variable {σ : StrSimplex F E r n d k 0} {K : ∀ j, IntSimplex (k' j) l}
  {ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ}
  {μ : (Fin d → ℝ) → ExtSimplex l → (Fin d → ℝ) →L[ℝ] ℝ}
  {ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)} {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)}
  {i : Fin d}

/-- **The pullback of a structured bordism** along a family of maps of boxes, given by its graph.
The derivatives of the maps, corrected along a field of tangent vectors, have to be injective. -/
theorem exists_graphInf_eq (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1)
    (hε : ∀ x : σ.M, ε (extendZero r x.1.1, x.1.2.1) = (extendZero r (ξ x).1, (ξ x).2))
    (h : IsBoxMap (fun j => (σ.I j).spatial fun _ => 0) K ψ)
    (hμ : Continuous fun z : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => μ z.1.1 z.1.2 z.2)
    (hinj : ∀ z ∈ boxFamily K, ∀ u c : Fin d → ℝ, c i = 1 →
      fderiv ℝ (ψ · z.2) z.1 u + μ z.1 z.2 u • c = 0 → u = 0) :
    ∃ τ : StrSimplex F E r n d k' l, τ.I = K ∧
      τ.graphInf = {z | z.1.1.2 ∈ boxFamily K ∧ shear ψ μ ε z ∈ σ.graphInf} := by
  let τ := boxPullback (σ.toPBordSimplex.spatial fun _ => 0) h
  let φ : τ.M → σ.M := fun x => ⟨Total.map (fun _ => 0) (boxTotal ψ x.1), x.2.2⟩
  have hφ : Continuous φ := ((Total.continuous_map _).comp
    ((continuous_boxTotal h).comp continuous_subtype_val)).subtype_mk _
  let A' : τ.M → ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) := fun x =>
    LinearMap.prodMap LinearMap.id (fderiv ℝ (ψ · x.1.2.2) x.1.2.1).toLinearMap +
      ((μ x.1.2.1 x.1.2.2).toLinearMap.comp (LinearMap.snd ℝ _ _)).smulRight (ξ (φ x))
  have hA' : ∀ x v, A' x v = (v.1, fderiv ℝ (ψ · x.1.2.2) x.1.2.1 v.2) +
      μ x.1.2.1 x.1.2.2 v.2 • ξ (φ x) := fun x v => rfl
  have mem : ∀ (x : τ.M) v, v ∈ verticalSpace τ.M x ↔ A' x v ∈ verticalSpace σ.M (φ x) :=
    fun x v => by
      rw [hA', Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ (hξ (φ x)).1)]
      exact (mem_verticalSpace_boxPreimage _ h x.2).trans
        (iff_of_eq (congrArg (_ ∈ ·) (σ.toPBordSimplex.verticalSpace_spatial _ _ x.2.2)))
  have hAc : Continuous fun q : verticalBundle τ.M => A' ⟨q.1.1, q.2.1⟩ q.1.2 := by
    have h₁ : Continuous fun q : verticalBundle τ.M => (q.1.1.2, q.1.2.2) := by fun_prop
    exact ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (h.continuous_fderiv.comp h₁)).add ((hμ.comp h₁).smul (hξc.comp (hφ.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))))
  let τ' := strPullback σ τ hφ (A := fun x => (A' x).restrict fun v => (mem x v).1)
    (fun x => (injective_iff_map_eq_zero _).2 fun v hv => by
      have hv : A' x v = 0 := congrArg Subtype.val hv
      have h₂ : v.1.2 = 0 := hinj _ x.2.1 _ _ (hξ (φ x)).2 (congrArg Prod.snd hv)
      have h₁ := congrArg Prod.fst hv
      rw [hA', h₂, map_zero, map_zero, zero_smul, add_zero] at h₁
      exact Subtype.ext (Prod.ext h₁ h₂)) hAc
  -- the map of graphs, on the graph
  have key : ∀ (x : τ.M) v (e : TotalSpace F E),
      shear ψ μ ε ((x.1.toInf, (extendZero r v.1, v.2)), e) =
        (((φ x).1.toInf, (extendZero r (A' x v).1, (A' x v).2)), e) := fun x v e => by
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) ?_) rfl
    rw [hA', extendZero_add_smul, ← hε]
    rfl
  refine ⟨τ', rfl, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    refine ⟨hx.1, ⟨(φ ⟨x, hx⟩, A' ⟨x, hx⟩ v), (φ _).2, (mem ⟨x, hx⟩ v).1 hv⟩, ?_⟩
    exact (key ⟨x, hx⟩ v _).symm
  · rintro ⟨hz, ⟨⟨y, w⟩, hy, hw⟩, hq⟩
    obtain ⟨⟨⟨z₀, z₁⟩, z₂⟩, e⟩ := z
    obtain rfl : extendZero r y.1 = z₀ := congrArg (fun z => z.1.1.1) hq
    have hy₁ : y.2.1 = ψ z₁.1 z₁.2 := congrArg (fun z => z.1.1.2.1) hq
    have hyx : Total.map (fun _ => 0) (boxTotal ψ (y.1, z₁)) = y :=
      Prod.ext rfl (Prod.ext hy₁.symm (Subsingleton.elim _ _))
    have hx : (y.1, z₁) ∈ τ.M := ⟨hz, hyx.symm ▸ hy⟩
    have hφx : φ ⟨(y.1, z₁), hx⟩ = ⟨y, hy⟩ := Subtype.ext hyx
    have hw₁ : (extendZero r w.1, w.2) = (z₂.1, fderiv ℝ (ψ · z₁.2) z₁.1 z₂.2) +
        μ z₁.1 z₁.2 z₂.2 • (extendZero r (ξ ⟨y, hy⟩).1, (ξ ⟨y, hy⟩).2) := by
      rw [← hε, hy₁]
      exact congrArg (fun z => z.1.2) hq
    let v : (Fin r → ℝ) × (Fin d → ℝ) := (w.1 - μ z₁.1 z₁.2 z₂.2 • (ξ ⟨y, hy⟩).1, z₂.2)
    have hv : A' ⟨(y.1, z₁), hx⟩ v = w := by
      rw [hA', hφx]
      exact Prod.ext (sub_add_cancel _ _) (congrArg Prod.snd hw₁).symm
    have hv' : A' ⟨(y.1, z₁), hx⟩ v ∈ verticalSpace σ.M (φ ⟨(y.1, z₁), hx⟩) := by
      rw [hv, hφx]
      exact hw
    refine ⟨⟨((y.1, z₁), v), hx, (mem ⟨_, hx⟩ v).2 hv'⟩, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_
    · have h₁ := congrArg Prod.fst (extendZero_add_smul w (ξ ⟨y, hy⟩) (-μ z₁.1 z₁.2 z₂.2))
      have h₂ := congrArg Prod.fst hw₁
      simp only [neg_smul, ← sub_eq_add_neg, Prod.fst_sub, Prod.smul_fst, Prod.fst_add] at h₁ h₂
      exact h₁.trans ((congrArg (· - _) h₂).trans (add_sub_cancel_right _ _))
    · exact (σ.total_congr (q := ⟨(_, _), (φ _).2, hv'⟩) (Prod.ext hyx hv)).trans
        (congrArg Prod.snd hq)

/-- The pullbacks of the structured bordism `f` along maps of boxes, corrected along the field `ε`
whose `i`-th entry is `1`, are structured bordisms. -/
def IsField (f : StableStrSimplex F E n d k 0) (i : Fin d)
    (ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)) : Prop :=
  ∀ ⦃l : ℕ⦄ ⦃k' : Fin d → ℕ⦄ ⦃K : ∀ j, IntSimplex (k' j) l⦄
    ⦃ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ⦄
    ⦃μ : (Fin d → ℝ) → ExtSimplex l → (Fin d → ℝ) →L[ℝ] ℝ⦄,
    IsBoxMap (fun j => (f.1.1 j).spatial fun _ => 0) K ψ →
    (Continuous fun z : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => μ z.1.1 z.1.2 z.2) →
    (∀ z ∈ boxFamily K, ∀ u c : Fin d → ℝ, c i = 1 →
      fderiv ℝ (ψ · z.2) z.1 u + μ z.1 z.2 u • c = 0 → u = 0) →
    ∃ (r : ℕ) (τ : StrSimplex F E r n d k' l), τ.I = K ∧
      τ.graphInf = {z | z.1.1.2 ∈ boxFamily K ∧ shear ψ μ ε z ∈ f.1.2}

/-- A structured bordism with a single interval in the direction `i` has a field along which its
pullbacks can be corrected. -/
theorem exists_isField (f : StableStrSimplex F E n d k 0) (hi : k i = 0) : ∃ ε, IsField f i ε := by
  classical
  obtain ⟨r, σ, hI, hS⟩ := f.2
  unfold IsField
  rw [← hI, ← hS]
  obtain ⟨ξ, hξ⟩ := σ.exists_vertical hi
  refine ⟨fun y => if h : ((fun j : Fin r => y.1 j), y.2, ExtSimplex.vertex 0) ∈ σ.M then
    (extendZero r (ξ ⟨_, h⟩).1, (ξ ⟨_, h⟩).2) else 0, fun _ _ _ _ _ h hμ hinj =>
      ⟨r, exists_graphInf_eq ξ.continuous hξ (fun x => ?_) h hμ hinj⟩⟩
  have hx : ((fun j : Fin r => extendZero r x.1.1 j), x.1.2.1, ExtSimplex.vertex 0) = x.1 :=
    Prod.ext (funext fun j => by simp [extendZero]) (Prod.ext rfl (Subsingleton.elim _ _))
  rw [dif_pos (hx.symm ▸ x.2), show (⟨_, hx.symm ▸ x.2⟩ : σ.M) = x from Subtype.ext hx]

end Graph

end AdditionalLemmas
