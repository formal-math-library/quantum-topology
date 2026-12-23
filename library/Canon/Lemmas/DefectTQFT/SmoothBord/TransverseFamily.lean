/-
Families of functions on a bordism whose largest members give a stratified bordism.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Collar
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Frontier
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Manifold
import Canon.Lemmas.DefectTQFT.SmoothBord.SmallCollars

/-!
# Transverse families of functions on a bordism

Let smooth functions on an oriented bordism be given such that the differentials of the largest ones
are affinely independent and which along the collars, near the ends, are given functions on the
ends. Then the strata of the largest functions make it a stratified bordism.

## Main definitions

* `OrientedStratified.Closed.ofLargest`: the stratified manifold of functions on a closed manifold.
* `BordismB.IsTransverseFamily`: the condition on functions on a bordism.

## Main results

* `BordismB.IsTransverseFamily.eventually_isCollared`: along low collars the strata are products.
* `BordismB.IsTransverseFamily.isFrontierFinite`: the frontier and finiteness conditions.
-/

open Set Filter Topology MaximalAtlas Manifold
open scoped Manifold ContDiff

noncomputable section

universe u v v₁ v₂

namespace OrientedStratified

theorem affineIndependent_largest {V P : Type*} [Fintype V] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {b : V → ℝ} {g : V → P}
    (h : AffineIndependent ℝ fun v : {v // ∀ w, b w ≤ b v} => g v) :
    AffineIndependent ℝ fun v : largest b => g v :=
  h.comp_embedding ⟨fun v : largest b => (⟨v.1, mem_largest.1 v.2⟩ : {v // ∀ w, b w ≤ b v}),
    fun _ _ h => Subtype.ext (congrArg (fun u : {v // ∀ w, b w ≤ b v} => u.1) h)⟩

theorem affineIndependent_mfderiv_comp {E E' H H' M N ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M} (hf : MDifferentiableAt I J f x)
    (hs : Function.Surjective (mfderiv I J f x)) {g : ι → N → ℝ}
    (hg : ∀ i, MDifferentiableAt J 𝓘(ℝ, ℝ) (g i) (f x))
    (h : AffineIndependent ℝ (P := E' →L[ℝ] ℝ) fun i => mfderiv J 𝓘(ℝ, ℝ) (g i) (f x)) :
    AffineIndependent ℝ (P := E →L[ℝ] ℝ) fun i => mfderiv I 𝓘(ℝ, ℝ) (fun y => g i (f y)) x := by
  let A : E →L[ℝ] E' := mfderiv I J f x
  let T : (E' →L[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun φ := φ.comp A
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hT : Function.Injective T := fun φ φ' h => ContinuousLinearMap.ext fun w => by
    obtain ⟨u, rfl⟩ := hs w
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) h
  have h1 := h.map' T.toAffineMap hT
  have h2 : ∀ i, (mfderiv I 𝓘(ℝ, ℝ) (fun y => g i (f y)) x : E →L[ℝ] ℝ) =
      T (mfderiv J 𝓘(ℝ, ℝ) (g i) (f x) : E' →L[ℝ] ℝ) := fun i => mfderiv_comp x (hg i) hf
  exact (funext h2) ▸ h1

/-- Smooth functions on a manifold with boundary such that the differentials of the largest ones are
affinely independent, in the interior. -/
theorem isTransverseAt_innerVal {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] {V : Type v} [Fintype V]
    [Nonempty V] {l : X → V → ℝ} (o : Manifold.Orientation (𝓡 n) (InnerManifold n X))
    {x : InnerManifold n X}
    (hl : ∀ᶠ y in 𝓝 (innerVal x), ContMDiffAt (𝓡∂ n) 𝓘(ℝ, V → ℝ) ∞ l y)
    (h : AffineIndependent ℝ (P := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      fun v : {v // ∀ w, l (innerVal x) w ≤ l (innerVal x) v} =>
        mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y => l y v) (innerVal x)) :
    IsTransverseAt (ofOrientation o) (fun x => l (innerVal x)) x := by
  have h2 := isLocalDiffeomorph_innerVal x
  have h3 := affineIndependent_mfderiv_comp (h2.mdifferentiableAt (by simp))
    (h2.mfderivToContinuousLinearEquiv (by simp)).surjective
    (g := fun (v : {v // ∀ w, l (innerVal x) w ≤ l (innerVal x) v}) y => l y v)
    (fun v => (contMDiffAt_pi_space.1 hl.self_of_nhds v).mdifferentiableAt (by simp)) h
  refine isTransverseAt_ofOrientation o ((h2.contMDiffAt.continuousAt.eventually hl).mono
    fun y hy => hy.comp y (isLocalDiffeomorph_innerVal y).contMDiffAt) ?_
  exact affineIndependent_largest (P := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (b := l (innerVal x)) (g := fun v => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => l (innerVal y) v) x) h3

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] {V : Type v} [Fintype V] [LinearOrder V]

/-- A closed manifold with the strata of the largest functions. -/
def Closed.ofLargest (s : ℤˣ) (a : MaximalAtlas (SignedModel.smoothGroupoid (fullSpace n)) M)
    (l : M → V → ℝ) (h : ∀ x, IsTransverseAt a l x) : Closed.{u} n where
  carrier := M
  strat := .ofLargest s a l h
  isFrontierFinite := isFrontierFinite_ofLargest h

end OrientedStratified

namespace BordismB

open OrientedStratified

instance {m : ℕ} (X : ClosedOrientedManifold m) : SecondCountableTopology X.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) _

instance {m : ℕ} {X Y : ClosedOrientedManifold m} (W : BordismB X Y) :
    SecondCountableTopology W.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) _

variable {m : ℕ} {X Y : ClosedOrientedManifold m} {V₁ : Type v₁} {V₂ : Type v₂} {V : Type v}
  [Fintype V₁] [LinearOrder V₁] [Fintype V₂] [LinearOrder V₂] [Fintype V] [LinearOrder V]

/-- The functions `l` on the bordism `W` are such that the differentials of the largest ones are
independent in the interior, and along the collars near the ends they are the functions `l₁` and
`l₂`, in their order, and zeros. -/
structure IsTransverseFamily (W : BordismB X Y) (l₁ : X.carrier → V₁ → ℝ) (l₂ : Y.carrier → V₂ → ℝ)
    (l : W.carrier → V → ℝ) : Prop where
  isTransverseAt : ∀ x,
    IsTransverseAt (ofOrientation (innerOrientation W.orientation)) (fun x => l (innerVal x)) x
  exists_inCollar : ∃ e : V₁ → V, StrictMono e ∧ ∃ δ > 0, ∀ p, p.1.1 0 < δ →
    l (W.inCollar p) = Function.extend e (l₁ p.2) 0
  exists_outCollar : ∃ e : V₂ → V, StrictMono e ∧ ∃ δ > 0, ∀ p, p.1.1 0 < δ →
    l (W.outCollar p) = Function.extend e (l₂ p.2) 0
  exists_pos_in : ∀ x, ∃ v, 0 < l₁ x v
  exists_pos_out : ∀ y, ∃ v, 0 < l₂ y v

variable {W : BordismB X Y} {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ}
    {l : W.carrier → V → ℝ}

theorem lowCollar_apply_eq {Z P B : Type*} {c : EuclideanHalfSpace 1 × Z → P} {l : P → B}
    {l' : Z → B} {ε δ : ℝ} (hδ : 0 < δ) (hl : ∀ p, p.1.1 0 < ε → l (c p) = l' p.2)
    {p : Z × (Ici 0 : Set ℝ)} (hp : (p.2 : ℝ) < min (δ / 4) ε) :
    l (lowCollar c δ p) = l' p.1 := by
  rw [lowCollar_of_le hδ (hp.le.trans (min_le_left _ _))]
  exact hl _ ((halfLineCoord_mk_of_nonneg p.2.2).trans_lt (hp.trans_le (min_le_right _ _)))

omit [Fintype V₁] [Fintype V₂] in
/-- Near the incoming end of a low collar the functions are those of the end. -/
theorem IsTransverseFamily.exists_lowInCollar (h : W.IsTransverseFamily l₁ l₂ l) {δ : ℝ}
    (hδ : 0 < δ) : ∃ e : V₁ → V, StrictMono e ∧ ∃ ε > 0, ∀ p, (p.2 : ℝ) < ε →
      l (lowCollar W.inCollar δ p) = Function.extend e (l₁ p.1) 0 :=
  let ⟨e, he, _, hε, hl⟩ := h.exists_inCollar
  ⟨e, he, _, lt_min (div_pos hδ four_pos) hε, fun _ =>
    lowCollar_apply_eq (l' := fun x => Function.extend e (l₁ x) 0) hδ hl⟩

omit [Fintype V₁] [Fintype V₂] in
/-- Near the outgoing end of a low collar the functions are those of the end. -/
theorem IsTransverseFamily.exists_lowOutCollar (h : W.IsTransverseFamily l₁ l₂ l) {δ : ℝ}
    (hδ : 0 < δ) : ∃ e : V₂ → V, StrictMono e ∧ ∃ ε > 0, ∀ p, (p.2 : ℝ) < ε →
      l (lowCollar W.outCollar δ p) = Function.extend e (l₂ p.1) 0 :=
  let ⟨e, he, _, hε, hl⟩ := h.exists_outCollar
  ⟨e, he, _, lt_min (div_pos hδ four_pos) hε, fun _ =>
    lowCollar_apply_eq (l' := fun x => Function.extend e (l₂ x) 0) hδ hl⟩

/-- Along all sufficiently low collars the strata are products. -/
theorem IsTransverseFamily.eventually_isCollared (h : W.IsTransverseFamily l₁ l₂ l) (s : ℤˣ)
    (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
    (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x) :
    ∀ᶠ δ in 𝓝[>] 0, IsCollared (M := .ofLargest s _ l₁ h₁) (N := .ofLargest s _ l₂ h₂)
      (.ofLargest s _ _ h.isTransverseAt) innerVal (lowCollar W.inCollar δ)
        (lowCollar W.outCollar δ) := by
  obtain ⟨e, he, ε, hε, hin⟩ := h.exists_inCollar
  obtain ⟨e', he', ε', hε', hout⟩ := h.exists_outCollar
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε hε')] with δ ⟨hδ, hδε⟩
  obtain ⟨ψ, hψ⟩ := W.exists_lift_inCollar hδ
  obtain ⟨ψ', hψ'⟩ := W.exists_lift_outCollar hδ
  have ht : ∀ t : ℝ, 0 < t → (halfLineMk (SmoothReparam.shrink δ t)).1 0 < min ε ε' :=
    fun t ht => (halfLineCoord_mk_of_nonneg ((SmoothReparam.shrink_zero hδ).symm.trans_le
      (SmoothReparam.strictMono_shrink hδ ht).le)).trans_lt
        ((SmoothReparam.shrink_lt hδ t).trans_le hδε)
  have ho : ∀ {Z : Type} [TopologicalSpace Z] {q : Z × ℝ}, 0 < q.2 → ∀ᶠ r in 𝓝 q, 0 < r.2 :=
    fun hq => continuous_snd.continuousAt.eventually (lt_mem_nhds hq)
  have h3 : ∀ p : X.carrier × (Ici 0 : Set ℝ), 0 < (p.2 : ℝ) →
      (Stratification.ofLargest s _ l₁ h₁).prodHalf.IsOrientedIsoAt
        (Stratification.ofLargest s _ _ h.isTransverseAt).toHalf (fun q => ψ (q.1, q.2)) p :=
    fun p hp => isOrientedIsoAt_prodHalf_ofLargest h₁ h.isTransverseAt hp (hψ (p.1, p.2) hp).2.1
      (hψ (p.1, p.2) hp).2.2 (keepsLargest_of_extend he (h.exists_pos_in p.1)
        ((ho (q := (p.1, (p.2 : ℝ))) hp).mono fun r hr => by
          rw [(hψ r hr).1]
          exact hin _ ((ht _ hr).trans_le (min_le_left _ _))))
  have h4 : ∀ p : Y.carrier × (Ici 0 : Set ℝ), 0 < (p.2 : ℝ) →
      (Stratification.ofLargest s _ l₂ h₂).prodHalf.rev.IsOrientedIsoAt
        (Stratification.ofLargest s _ _ h.isTransverseAt).toHalf (fun q => ψ' (q.1, q.2)) p :=
    fun p hp => isOrientedIsoAt_rev_prodHalf_ofLargest h₂ h.isTransverseAt hp
      (hψ' (p.1, p.2) hp).2.1 (hψ' (p.1, p.2) hp).2.2 (keepsLargest_of_extend he'
        (h.exists_pos_out p.1) ((ho (q := (p.1, (p.2 : ℝ))) hp).mono fun r hr => by
          rw [(hψ' r hr).1]
          exact hout _ ((ht _ hr).trans_le (min_le_right _ _))))
  exact ⟨isOpenEmbedding_innerVal,
    isOpenEmbedding_lowCollar (N := X.carrier) W.isLocalDiffeomorph_inCollar
      W.injective_inCollar hδ,
    isOpenEmbedding_lowCollar (N := Y.carrier) W.isLocalDiffeomorph_outCollar
      W.injective_outCollar hδ, W.disjoint_range_lowCollar, W.compl_range_innerVal hδ,
    fun p hp => ⟨_, h3 p hp, ((continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hp)).mono fun r hr => (hψ (r.1, r.2) hr).1⟩,
    fun p hp => ⟨_, h4 p hp, ((continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hp)).mono fun r hr => (hψ' (r.1, r.2) hr).1⟩⟩

theorem IsTransverseFamily.exists_isCollared (h : W.IsTransverseFamily l₁ l₂ l) (s : ℤˣ)
    (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
    (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x) :
    ∃ δ > 0, IsCollared (M := .ofLargest s _ l₁ h₁) (N := .ofLargest s _ l₂ h₂)
      (.ofLargest s _ _ h.isTransverseAt) innerVal (lowCollar W.inCollar δ)
        (lowCollar W.outCollar δ) :=
  (eventually_mem_nhdsWithin.and (h.eventually_isCollared s h₁ h₂)).exists

theorem IsTransverseFamily.isFrontierFinite (h : W.IsTransverseFamily l₁ l₂ l) (s : ℤˣ)
    (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
    (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x) :
    (Stratification.ofLargest s _ _ h.isTransverseAt).IsFrontierFinite univ := by
  obtain ⟨δ, hδ, hc⟩ := h.exists_isCollared s h₁ h₂
  refine isFrontierFinite_ofLargest_of_isOpenEmbedding isOpenEmbedding_innerVal (fun w hw => ?_) _
  rcases hc.compl_range.le hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨e, he, ε, hε, hl⟩ := h.exists_lowInCollar hδ
    refine exists_mem_nhds_of_collar (h₁ x) hc.isOpenEmbedding_in
      isOpenEmbedding_innerVal.isEmbedding (fun p => ⟨hc.pos_of_mem_range_in, fun hp => ?_⟩)
      (Finset.image_injective he.injective) hε fun z p hz hp => (congrArg (largest ∘ l) hz).trans
        ((congrArg largest (hl p hp)).trans (largest_extend he.injective (h.exists_pos_in p.1)))
    obtain ⟨φ, -, hφ⟩ := hc.exists_in p hp
    exact ⟨_, hφ.self_of_nhds⟩
  · obtain ⟨e, he, ε, hε, hl⟩ := h.exists_lowOutCollar hδ
    refine exists_mem_nhds_of_collar (h₂ y) hc.isOpenEmbedding_out
      isOpenEmbedding_innerVal.isEmbedding (fun p => ⟨hc.pos_of_mem_range_out, fun hp => ?_⟩)
      (Finset.image_injective he.injective) hε fun z p hz hp => (congrArg (largest ∘ l) hz).trans
        ((congrArg largest (hl p hp)).trans (largest_extend he.injective (h.exists_pos_out p.1)))
    obtain ⟨φ, -, hφ⟩ := hc.exists_out p hp
    exact ⟨_, hφ.self_of_nhds⟩

end BordismB

end
