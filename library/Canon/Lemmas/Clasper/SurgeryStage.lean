/-
Surgery along a family of solid tori can be done in two stages.
-/
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold.Orientation.OpensExtend

/-!
# Surgery in stages

Let `κ₁` and `κ₂` be two families of solid tori in an oriented 3-manifold `M` which together
form a tubular neighbourhood of a link, and let `N₁` be obtained from `M` by surgery along the
solid tori `κ₁`.  The complement of the cores of `κ₁` lies in `N₁`, so the solid tori `κ₂` are
solid tori in `N₁` too, and the surgery of `N₁` along them gives the manifold obtained from `M`
by surgery along all the solid tori together.  The same holds for graph claspers: a clasper of
`M` away from the cores of `κ₁` is a clasper of `N₁`, with the image of its framed link.

## Main results

* `Clasper.exists_tube_comp`: the image of some of the solid tori of a tube under a map which is
  an injective local diffeomorphism near them is a tube around a link.
* `Clasper.isOrientedDehnSurgery_of_stages`: two surgeries, the second one along the images of
  solid tori of the first manifold, compose to one surgery.
* `Clasper.IsTubeSurgery.exists_stage`: the embedding of the complement of the cores of the
  first stage, and the surgery along the remaining solid tori in the result of the first stage.
* `Clasper.IsAtlas.mapOn`, `Clasper.GraphClasper.mapOn`, `Clasper.GraphClasper.IsSurgeryTube.mapOn`:
  the image of a graph clasper, and of its solid tori, under a map which is smooth, injective
  and orientation preserving near the clasper.
* `Clasper.isTubeSurgery_sigma_iff`, `Clasper.isTubeSurgery_sigma_map_iff`: the solid tori of a
  family of claspers indexed by a finite set, regrouped.
* `Clasper.exists_stage_family`: a family of disjoint graph claspers after surgery on some of
  them.
-/

open scoped Manifold ContDiff
open Set

universe v w

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N₁ : Type*} [TopologicalSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
  {N₂ : Type*} [TopologicalSpace N₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
  {oM : Manifold.Orientation (𝓡 3) M} {oN₁ : Manifold.Orientation (𝓡 3) N₁}
  {oN₂ : Manifold.Orientation (𝓡 3) N₂}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The image of some of the solid tori of a tube under a map `j` which, on a set `V` that
contains them, is smooth and injective with injective differential, is a tube around a link in
the target of `j`. -/
theorem exists_tube_comp [T2Space N₁] {c c' : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L)
    (f : Fin c' ↪ Fin c) {j : M → N₁} {V : Set M} (hV : ∀ k p, T (f k) p ∈ V)
    (hj : ∀ x ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x) (hinj : InjOn j V)
    (hd : ∀ x ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) j x)) :
    ∃ (L' : Knot.Link (𝓡 3) N₁ c') (T' : Knot.Tube L'), ∀ k, T' k = j ∘ T (f k) := by
  have hL : ∀ k t, L (f k) t ∈ V := fun k t => by
    rw [← T.core]
    exact hV k _
  let L' : Knot.Link (𝓡 3) N₁ c' :=
    { toFun := fun k t => j (L (f k) t)
      contMDiff' := fun k t => (hj _ (hL k t)).comp t (L.contMDiff (f k) t)
      periodic' := fun k t => by
        change j (L (f k) (t + 2 * Real.pi)) = j (L (f k) t)
        rw [L.periodic (f k) t]
      mfderiv_ne_zero' := fun k t h0 => by
        have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ L (f k)) t =
            (mfderiv (𝓡 3) (𝓡 3) j (L (f k) t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L (f k)) t) :=
          mfderiv_comp t ((hj _ (hL k t)).mdifferentiableAt (by simp))
            ((L.contMDiff (f k) t).mdifferentiableAt (by simp))
        refine L.mfderiv_ne_zero (f k) t (ContinuousLinearMap.ext fun v => ?_)
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ L (f k)) t v = 0 := by
          change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => j (L (f k) s)) t v = 0
          rw [h0]
          rfl
        rw [hc] at h1
        exact hd _ (hL k t) (h1.trans (map_zero _).symm)
      injective' := fun i k s t h => by
        obtain ⟨h1, h2⟩ := L.injective (hinj (hL i s) (hL k t) h)
        exact ⟨f.injective h1, h2⟩ }
  exact ⟨L',
    { toFun := fun k => j ∘ T (f k)
      contMDiff' := fun k p => (hj _ (hV k p)).comp p (T.contMDiff (f k) p)
      periodic' := fun k t w => by
        change j (T (f k) (t + 2 * Real.pi, w)) = j (T (f k) (t, w))
        rw [T.periodic]
      mfderiv_injective' := fun k p => by
        rw [mfderiv_comp p ((hj _ (hV k p)).mdifferentiableAt (by simp))
          ((T.contMDiff (f k) p).mdifferentiableAt (by simp))]
        exact (hd _ (hV k p)).comp (T.mfderiv_injective (f k) p)
      injective' := fun i k s t w w' h => by
        obtain ⟨h1, h2⟩ := T.injective (hinj (hV i _) (hV k _) h)
        exact ⟨f.injective h1, h2⟩
      core' := fun k t => by
        change j (T (f k) (t, 0)) = j (L (f k) t)
        rw [T.core] }, fun k => rfl⟩

/-- **Two surgeries compose.**  Let `T` be a tube around a link in `M` whose solid tori are
split by `ε` into two groups, let `T₁` be the tube formed by the first group, and let `e`, `h`,
`r`, `s` be gluing data which present `N₁` as the surgery of `M` along `T₁` with the parallels
as new meridians.  Let `j : M → N₁` agree with `e` on the complement of the first link, and let
`T₂` be a tube in `N₁` whose solid tori are the images under `j` of the second group.  If `N₂`
is obtained from `N₁` by surgery along `T₂`, then it is obtained from `M` by surgery along
`T`. -/
theorem isOrientedDehnSurgery_of_stages [T2Space N₁] {c c₁ c₂ : ℕ}
    {L : Knot.Link (𝓡 3) M c} {T : Knot.Tube L} {L₁ : Knot.Link (𝓡 3) M c₁} {T₁ : Knot.Tube L₁}
    (ε : Fin c ≃ Fin c₁ ⊕ Fin c₂) (hT₁ : ∀ k, T₁ k = T (ε.symm (Sum.inl k)))
    (hTo : T.PreservesOrientation oM)
    {e : L₁.complement → N₁} {h : Fin c₁ → ℝ × ℂ → N₁} {r s : Fin c₁ → ℤ}
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L₁.complement,
      oU.Preserves oM Subtype.val ∧ oU.Preserves oN₁ e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hho : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oN₁ (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * (0 : ℤ) - 1 * r i = 1)
    (hglue : ∀ (i : Fin c₁) (y : L₁.complement) (t u θ : ℝ),
      (y : M) = T₁ i (((1 : ℤ) : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + ((((0 : ℤ) : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {j : M → N₁} (hj : ∀ y : L₁.complement, j y = e y)
    {L₂ : Knot.Link (𝓡 3) N₁ c₂} {T₂ : Knot.Tube L₂}
    (hT₂ : ∀ k, T₂ k = j ∘ T (ε.symm (Sum.inr k)))
    (h₂ : Manifold3.IsOrientedDehnSurgery oN₁ T₂ (fun _ => 0) (fun _ => 1) oN₂) :
    Manifold3.IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN₂ := by
  obtain ⟨hN₂, -, e₂, g, r₂, s₂, he₂, hes₂, ⟨oU₂, hU₂a, hU₂b⟩, hgs, hgo, hcov₂, hdet₂, hglue₂⟩ :=
    h₂
  obtain ⟨oU₁, hU₁a, hU₁b⟩ := heo
  -- the components of the first link and of the second link, in terms of the big link
  have hL₁ : ∀ k t, L₁ k t = L (ε.symm (Sum.inl k)) t := fun k t => by
    rw [← T₁.core, hT₁, T.core]
  have hL₂ : ∀ k t, L₂ k t = j (L (ε.symm (Sum.inr k)) t) := fun k t => by
    rw [← T₂.core, hT₂, Function.comp_apply, T.core]
  -- the second group of components lies in the complement of the first link
  have hmem₁ : ∀ k t, L (ε.symm (Sum.inr k)) t ∈ L₁.complement := fun k t => by
    rw [Knot.Link.mem_complement]
    intro i τ hi
    rw [hL₁] at hi
    have := ε.symm.injective (L.injective hi).1
    cases this
  -- the complement of the big link lies in the complement of the first link
  have hF1 : ∀ y : L.complement, (y : M) ∈ L₁.complement := fun y => by
    rw [Knot.Link.mem_complement]
    intro i τ hi
    rw [hL₁] at hi
    exact (L.mem_complement _).1 y.2 _ _ hi
  have hjinj : InjOn j (L₁.complement : Set M) := fun a ha b hb hab => by
    have h1 := hj ⟨a, ha⟩
    have h2 := hj ⟨b, hb⟩
    simp only at h1 h2
    rw [h1, h2] at hab
    exact congrArg Subtype.val (he.injective hab)
  -- `j` carries the complement of the big link into the complement of the second link
  have hF2 : ∀ y : L.complement, j y ∈ L₂.complement := fun y => by
    rw [Knot.Link.mem_complement]
    intro i τ hi
    rw [hL₂] at hi
    have := hjinj (hmem₁ i τ) (hF1 y) hi
    exact (L.mem_complement _).1 y.2 _ _ this
  -- the new solid tori of the first stage miss the second link
  have hF3 : ∀ i p, h i p ∈ L₂.complement := fun i p => by
    rw [Knot.Link.mem_complement]
    intro k τ hk
    rw [hL₂] at hk
    have hk' : e ⟨_, hmem₁ k τ⟩ = h i p := (hj ⟨_, hmem₁ k τ⟩).symm.trans hk
    obtain ⟨t, w⟩ := p
    by_cases hw : w = 0
    · subst hw
      exact Manifold3.SurgeryData.core_notMem_range he.isInducing (fun i => (hhs i).continuous)
        hglue i t ⟨_, hk'⟩
    · obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
      rw [Manifold3.SurgeryData.apply_exp hglue i t u θ] at hk'
      have h3 : L (ε.symm (Sum.inr k)) τ = T₁ i (((1 : ℤ) : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((0 : ℤ) : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) :=
        congrArg Subtype.val (he.injective hk')
      rw [hT₁, ← T.core] at h3
      exact Complex.exp_ne_zero _ (T.injective h3).2.1.symm
  -- `j` is smooth and preserves orientation on the complement of the first link
  have hjs : ∀ y : L₁.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j y := fun y =>
    Manifold.contMDiffAt_of_eq_on_opens hes hj y
  have hjo : ∀ y : L₁.complement, oM.PreservesAt oN₁ j y := fun y =>
    Manifold.Orientation.preservesAt_of_eq_on_opens hU₁a hU₁b (hes.of_le (by simp)) hj y
  -- an extension of `e₂` to all of `N₁`
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂ : N₁ → N₂, ∀ n : L₂.complement, J₂ n = e₂ n := by
    classical
    refine ⟨fun n => if hn : n ∈ L₂.complement then e₂ ⟨n, hn⟩ else
      g (Classical.choose (not_forall.1 (((L₂.mem_complement n).not).1 hn))) (0, 0), fun n => ?_⟩
    exact dif_pos n.2
  have hJs : ∀ n : L₂.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ J₂ n := fun n =>
    Manifold.contMDiffAt_of_eq_on_opens hes₂ hJ₂ n
  have hJo : ∀ n : L₂.complement, oN₁.PreservesAt oN₂ J₂ n := fun n =>
    Manifold.Orientation.preservesAt_of_eq_on_opens hU₂a hU₂b (hes₂.of_le (by simp)) hJ₂ n
  have hJd : ∀ n : L₂.complement, MDifferentiableAt (𝓡 3) (𝓡 3) J₂ n := fun n =>
    (hJs n).mdifferentiableAt (by simp)
  have hjd : ∀ y : L₁.complement, MDifferentiableAt (𝓡 3) (𝓡 3) j y := fun y =>
    (hjs y).mdifferentiableAt (by simp)
  -- the inclusion of the complement of the big link and its image in the second complement
  let φ : L.complement → L₂.complement := fun y => ⟨j y, hF2 y⟩
  have hφ : Topology.IsOpenEmbedding φ := by
    have hincl : Topology.IsOpenEmbedding
        (fun y : L.complement => (⟨y, hF1 y⟩ : L₁.complement)) :=
      (Topology.IsOpenEmbedding.of_comp_iff _ L₁.complement.2.isOpenEmbedding_subtypeVal).1
        L.complement.2.isOpenEmbedding_subtypeVal
    have h1 : Topology.IsOpenEmbedding ((Subtype.val : L₂.complement → N₁) ∘ φ) := by
      have h2 : (Subtype.val : L₂.complement → N₁) ∘ φ =
          e ∘ fun y : L.complement => (⟨y, hF1 y⟩ : L₁.complement) :=
        funext fun y => hj ⟨y, hF1 y⟩
      rw [h2]
      exact he.comp hincl
    exact (Topology.IsOpenEmbedding.of_comp_iff φ L₂.complement.2.isOpenEmbedding_subtypeVal).1 h1
  have hr : ∀ k, ∃ x, ε.symm x = k := fun k => ⟨ε k, ε.symm_apply_apply k⟩
  refine ⟨hN₂, hTo, fun y => J₂ (j y), fun k => Sum.elim (fun i => J₂ ∘ h i) g (ε k),
    fun k => Sum.elim r r₂ (ε k), fun k => Sum.elim s s₂ (ε k), ?_, ?_,
    ⟨oM.restrictOpens L.complement, oM.restrictOpens_preserves _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (fun y : L.complement => J₂ (j y)) = e₂ ∘ φ := funext fun y => hJ₂ (φ y)
    rw [h1]
    exact he₂.comp hφ
  · intro y
    exact (hJs (φ y)).comp y ((hjs ⟨y, hF1 y⟩).comp y (contMDiff_subtype_val y))
  · intro y
    have h12 : oM.PreservesAt oN₂ (J₂ ∘ j) y :=
      Manifold.Orientation.PreservesAt.comp (f := j) (g := J₂) (x := (y : M)) (hJo (φ y))
        (hjo ⟨y, hF1 y⟩) (hJd (φ y)) (hjd ⟨y, hF1 y⟩)
    exact Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := J₂ ∘ j) (x := y) h12
      (oM.restrictOpens_preserves L.complement y)
      (MDifferentiableAt.comp (y : M) (hJd (φ y)) (hjd ⟨y, hF1 y⟩))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · intro k
    obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.apply_symm_apply, Sum.elim_inl]
      intro p
      exact (hJs ⟨_, hF3 i p⟩).comp p (hhs i p)
    · simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      exact hgs i
  · intro k
    obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.apply_symm_apply, Sum.elim_inl]
      intro p
      exact Manifold.Orientation.PreservesAt.comp (f := h i) (g := J₂) (x := p)
        (hJo ⟨_, hF3 i p⟩) (hho i p) (hJd ⟨_, hF3 i p⟩) ((hhs i p).mdifferentiableAt (by simp))
    · simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      exact hgo i
  · refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ range e₂ ∪ ⋃ i, range (g i) := hcov₂ ▸ mem_univ z
    rcases hz with ⟨n, rfl⟩ | hz
    · have hn : (n : N₁) ∈ range e ∪ ⋃ i, range (h i) := hcov ▸ mem_univ _
      rcases hn with ⟨y, hy⟩ | hn
      · have hyL : (y : M) ∈ L.complement := by
          rw [Knot.Link.mem_complement]
          intro k τ hk
          obtain ⟨i | i, rfl⟩ := hr k
          · exact (L₁.mem_complement _).1 y.2 i τ ((hL₁ i τ).trans hk)
          · refine (L₂.mem_complement _).1 n.2 i τ ?_
            rw [hL₂, hk, ← hy]
            exact hj y
        refine Or.inl ⟨⟨y, hyL⟩, ?_⟩
        have h1 : j (y : M) = n := (hj y).trans hy
        change J₂ (j (y : M)) = e₂ n
        rw [h1]
        exact hJ₂ n
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hn
        refine Or.inr (mem_iUnion.2 ⟨ε.symm (Sum.inl i), p, ?_⟩)
        simp only [Equiv.apply_symm_apply, Sum.elim_inl, Function.comp_apply]
        rw [hp]
        exact hJ₂ n
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hz
      refine Or.inr (mem_iUnion.2 ⟨ε.symm (Sum.inr i), p, ?_⟩)
      simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      exact hp
  · intro k
    obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.apply_symm_apply, Sum.elim_inl]
      exact hdet i
    · simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      exact hdet₂ i
  · intro k y t u θ hy
    obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.apply_symm_apply, Sum.elim_inl, Function.comp_apply] at hy ⊢
      rw [← hT₁] at hy
      have h1 := hglue i ⟨y, hF1 y⟩ t u θ hy
      rw [← h1]
      exact congrArg J₂ (hj ⟨y, hF1 y⟩)
    · simp only [Equiv.apply_symm_apply, Sum.elim_inr] at hy ⊢
      have h1 : ((φ y : L₂.complement) : N₁) = T₂ i (((1 : ℤ) : ℝ) * θ + (s₂ i : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((0 : ℤ) : ℝ) * θ + (r₂ i : ℝ) * t : ℝ) : ℂ) *
            Complex.I)) := by
        rw [hT₂, Function.comp_apply, ← hy]
      rw [← hglue₂ i (φ y) t u θ h1]
      exact hJ₂ (φ y)

/-- **Surgery in stages.**  Let `N₁` be obtained from `M` by surgery along the solid tori `κ₁`.
There is a map `j : M → N₁` which on the complement of the cores of `κ₁` is smooth, injective
and orientation preserving, such that for every further family `κ₂` of solid tori in `M`: if a
manifold `N` is obtained from `M` by surgery along the solid tori of `κ₁` and `κ₂` together,
then `N` is obtained from `N₁` by surgery along the solid tori `j ∘ κ₂ i`. -/
theorem IsTubeSurgery.exists_stage [T2Space N₁] {ι₁ : Type*} {κ₁ : ι₁ → ℝ × ℂ → M}
    (h₁ : IsTubeSurgery oM κ₁ oN₁) :
    ∃ j : M → N₁,
      (∀ x, x ∉ GraphClasper.tubeCores κ₁ →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ oM.PreservesAt oN₁ j x) ∧
      InjOn j (GraphClasper.tubeCores κ₁)ᶜ ∧
      ∀ {ι₂ : Type v} {N : Type w} [TopologicalSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        {oN : Manifold.Orientation (𝓡 3) N} (κ₂ : ι₂ → ℝ × ℂ → M),
        IsTubeSurgery oM (Sum.elim κ₁ κ₂) oN → IsTubeSurgery oN₁ (fun i => j ∘ κ₂ i) oN := by
  obtain ⟨c₁, e₁, L₁, T₁, hT₁, -, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ :=
    h₁
  obtain ⟨j, hj⟩ : ∃ j : M → N₁, ∀ y : L₁.complement, j y = e y := by
    classical
    exact ⟨fun x => if hx : x ∈ L₁.complement then e ⟨x, hx⟩ else
      h (Classical.choose (not_forall.1 (((L₁.mem_complement x).not).1 hx))) (0, 0),
      fun y => dif_pos y.2⟩
  have hset : ∀ x, x ∉ GraphClasper.tubeCores κ₁ ↔ x ∈ L₁.complement := by
    intro x
    rw [Knot.Link.mem_complement, GraphClasper.tubeCores, mem_iUnion]
    constructor
    · rintro hx i t hi
      refine hx ⟨e₁ i, t, ?_⟩
      rw [← hi, ← T₁.core, hT₁]
    · rintro hx ⟨i, t, hi⟩
      refine hx (e₁.symm i) t ?_
      rw [← T₁.core, hT₁, Equiv.apply_symm_apply]
      exact hi
  have hjs : ∀ y : L₁.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j y := fun y =>
    Manifold.contMDiffAt_of_eq_on_opens hes hj y
  have hjo : ∀ y : L₁.complement, oM.PreservesAt oN₁ j y := fun y => by
    obtain ⟨oU, hUa, hUb⟩ := heo
    exact Manifold.Orientation.preservesAt_of_eq_on_opens hUa hUb (hes.of_le (by simp)) hj y
  have hjinj : InjOn j (L₁.complement : Set M) := fun a ha b hb hab => by
    have h1 := hj ⟨a, ha⟩
    have h2 := hj ⟨b, hb⟩
    simp only at h1 h2
    rw [h1, h2] at hab
    exact congrArg Subtype.val (he.injective hab)
  refine ⟨j, fun x hx => ⟨hjs ⟨x, (hset x).1 hx⟩, hjo ⟨x, (hset x).1 hx⟩⟩,
    fun a ha b hb hab => hjinj ((hset a).1 ha) ((hset b).1 hb) hab, ?_⟩
  intro ι₂ N _ _ _ oN κ₂ hfull
  obtain ⟨c, ε, L, T, hT, hD⟩ := hfull
  have hfin : Finite ι₂ :=
    Finite.of_injective (fun i => ε.symm (Sum.inr i)) (ε.symm.injective.comp Sum.inr_injective)
  obtain ⟨c₂, ⟨ε₂'⟩⟩ := Finite.exists_equiv_fin ι₂
  let ε₂ : Fin c₂ ≃ ι₂ := ε₂'.symm
  let ε' : Fin c ≃ Fin c₁ ⊕ Fin c₂ := ε.trans (Equiv.sumCongr e₁.symm ε₂.symm)
  have hε'l : ∀ k, ε'.symm (Sum.inl k) = ε.symm (Sum.inl (e₁ k)) := fun k => by
    simp [ε']
  have hε'r : ∀ k, ε'.symm (Sum.inr k) = ε.symm (Sum.inr (ε₂ k)) := fun k => by
    simp [ε']
  have hT₁' : ∀ k, T₁ k = T (ε'.symm (Sum.inl k)) := fun k => by
    rw [hε'l, hT, Equiv.apply_symm_apply, Sum.elim_inl, hT₁]
  have hV : ∀ k p, T (ε'.symm (Sum.inr k)) p ∈ L₁.complement := fun k p => by
    rw [Knot.Link.mem_complement]
    intro i τ hi
    rw [← T₁.core, hT₁'] at hi
    have := ε'.symm.injective (T.injective hi).1
    cases this
  obtain ⟨L₂, T₂, hT₂⟩ := exists_tube_comp T
    ⟨fun k => ε'.symm (Sum.inr k), ε'.symm.injective.comp Sum.inr_injective⟩ (j := j)
    (V := (L₁.complement : Set M)) hV (fun x hx => hjs ⟨x, hx⟩) hjinj
    (fun x hx => (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hjo ⟨x, hx⟩)).1)
  have hT₂o : T₂.PreservesOrientation oN₁ := fun k => by
    rw [hT₂]
    intro p
    exact Manifold.Orientation.PreservesAt.comp (f := T (ε'.symm (Sum.inr k))) (g := j) (x := p)
      (hjo ⟨_, hV k p⟩) (hD.2.1 _ p) ((hjs ⟨_, hV k p⟩).mdifferentiableAt (by simp))
      ((T.contMDiff_self _ p).mdifferentiableAt (by simp))
  have hdet₂ : ∀ i : Fin c₂, (fun _ => (0 : ℤ)) i * (fun _ => (0 : ℤ)) i -
      (fun _ => (1 : ℤ)) i * (fun _ => (-1 : ℤ)) i = 1 := fun _ => by simp
  obtain ⟨oN₂, hD₂⟩ := Manifold3.exists_isOrientedDehnSurgery oN₁ T₂ hT₂o hdet₂
  have hcomp := isOrientedDehnSurgery_of_stages ε' hT₁' hD.2.1 he hes heo hhs hho hcov hdet hglue
    hj hT₂ hD₂
  have hdiff := IsTubeSurgery.diffeomorphic (κ := Sum.elim κ₁ κ₂) ⟨c, ε, L, T, hT, hcomp⟩
    ⟨c, ε, L, T, hT, hD⟩
  refine IsTubeSurgery.congr_right ⟨c₂, ε₂, L₂, T₂, fun k => ?_, hD₂⟩ hdiff
  rw [hT₂]
  change j ∘ T (ε'.symm (Sum.inr k)) = j ∘ κ₂ (ε₂ k)
  rw [hε'r, hT, Equiv.apply_symm_apply, Sum.elim_inr]

/-! ### Graph claspers under a map defined near them -/

section MapOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}

/-- The image of an atlas of star charts under a map `j` which, on a set `V` that contains the
charts, is smooth, injective and orientation preserving with values in the interior: the charts
`j ∘ χ c` form an atlas of the images of the pieces, in standard position with respect to every
set `γ'` which `j` pulls back to `γ` on `V`. -/
theorem IsAtlas.mapOn {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {j : M → M'} {V : Set M}
    (hV : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ V)
    (hj : ∀ x ∈ V, ContMDiffAt I I' ∞ j x) (hinj : InjOn j V)
    (hor : ∀ x ∈ V, o.PreservesAt o' j x) (hint : ∀ x ∈ V, j x ∈ I'.interior M')
    (hγ : ∀ x ∈ V, (j x ∈ γ' ↔ x ∈ γ)) :
    IsAtlas o' γ' (fun l => j '' leaf l) (fun d => j '' diskLeaf d) (fun v => j '' node v)
      (fun e => j '' edge e) ends twist (fun c => j ∘ χ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun c p hp => (hj _ (hV c p hp)).comp_contMDiffWithinAt p (h1 c p hp),
    fun c p hp => ⟨hint _ (hV c p hp), ?_⟩, fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => (hinj.eq_iff (hV c p hp) (hV c' p' hp')).trans (h7 c c' p p' hp hp'),
    fun l p hp => (hγ _ (hV (Sum.inl l) p hp)).not.2 (h8 l p hp),
    fun v p hp => (hγ _ (hV (Sum.inr (Sum.inr v)) p hp)).not.2 (h9 v p hp), fun d => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _ (hV c p hp)) (h2 c p hp).2
      ((hj _ (hV c p hp)).mdifferentiableAt (by simp))
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)).mdifferentiableAt (by simp))
  · change j '' leaf l = _
    rw [h3 l, image_image]
    rfl
  · change j '' diskLeaf d = _
    rw [h4 d, image_image]
    rfl
  · change j '' node v = _
    rw [h5 v, image_image]
    rfl
  · change j '' edge (ends x).1 = _
    rw [h6 x, image_image]
    rfl
  · obtain ⟨F, hF1, hF2⟩ := h10 d
    exact ⟨F, hF1, fun p hp => (hγ _ (hV (Sum.inr (Sum.inl d)) p hp)).trans (hF2 p hp)⟩

namespace GraphClasper

/-- The image of a graph clasper under a map `j` which, on a set `V` that contains a
neighbourhood of the clasper carrying its framed link, is smooth, injective and orientation
preserving with values in the interior, as a graph clasper for a set `γ'` which `j` pulls back
to `γ` on `V`.  Its pieces are the images of the pieces. -/
def mapOn (G : GraphClasper o γ) (o' : Manifold.Orientation I' M') (γ' : Set M') (j : M → M')
    (V : Set M) (hG : ∃ N κ, G.IsSurgeryTube N κ ∧ N ⊆ V)
    (hj : ∀ x ∈ V, ContMDiffAt I I' ∞ j x) (hinj : InjOn j V)
    (hor : ∀ x ∈ V, o.PreservesAt o' j x) (hint : ∀ x ∈ V, j x ∈ I'.interior M')
    (hγ : ∀ x ∈ V, (j x ∈ γ' ↔ x ∈ γ)) : GraphClasper o' γ' where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := j '' G.leaf l
  diskLeaf d := j '' G.diskLeaf d
  node v := j '' G.node v
  edge e := j '' G.edge e
  exists_atlas' := by
    obtain ⟨N, κ, ⟨ends, twist, χ, hχ, hN, -⟩, hNV⟩ := hG
    exact ⟨ends, twist, fun c => j ∘ χ c, hχ.mapOn
      (fun c p hp => hNV (hN ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩)) hj hinj hor hint hγ⟩

variable (G : GraphClasper o γ) {j : M → M'} {V : Set M}
  (hG : ∃ N κ, G.IsSurgeryTube N κ ∧ N ⊆ V) (hj : ∀ x ∈ V, ContMDiffAt I I' ∞ j x)
  (hinj : InjOn j V) (hor : ∀ x ∈ V, o.PreservesAt o' j x)
  (hint : ∀ x ∈ V, j x ∈ I'.interior M') (hγ : ∀ x ∈ V, (j x ∈ γ' ↔ x ∈ γ))

/-- The surface of the image of a graph clasper is the image of its surface. -/
theorem carrier_mapOn : (G.mapOn o' γ' j V hG hj hinj hor hint hγ).carrier = j '' G.carrier := by
  simp only [carrier, image_union, image_iUnion]
  rfl

/-- The image of a system of solid tori of a graph clasper under a map `j` as in
`GraphClasper.mapOn` is a system of solid tori of the image of the clasper, in the image of the
neighbourhood. -/
theorem IsSurgeryTube.mapOn {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) (hNV : N ⊆ V) :
    (G.mapOn o' γ' j V ⟨N, κ, h, hNV⟩ hj hinj hor hint hγ).IsSurgeryTube (j '' N)
      (fun x => j ∘ κ x) := by
  obtain ⟨ends, twist, χ, hχ, hN, hκ⟩ := h
  refine ⟨ends, twist, fun c => j ∘ χ c, hχ.mapOn
    (fun c p hp => hNV (hN ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩)) hj hinj hor hint hγ, ?_,
    fun x t w hw => ?_⟩
  · subst hN
    rw [image_iUnion]
    exact iUnion_congr fun c => (image_comp j (χ c) _).symm
  · exact congrArg j (hκ x t w hw)

end GraphClasper

end MapOn

/-! ### Families of graph claspers -/

section Family

/-- Let `a` and `c` be finite sets of indices and `φ` an injection into the indices such that
`c` consists of `a` and of the images of a finite set `s`, which are not in `a`.  Then the
pairs `(k, x)` with `k` in `c` and `x` in the fibre over `k` are, bijectively, the pairs with
`k` in `a` together with the pairs `(i, x)` with `i` in `s` and `x` in the fibre over `φ i`;
a family indexed by the former is carried to the two families indexed by the latter. -/
theorem exists_sigma_sum_equiv {ι ι' : Type*} {β : ι → Type*} {X : Type*} (κ : ∀ i, β i → X)
    (a c : Finset ι) (φ : ι' ↪ ι) (s : Finset ι') (ha : ∀ i ∈ s, φ i ∉ a)
    (hc : ∀ k, k ∈ c ↔ k ∈ a ∨ ∃ i ∈ s, φ i = k) :
    ∃ f : (Σ k : a, β k) ⊕ (Σ i : s, β (φ i)) ≃ Σ k : c, β k,
      ∀ q, κ (f q).1 (f q).2 = Sum.elim (fun p : Σ k : a, β k => κ p.1 p.2)
        (fun p : Σ i : s, β (φ i) => κ (φ p.1) p.2) q := by
  let g : (Σ k : a, β k) ⊕ (Σ i : s, β (φ i)) → Σ k : c, β k :=
    Sum.elim (fun p => ⟨⟨p.1.1, (hc _).2 (Or.inl p.1.2)⟩, p.2⟩)
      (fun p => ⟨⟨φ p.1.1, (hc _).2 (Or.inr ⟨p.1.1, p.1.2, rfl⟩)⟩, p.2⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro (⟨⟨k, hk⟩, x⟩ | ⟨⟨i, hi⟩, x⟩) (⟨⟨k', hk'⟩, x'⟩ | ⟨⟨i', hi'⟩, x'⟩) h
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        have h3 : k = k' := congrArg Subtype.val h1
        subst h3
        have h4 : x = x' := eq_of_heq h2
        subst h4
        rfl
      · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
        have h3 : k = φ i' := congrArg Subtype.val h1
        exact absurd (h3 ▸ hk) (ha i' hi')
      · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
        have h3 : φ i = k' := congrArg Subtype.val h1
        exact absurd (h3 ▸ hk') (ha i hi)
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        have h3 : i = i' := φ.injective (congrArg Subtype.val h1)
        subst h3
        have h4 : x = x' := eq_of_heq h2
        subst h4
        rfl
    · rintro ⟨⟨k, hk⟩, x⟩
      rcases (hc k).1 hk with h | ⟨i, hi, rfl⟩
      · exact ⟨Sum.inl ⟨⟨k, h⟩, x⟩, rfl⟩
      · exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, rfl⟩
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  rintro (p | p) <;> rfl

variable {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- Surgery along the solid tori indexed by the pairs `(k, x)` with `k` in a finite set `c` is
surgery along two families together, when `c` consists of a set `a` and of the images under an
injection `φ` of a finite set `s`, which are not in `a`. -/
theorem isTubeSurgery_sigma_iff {ι ι' : Type*} {β : ι → Type*} (κ : ∀ i, β i → ℝ × ℂ → M)
    (a c : Finset ι) (φ : ι' ↪ ι) (s : Finset ι') (ha : ∀ i ∈ s, φ i ∉ a)
    (hc : ∀ k, k ∈ c ↔ k ∈ a ∨ ∃ i ∈ s, φ i = k) :
    IsTubeSurgery oM (fun p : Σ k : c, β k => κ p.1 p.2) oN ↔
      IsTubeSurgery oM (Sum.elim (fun p : Σ k : a, β k => κ p.1 p.2)
        (fun p : Σ i : s, β (φ i) => κ (φ p.1) p.2)) oN := by
  obtain ⟨f, hf⟩ := exists_sigma_sum_equiv κ a c φ s ha hc
  rw [← isTubeSurgery_reindex_iff f]
  have h : (fun q => (fun p : Σ k : c, β k => κ p.1 p.2) (f q)) =
      Sum.elim (fun p : Σ k : a, β k => κ p.1 p.2)
        (fun p : Σ i : s, β (φ i) => κ (φ p.1) p.2) := funext hf
  rw [h]

/-- Surgery along the solid tori indexed by the pairs `(k, x)` with `k` in a finite set `c` is
surgery along the solid tori indexed by the pairs `(i, x)` with `i` in a finite set `s`, when
`c` is the image of `s` under an injection `φ`. -/
theorem isTubeSurgery_sigma_map_iff {ι ι' : Type*} {β : ι → Type*} (κ : ∀ i, β i → ℝ × ℂ → M)
    (c : Finset ι) (φ : ι' ↪ ι) (s : Finset ι') (hc : ∀ k, k ∈ c ↔ ∃ i ∈ s, φ i = k) :
    IsTubeSurgery oM (fun p : Σ k : c, β k => κ p.1 p.2) oN ↔
      IsTubeSurgery oM (fun p : Σ i : s, β (φ i) => κ (φ p.1) p.2) oN := by
  rw [isTubeSurgery_sigma_iff κ ∅ c φ s (fun i _ => Finset.notMem_empty _)
    (fun k => by rw [hc k]; simp)]
  have he : IsEmpty (Σ k : (∅ : Finset ι), β k) := ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  exact (isTubeSurgery_reindex_iff (oM := oM) (oN := oN)
    (κ := Sum.elim (fun p : Σ k : (∅ : Finset ι), β k => κ p.1 p.2)
      (fun p : Σ i : s, β (φ i) => κ (φ p.1) p.2)) (Equiv.emptySum _ _).symm).symm

/-- **A family of disjoint graph claspers after surgery on some of them.**  Let `S i` be graph
claspers in `M` with solid tori `κ i` around their framed links, inside pairwise disjoint
neighbourhoods `U i`, and let `N₁` be obtained from `M` by surgery along the solid tori of the
claspers with index in a finite set `a`.  Then the claspers `S (φ i)` with index outside `a`,
for an injection `φ` of indices, have images `S' i` in `N₁`, under a map `j` which is continuous
on their neighbourhoods: graph claspers with the same numbers of nodes, leaves and disk-leaves,
with solid tori `κ' i` inside pairwise disjoint neighbourhoods `U' i`.  Whenever a manifold `N`
is obtained from `M` by surgery along the solid tori of the claspers with index in `a` and of
the claspers `S (φ i)` with `i` in a finite set `s`, it is obtained from `N₁` by surgery along
the solid tori of the claspers `S' i` with `i` in `s`. -/
theorem exists_stage_family [T2Space N₁] {ι ι' : Type} (S : ι → GraphClasper oM (∅ : Set M))
    {U : ι → Set M} {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ i, (S i).IsSurgeryTube (U i) (κ i)) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (a : Finset ι) (φ : ι' ↪ ι) (hφ : ∀ i, φ i ∉ a)
    (h₁ : IsTubeSurgery oM (fun p : (Σ i : a, Fin (S i).numEdges × Bool) => κ p.1 p.2) oN₁) :
    ∃ (j : M → N₁) (S' : ι' → GraphClasper oN₁ (∅ : Set N₁)) (U' : ι' → Set N₁)
      (κ' : ∀ i, Fin (S' i).numEdges × Bool → ℝ × ℂ → N₁),
      ContinuousOn j (⋃ i, U (φ i)) ∧
      (∀ i, (S' i).numNodes = (S (φ i)).numNodes ∧ (S' i).numLeaves = (S (φ i)).numLeaves ∧
        (S' i).numDiskLeaves = (S (φ i)).numDiskLeaves ∧
        (S' i).carrier = j '' (S (φ i)).carrier ∧ (S' i).IsSurgeryTube (U' i) (κ' i)) ∧
      Pairwise (fun i j => Disjoint (U' i) (U' j)) ∧
      ∀ (s : Finset ι') (c : Finset ι), (∀ k, k ∈ c ↔ k ∈ a ∨ ∃ i ∈ s, φ i = k) →
        ∀ {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
          [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N},
          IsTubeSurgery oM (fun p : (Σ i : c, Fin (S i).numEdges × Bool) => κ p.1 p.2) oN →
          IsTubeSurgery oN₁ (fun p : (Σ i : s, Fin (S' i).numEdges × Bool) => κ' p.1 p.2) oN := by
  obtain ⟨j, hjs, hjinj, hstage⟩ := h₁.exists_stage
  have hUV : ∀ i, U (φ i) ⊆ (GraphClasper.tubeCores
      (fun p : (Σ i : a, Fin (S i).numEdges × Bool) => κ p.1 p.2))ᶜ := by
    intro i x hx hcore
    obtain ⟨⟨⟨k, hk⟩, y⟩, t, rfl⟩ := mem_iUnion.1 hcore
    have hmem : κ k y (t, 0) ∈ U k := by
      obtain ⟨ends, twist, χ, -, hN, hχκ⟩ := hκ k
      obtain ⟨z, rfl⟩ := ends.surjective y
      rw [hN, hχκ z t 0 (by simp)]
      exact mem_iUnion.2 ⟨_, mem_image_of_mem _
        (slotRot_stdTube_mem_chartDomain_of_norm_le_two z t (by simp))⟩
    exact Set.disjoint_left.1 (hU fun h => hφ i (by rw [h]; exact hk)) hx hmem
  have hint : ∀ x ∈ (GraphClasper.tubeCores
      (fun p : (Σ i : a, Fin (S i).numEdges × Bool) => κ p.1 p.2))ᶜ, j x ∈ (𝓡 3).interior N₁ :=
    fun x _ => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _
  have hγ : ∀ x ∈ (GraphClasper.tubeCores
      (fun p : (Σ i : a, Fin (S i).numEdges × Bool) => κ p.1 p.2))ᶜ,
      (j x ∈ (∅ : Set N₁) ↔ x ∈ (∅ : Set M)) := fun x _ => Iff.rfl
  refine ⟨j, fun i => (S (φ i)).mapOn oN₁ ∅ j _ ⟨U (φ i), κ (φ i), hκ (φ i), hUV i⟩
    (fun x hx => (hjs x hx).1) hjinj (fun x hx => (hjs x hx).2) hint hγ,
    fun i => j '' U (φ i), fun i x => j ∘ κ (φ i) x, fun x hx => ?_, fun i => ⟨rfl, rfl, rfl,
      GraphClasper.carrier_mapOn _ _ _ _ _ _ _, (hκ (φ i)).mapOn _ _ _ _ _ (hUV i)⟩,
    fun i i' hii' => ?_, fun s c hc N _ _ _ oN hfull => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hjs x (hUV i hi)).1.continuousAt.continuousWithinAt
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hjinj (hUV i' hy) (hUV i hx) hxy
    subst h1
    exact Set.disjoint_left.1 (hU (φ.injective.ne hii')) hx hy
  · exact hstage _ ((isTubeSurgery_sigma_iff (fun i => κ i) a c φ s (fun i _ => hφ i) hc).1 hfull)

end Family

end Clasper
