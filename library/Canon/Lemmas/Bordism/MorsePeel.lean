/-
Peeling the lowest critical point off a two-dimensional bordism at a given level, and the
circles of the two levels of an elementary cobordism.
-/
import Canon.Bordism.Elementary
import Canon.Lemmas.Bordism.GenusZero
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Bordism.ModelStep
import Canon.Lemmas.Bordism.MorseGluing
import Canon.Lemmas.Bordism.MorseSlicing
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.Bordism.StateSumFunctor
import Canon.Lemmas.Bordism.EmptyComponents

/-!
# Peeling off the lowest critical point at a given level

Let `f` be an adapted Morse function on a two-dimensional bordism `W` and let `t` be a level
such that exactly one critical point of `f` lies at or below `t`, strictly below it.  Then `W`
is cut along the level `t` into an elementary bordism, the part `f ≤ t`, and a bordism on which
`f` is again an adapted Morse function, the part `t ≤ f`.  The lower part is the disjoint union
of a cylinder and a disc, a cap, a pair of pants or a reversed pair of pants; in particular each
of its components has genus zero and meets one of its ends.

## Main results

* `BordismB.IsElementaryModel.isGenusZero`: the elementary bordisms have genus zero.
* `BordismB.IsGluing.range_right_eq_of_isMorseOn`, `BordismB.IsGluing.criticalSet_comp_right`:
  the image and the critical points of the upper part of a cut at a regular level.
* `BordismB.IsMorseOn.exists_isGluing_of_level`: the cut at a given level above the lowest
  critical point.
* `BordismB.IsMorseOn.isGenusZero_of_subsingleton`: a bordism with an adapted Morse function with
  at most one critical point has genus zero.
* `BordismB.IsElementaryBetween.ncard_add_card`: in an elementary cobordism `f⁻¹ [a, b]` whose
  exceptional component has the form of a bordism from `M'` to `N'`, the number of components of
  the level `b` plus that of `M'` is the number of components of the level `a` plus that of
  `N'`.
* `BordismB.AdaptedMorseFunction.Slicing.card_le_count`: the ends of the exceptional component
  of a slab are among the circles of its two levels.
* `BordismB.AdaptedMorseFunction.Slicing.count_succ_of_isElementaryBetween`: the numbers of
  circles of two consecutive levels of a slicing differ by one, according to the form of the
  slab between them.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

section Components

variable {X : Type*} [TopologicalSpace X]

/-- Inside a connected component of a larger set, the connected components of a subset are
those of its trace on that component. -/
theorem connectedComponentIn_inter_connectedComponentIn {A S : Set X} (hAS : A ⊆ S) {y₀ y : X}
    (hy : y ∈ A) (hyK : y ∈ connectedComponentIn S y₀) :
    connectedComponentIn (A ∩ connectedComponentIn S y₀) y = connectedComponentIn A y := by
  refine Subset.antisymm (connectedComponentIn_mono y inter_subset_left) ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy) (subset_inter (connectedComponentIn_subset A y) ?_)
  rw [connectedComponentIn_eq hyK]
  exact connectedComponentIn_mono y hAS

/-- **Counting the components of a subset along the components of a larger set.**  Let `A` be a
subset of `S` with finitely many connected components.  Suppose that the trace of `A` on the
component of `x` in `S` is the image of a space `Y` under an injective inducing map, and that
the trace of `A` on every other component of `S` is connected and not empty.  Then the number
of components of `A` is the number of components of `Y` plus the number of components of `S`
other than that of `x`. -/
theorem Set.ncard_setOf_connectedComponentIn_eq_add {A S : Set X} (hAS : A ⊆ S) {x : X}
    {Y : Type*} [TopologicalSpace Y] {j : Y → X} (hj : Topology.IsInducing j) (hji : Injective j)
    (hjr : range j = A ∩ connectedComponentIn S x)
    (hcyl : ∀ y ∈ S, y ∉ connectedComponentIn S x →
      (A ∩ connectedComponentIn S y).Nonempty ∧ IsPreconnected (A ∩ connectedComponentIn S y))
    (hfin : {C : Set X | ∃ y ∈ A, C = connectedComponentIn A y}.Finite) :
    {C : Set X | ∃ y ∈ A, C = connectedComponentIn A y}.ncard =
      Nat.card (ConnectedComponents Y) +
        ({K : Set X | ∃ y ∈ S, K = connectedComponentIn S y} \
          {connectedComponentIn S x}).ncard := by
  -- the components of `A` inside the component of `x`
  obtain ⟨F, hF⟩ : ∃ F : Set (Set X),
      F = {C | ∃ y ∈ A ∩ connectedComponentIn S x, C = connectedComponentIn A y} := ⟨_, rfl⟩
  have hFsub : F ⊆ {C : Set X | ∃ y ∈ A, C = connectedComponentIn A y} := by
    rw [hF]
    rintro C ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, rfl⟩
  -- they are the images of the components of `Y`
  have hψ : ∀ m : Y, j '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk m}) =
      connectedComponentIn A (j m) := by
    intro m
    have hm : j m ∈ A ∩ connectedComponentIn S x := hjr ▸ mem_range_self m
    rw [connectedComponents_preimage_singleton,
      Manifold.image_connectedComponent_eq_connectedComponentIn hj m, hjr]
    exact connectedComponentIn_inter_connectedComponentIn hAS hm.1 hm.2
  have hFcard : F.ncard = Nat.card (ConnectedComponents Y) := by
    have hrange : F = range fun c : ConnectedComponents Y =>
        j '' (ConnectedComponents.mk ⁻¹' {c}) := by
      rw [hF]
      ext C
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨m, rfl⟩ : y ∈ range j := hjr ▸ hy
        exact ⟨ConnectedComponents.mk m, hψ m⟩
      · rintro ⟨c, rfl⟩
        obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
        exact ⟨j m, hjr ▸ mem_range_self m, hψ m⟩
    have hinj : Injective fun c : ConnectedComponents Y =>
        j '' (ConnectedComponents.mk ⁻¹' {c}) := by
      intro c c' h
      have h2 := hji.image_injective h
      obtain ⟨m, hm⟩ := ConnectedComponents.surjective_coe c
      have h3 : m ∈ ConnectedComponents.mk ⁻¹' {c} := hm
      rw [h2] at h3
      exact hm.symm.trans h3
    rw [hrange, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ]
  -- the other components of `A` correspond to the other components of `S`
  have hΦ : ∀ y ∈ A, (⋃ z ∈ connectedComponentIn A y, connectedComponentIn S z) =
      connectedComponentIn S y := by
    intro y hy
    ext w
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, hz, hw⟩
      rw [connectedComponentIn_eq (connectedComponentIn_mono y hAS hz)]
      exact hw
    · intro hw
      exact ⟨y, mem_connectedComponentIn hy, hw⟩
  have hmemF : ∀ y ∈ A, connectedComponentIn A y ∈ F → y ∈ connectedComponentIn S x := by
    intro y hy hC
    rw [hF] at hC
    obtain ⟨y', hy', he⟩ := hC
    have h1 : y ∈ connectedComponentIn A y' := he ▸ mem_connectedComponentIn hy
    have h2 := connectedComponentIn_mono y' hAS h1
    rw [← connectedComponentIn_eq hy'.2] at h2
    exact h2
  have hrest : ({C : Set X | ∃ y ∈ A, C = connectedComponentIn A y} \ F).ncard =
      ({K : Set X | ∃ y ∈ S, K = connectedComponentIn S y} \
        {connectedComponentIn S x}).ncard := by
    have himage : (fun C : Set X => ⋃ z ∈ C, connectedComponentIn S z) ''
        ({C : Set X | ∃ y ∈ A, C = connectedComponentIn A y} \ F) =
        {K : Set X | ∃ y ∈ S, K = connectedComponentIn S y} \ {connectedComponentIn S x} := by
      ext K
      constructor
      · rintro ⟨C, ⟨⟨y, hy, rfl⟩, hCF⟩, rfl⟩
        refine ⟨⟨y, hAS hy, hΦ y hy⟩, fun hK => hCF ?_⟩
        have hK' : connectedComponentIn S y = connectedComponentIn S x := (hΦ y hy).symm.trans hK
        rw [hF]
        exact ⟨y, ⟨hy, hK' ▸ mem_connectedComponentIn (hAS hy)⟩, rfl⟩
      · rintro ⟨⟨y₁, hy₁, rfl⟩, hK⟩
        have hy₁x : y₁ ∉ connectedComponentIn S x := fun h =>
          hK (connectedComponentIn_eq h).symm
        obtain ⟨y, hyA, hyK⟩ := (hcyl y₁ hy₁ hy₁x).1
        refine ⟨connectedComponentIn A y, ⟨⟨y, hyA, rfl⟩, fun hCF => hy₁x ?_⟩, ?_⟩
        · have h1 := hmemF y hyA hCF
          rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hyK]
          exact mem_connectedComponentIn hy₁
        · exact (hΦ y hyA).trans (connectedComponentIn_eq hyK).symm
    rw [← himage]
    refine (InjOn.ncard_image ?_).symm
    rintro C ⟨⟨y, hy, rfl⟩, hCF⟩ C' ⟨⟨y', hy', rfl⟩, -⟩ h
    have h' : connectedComponentIn S y = connectedComponentIn S y' := by
      have h2 : (⋃ z ∈ connectedComponentIn A y, connectedComponentIn S z) =
          ⋃ z ∈ connectedComponentIn A y', connectedComponentIn S z := h
      rw [hΦ y hy, hΦ y' hy'] at h2
      exact h2
    have hyx : y ∉ connectedComponentIn S x := fun hyx => hCF (by
      rw [hF]
      exact ⟨y, ⟨hy, hyx⟩, rfl⟩)
    have hpre := (hcyl y (hAS hy) hyx).2
    have hsub := hpre.subset_connectedComponentIn
      (⟨hy, mem_connectedComponentIn (hAS hy)⟩ : y ∈ A ∩ connectedComponentIn S y)
      inter_subset_left
    have hy'mem : y' ∈ connectedComponentIn A y :=
      hsub ⟨hy', h' ▸ mem_connectedComponentIn (hAS hy')⟩
    exact connectedComponentIn_eq hy'mem
  rw [← ncard_sdiff_add_ncard_of_subset hFsub hfin, hrest, hFcard, add_comm]

/-- The trace of a set on a connected component, through a homeomorphism of the component.  Let
`e` be a homeomorphism of the connected component of `x` in `S` onto a Hausdorff space `Z` which
carries the points of `A` in this component onto the image of a continuous injective map
`c : Y → Z` of a compact space.  Then the trace of `A` on the component is the image of `Y`
under an injective inducing map. -/
theorem exists_isInducing_range_eq_inter_connectedComponentIn {S : Set X} {x : X} {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] (e : connectedComponentIn S x ≃ₜ Z) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {c : Y → Z} (hc : Continuous c) (hci : Injective c)
    {A : Set X} (he : e '' {y | (y : X) ∈ A} = range c) :
    ∃ j : Y → X, Topology.IsInducing j ∧ Injective j ∧ range j = A ∩ connectedComponentIn S x := by
  refine ⟨fun m => (e.symm (c m) : X), ?_, ?_, ?_⟩
  · exact Topology.IsInducing.subtypeVal.comp
      (e.symm.isInducing.comp (hc.isClosedEmbedding hci).isInducing)
  · intro m m' h
    exact hci (e.symm.injective (Subtype.val_injective h))
  · ext w
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨?_, (e.symm (c m)).2⟩
      obtain ⟨y, hy, hye⟩ : c m ∈ e '' {y | (y : X) ∈ A} := he ▸ mem_range_self m
      change ((e.symm (c m) : connectedComponentIn S x) : X) ∈ A
      rw [← hye, e.symm_apply_apply]
      exact hy
    · rintro ⟨hwA, hwK⟩
      obtain ⟨m, hm⟩ : e ⟨w, hwK⟩ ∈ range c := he ▸ mem_image_of_mem e
        (show ((⟨w, hwK⟩ : connectedComponentIn S x) : X) ∈ A from hwA)
      refine ⟨m, ?_⟩
      change ((e.symm (c m) : connectedComponentIn S x) : X) = w
      rw [hm, e.symm_apply_apply]

end Components

namespace BordismB

variable {M N L : ClosedOrientedManifold 1}

/-- The elementary bordisms have genus zero: every component of the disjoint union of a cylinder
and a disc, a cap, a pair of pants or a reversed pair of pants has genus zero and meets one of
the two ends. -/
theorem IsElementaryModel.isGenusZero {ε₁ ε₂ : ℝ} {E : BordismB M L} {x : E.carrier}
    (h : IsElementaryModel ε₁ ε₂ E x) : IsGenusZero E := by
  obtain ⟨hP, φ, hφ, pP⟩ := h
  refine ((isGenusZero_cylinder _).sum ?_).relabelIn φ hφ
  cases hP
  exacts [isGenusZero_disc, isGenusZero_cap, isGenusZero_pants, isGenusZero_copants]

/-- The image of the upper part of a cut at a level.  Let `W` be a gluing of `E` and `W'` along
`j₁` and `j₂`, where `j₁` carries the function `f` on `W` to an adapted Morse function `F` of
`E` with values in `[a, t]`, and where `f ∘ j₂` is an adapted Morse function of `W'` with values
in `[t, b]`.  Then the image of `j₂` is the part `t ≤ f` of `W`. -/
theorem IsGluing.range_right_eq_of_isMorseOn {E : BordismB M L} {W' : BordismB L N}
    {W : BordismB M N} {j₁ : E.carrier → W.carrier} {j₂ : W'.carrier → W.carrier}
    (hglue : IsGluing E W' W j₁ j₂) {f : W.carrier → ℝ} {F : E.carrier → ℝ} {a t b : ℝ}
    (hE : IsMorseOn E F a t) (hmorse : IsMorseOn W' (f ∘ j₂) t b)
    (hjf : ∀ z, f (j₁ z) = F z) : range j₂ = {x | t ≤ f x} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (hmorse.apply_mem_Icc z).1
  · intro hx
    have hx' : x ∈ range j₁ ∪ range j₂ := by
      rw [hglue.range_union]
      exact mem_univ x
    rcases hx' with ⟨z, rfl⟩ | hx'
    · have hFz : F z = t := le_antisymm (hE.apply_mem_Icc z).2 (by rw [← hjf]; exact hx)
      obtain ⟨q, hq, rfl⟩ := hE.mem_image_outCollar_of_apply_eq hFz
      have hq' : q = (halfLineMk 0, q.2) :=
        Prod.ext (by rw [← halfLineMk_coord q.1, show halfLineCoord q.1 = 0 from hq]) rfl
      rw [hq']
      exact ⟨W'.inCollar (halfLineMk 0, q.2), ((hglue.eq_iff _ _).2 ⟨q.2, rfl, rfl⟩).symm⟩
    · exact hx'

/-- The critical points of the upper part of a cut at a regular level.  Let `W` be a gluing of
`E` and `W'` along `j₁` and `j₂`, let `f` be an adapted Morse function of `W` without critical
point on the level `t`, and suppose that `f ∘ j₂` is an adapted Morse function of `W'` with
values in `[t, b]`.  Then the critical points of `f ∘ j₂` are the points that `j₂` sends to
critical points of `f`. -/
theorem IsGluing.criticalSet_comp_right {E : BordismB M L} {W' : BordismB L N}
    {W : BordismB M N} {j₁ : E.carrier → W.carrier} {j₂ : W'.carrier → W.carrier}
    (hglue : IsGluing E W' W j₁ j₂) {f : W.carrier → ℝ} {a t b : ℝ} (h : IsMorseOn W f a b)
    (hmorse : IsMorseOn W' (f ∘ j₂) t b) (hreg : ∀ x ∈ criticalSet W f, f x ≠ t) :
    criticalSet W' (f ∘ j₂) = j₂ ⁻¹' criticalSet W f := by
  ext z
  by_cases hz : z ∈ W'.inCollar '' {q | q.1.1 0 = 0}
  · obtain ⟨q, hq, rfl⟩ := hz
    have hval : (f ∘ j₂) (W'.inCollar q) = t := hmorse.apply_inCollar_of_eq_zero hq
    constructor
    · intro hcrit
      have hlt := (hmorse.mem_Ioo _ (hmorse.not_mem_boundary_of_mem_criticalSet hcrit)).1
      rw [hval] at hlt
      exact absurd hlt (lt_irrefl t)
    · intro hcrit
      exact absurd hval (hreg _ hcrit)
  · exact Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (hglue.isLocalDiffeomorphAt_right z hz) (h.contMDiff.mdifferentiableAt (by simp))

/-- **Peeling off the lowest critical point at a given level.**  Let `f` be an adapted Morse
function on the bordism `W` with values in `[a, b]`, and let `t < b` be a level above the
critical point `p` such that `p` is the only critical point of `f` at or below `t`.  Then `W`
is the gluing of a generated bordism `E` of genus zero, embedded by `j₁` onto the part `f ≤ t`,
with a bordism `W'`, embedded by `j₂` onto the part `t ≤ f`, on which `f ∘ j₂` is an adapted
Morse function with values in `[t, b]` whose critical points are those of `f` other than `p`. -/
theorem IsMorseOn.exists_isGluing_of_level {W : BordismB M N} {f : W.carrier → ℝ} {a b t : ℝ}
    (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f) (hpt : f p < t)
    (htb : t < b) (hle : ∀ x ∈ criticalSet W f, f x ≤ t → x = p) :
    ∃ (L : ClosedOrientedManifold 1) (E : BordismB M L) (W' : BordismB L N)
      (j₁ : E.carrier → W.carrier) (j₂ : W'.carrier → W.carrier),
      IsGluing E W' W j₁ j₂ ∧ Generated E ∧ IsGenusZero E ∧ range j₁ = {x | f x ≤ t} ∧
      range j₂ = {x | t ≤ f x} ∧ IsMorseOn W' (f ∘ j₂) t b ∧
      criticalSet W' (f ∘ j₂) = j₂ ⁻¹' criticalSet W f := by
  obtain ⟨X, hX, hcharts⟩ := h.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  have hW : IsElementary W f X χ p a b r ε₁ ε₂ t := ⟨h, hX, hχ, hp, hpt, htb.le, hle⟩
  obtain ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hshape, hE, hW', hc, hη, hζ, haη, hηt, hH, hdef,
    hatt⟩ := hW.hasModel
  obtain ⟨j₁, hjc, hji, hjr, hjf, hjl, hjin, hjflow⟩ :=
    hE.exists_embedding hW' htb hc hη hζ haη hηt hH hdef hatt
  obtain ⟨W', j₂, hglue, hmorse, -⟩ :=
    hW'.exists_isGluing_of_embedding hE.isMorseOn htb hjc hji hjr hjf hjl hjin hjflow
  refine ⟨L, E, W', j₁, j₂, hglue, hshape.generated, hshape.isGenusZero, hjr,
    hglue.range_right_eq_of_isMorseOn hE.isMorseOn hmorse hjf, hmorse,
    hglue.criticalSet_comp_right h hmorse fun x hx hxt => ?_⟩
  rw [hle x hx hxt.le] at hxt
  exact hpt.ne hxt

/-- A bordism with an adapted Morse function with at most one critical point has genus zero:
each of its components has genus zero and meets one of the two ends. -/
theorem IsMorseOn.isGenusZero_of_subsingleton {V : BordismB M N} {g : V.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn V g a b) (hsub : (criticalSet V g).Subsingleton) : IsGenusZero V := by
  rcases (criticalSet V g).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · obtain ⟨ψ, hψ, e⟩ := h.exists_equiv_ofDiffeo h0
    exact (isGenusZero_ofDiffeo ψ hψ).of_equiv e.symm
  · have hpb : g p < b := (h.mem_Ioo p (h.not_mem_boundary_of_mem_criticalSet hp)).2
    obtain ⟨L, E, V', j₁, j₂, hglue, -, hzero, -, hr₂, hmorse, hcrit⟩ :=
      h.exists_isGluing_of_level hp (t := (g p + b) / 2) (by linarith) (by linarith)
        fun x hx _ => hsub hx hp
    have h0 : criticalSet V' (g ∘ j₂) = ∅ := by
      rw [hcrit]
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hmem : j₂ z ∈ {x | (g p + b) / 2 ≤ g x} := hr₂ ▸ mem_range_self z
      rw [hsub hz hp] at hmem
      have hle : (g p + b) / 2 ≤ g p := hmem
      linarith
    obtain ⟨ψ, hψ, e⟩ := hmorse.exists_equiv_ofDiffeo h0
    exact hglue.isGenusZero_of_equiv_ofDiffeo_right hzero e

section Form

variable {M' N' : ClosedOrientedManifold 1}

/-- The incoming boundary of a bordism is the image of its incoming end. -/
theorem range_inCollar_zero (E : BordismB M' N') :
    range (fun m : M'.carrier => E.inCollar (halfLineMk 0, m)) =
      E.inCollar '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨(halfLineMk 0, m), by simp [halfLineMk_val_zero], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, congrArg E.inCollar (Prod.ext ?_ rfl)⟩
    rw [← halfLineMk_coord p.1, show halfLineCoord p.1 = 0 from hp]

/-- The outgoing boundary of a bordism is the image of its outgoing end. -/
theorem range_outCollar_zero (E : BordismB M' N') :
    range (fun m : N'.carrier => E.outCollar (halfLineMk 0, m)) =
      E.outCollar '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨(halfLineMk 0, m), by simp [halfLineMk_val_zero], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, congrArg E.outCollar (Prod.ext ?_ rfl)⟩
    rw [← halfLineMk_coord p.1, show halfLineCoord p.1 = 0 from hp]

/-- The lower level of a part of a given form: the points of the level `a` in the component of
`x` in `f⁻¹ [a, b]` are the image of the incoming end of the form under an injective inducing
map. -/
theorem HasFormBetween.exists_isInducing_left {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : HasFormBetween W f a b x E) :
    ∃ j : M'.carrier → W.carrier, Topology.IsInducing j ∧ Injective j ∧
      range j = f ⁻¹' {a} ∩ connectedComponentIn (f ⁻¹' Icc a b) x := by
  obtain ⟨e, hin, -⟩ := h
  refine exists_isInducing_range_eq_inter_connectedComponentIn e
    (c := fun m => E.inCollar (halfLineMk 0, m))
    (E.continuous_inCollar.comp (continuous_const.prodMk continuous_id))
    (fun m m' hmm => (Prod.ext_iff.1 (E.injective_inCollar hmm)).2) ?_
  rw [range_inCollar_zero]
  exact hin

/-- The upper level of a part of a given form: the points of the level `b` in the component of
`x` in `f⁻¹ [a, b]` are the image of the outgoing end of the form under an injective inducing
map. -/
theorem HasFormBetween.exists_isInducing_right {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : HasFormBetween W f a b x E) :
    ∃ j : N'.carrier → W.carrier, Topology.IsInducing j ∧ Injective j ∧
      range j = f ⁻¹' {b} ∩ connectedComponentIn (f ⁻¹' Icc a b) x := by
  obtain ⟨e, -, hout⟩ := h
  refine exists_isInducing_range_eq_inter_connectedComponentIn e
    (c := fun m => E.outCollar (halfLineMk 0, m))
    (E.continuous_outCollar.comp (continuous_const.prodMk continuous_id))
    (fun m m' hmm => (Prod.ext_iff.1 (E.injective_outCollar hmm)).2) ?_
  rw [range_outCollar_zero]
  exact hout

/-- **The circles of the lower level of an elementary cobordism.**  If the part `f⁻¹ [a, b]` of
a bordism is an elementary cobordism whose exceptional component has the form of a bordism `E`
from `M'` to `N'`, and the level `a` has finitely many connected components, then their number
is the number of components of `M'` plus the number of the other components of `f⁻¹ [a, b]`:
every cylinder has one circle on the level `a`. -/
theorem IsElementaryBetween.ncard_left {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E)
    (hA : {C : Set W.carrier | ∃ y, f y = a ∧ C = connectedComponentIn (f ⁻¹' {a}) y}.Finite) :
    {C : Set W.carrier | ∃ y, f y = a ∧ C = connectedComponentIn (f ⁻¹' {a}) y}.ncard =
      Nat.card (ConnectedComponents M'.carrier) +
        ({K : Set W.carrier | ∃ y ∈ f ⁻¹' Icc a b, K = connectedComponentIn (f ⁻¹' Icc a b) y} \
          {connectedComponentIn (f ⁻¹' Icc a b) x}).ncard := by
  obtain ⟨hx, hform, hcyl⟩ := h
  have hab : a ≤ b := hx.1.trans hx.2
  have hAS : f ⁻¹' {a} ⊆ f ⁻¹' Icc a b := fun y hy => by
    have hya : f y = a := hy
    show f y ∈ Icc a b
    rw [hya]
    exact left_mem_Icc.2 hab
  have := connectedSpace_circle
  obtain ⟨jA, hjA, hjAi, hjAr⟩ := hform.exists_isInducing_left
  have hcylA : ∀ y ∈ f ⁻¹' Icc a b, y ∉ connectedComponentIn (f ⁻¹' Icc a b) x →
      (f ⁻¹' {a} ∩ connectedComponentIn (f ⁻¹' Icc a b) y).Nonempty ∧
        IsPreconnected (f ⁻¹' {a} ∩ connectedComponentIn (f ⁻¹' Icc a b) y) := by
    intro y hy hyx
    obtain ⟨j, hj, -, hjr⟩ := (hcyl y hy hyx).exists_isInducing_left
    rw [← hjr]
    exact ⟨⟨j (1 : Circle), mem_range_self _⟩, isPreconnected_range hj.continuous⟩
  exact Set.ncard_setOf_connectedComponentIn_eq_add hAS hjA hjAi hjAr hcylA hA

/-- **The circles of the upper level of an elementary cobordism.**  If the part `f⁻¹ [a, b]` of
a bordism is an elementary cobordism whose exceptional component has the form of a bordism `E`
from `M'` to `N'`, and the level `b` has finitely many connected components, then their number
is the number of components of `N'` plus the number of the other components of `f⁻¹ [a, b]`:
every cylinder has one circle on the level `b`. -/
theorem IsElementaryBetween.ncard_right {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E)
    (hB : {C : Set W.carrier | ∃ y, f y = b ∧ C = connectedComponentIn (f ⁻¹' {b}) y}.Finite) :
    {C : Set W.carrier | ∃ y, f y = b ∧ C = connectedComponentIn (f ⁻¹' {b}) y}.ncard =
      Nat.card (ConnectedComponents N'.carrier) +
        ({K : Set W.carrier | ∃ y ∈ f ⁻¹' Icc a b, K = connectedComponentIn (f ⁻¹' Icc a b) y} \
          {connectedComponentIn (f ⁻¹' Icc a b) x}).ncard := by
  obtain ⟨hx, hform, hcyl⟩ := h
  have hab : a ≤ b := hx.1.trans hx.2
  have hBS : f ⁻¹' {b} ⊆ f ⁻¹' Icc a b := fun y hy => by
    have hyb : f y = b := hy
    show f y ∈ Icc a b
    rw [hyb]
    exact right_mem_Icc.2 hab
  have := connectedSpace_circle
  obtain ⟨jB, hjB, hjBi, hjBr⟩ := hform.exists_isInducing_right
  have hcylB : ∀ y ∈ f ⁻¹' Icc a b, y ∉ connectedComponentIn (f ⁻¹' Icc a b) x →
      (f ⁻¹' {b} ∩ connectedComponentIn (f ⁻¹' Icc a b) y).Nonempty ∧
        IsPreconnected (f ⁻¹' {b} ∩ connectedComponentIn (f ⁻¹' Icc a b) y) := by
    intro y hy hyx
    obtain ⟨j, hj, -, hjr⟩ := (hcyl y hy hyx).exists_isInducing_right
    rw [← hjr]
    exact ⟨⟨j (1 : Circle), mem_range_self _⟩, isPreconnected_range hj.continuous⟩
  exact Set.ncard_setOf_connectedComponentIn_eq_add hBS hjB hjBi hjBr hcylB hB

/-- **The circles of the two levels of an elementary cobordism.**  If the part `f⁻¹ [a, b]` of a
bordism is an elementary cobordism whose exceptional component has the form of a bordism `E`
from `M'` to `N'`, and the two levels `a` and `b` have finitely many connected components, then
the number of components of the level `b` plus the number of components of `M'` is the number
of components of the level `a` plus the number of components of `N'`: every cylinder has one
circle on each level. -/
theorem IsElementaryBetween.ncard_add_card {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E)
    (hA : {C : Set W.carrier | ∃ y, f y = a ∧ C = connectedComponentIn (f ⁻¹' {a}) y}.Finite)
    (hB : {C : Set W.carrier | ∃ y, f y = b ∧ C = connectedComponentIn (f ⁻¹' {b}) y}.Finite) :
    {C : Set W.carrier | ∃ y, f y = b ∧ C = connectedComponentIn (f ⁻¹' {b}) y}.ncard +
        Nat.card (ConnectedComponents M'.carrier) =
      {C : Set W.carrier | ∃ y, f y = a ∧ C = connectedComponentIn (f ⁻¹' {a}) y}.ncard +
        Nat.card (ConnectedComponents N'.carrier) := by
  rw [h.ncard_left hA, h.ncard_right hB]
  ring

/-- The empty one-manifold has no connected component. -/
theorem card_connectedComponents_empty :
    Nat.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
  Nat.card_of_isEmpty

/-- The circle has one connected component. -/
theorem card_connectedComponents_circle : Nat.card (ConnectedComponents circle.carrier) = 1 := by
  have := connectedSpace_circle
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk (1 : Circle)⟩⟩

/-- The disjoint union of two circles has two connected components. -/
theorem card_connectedComponents_circle_sum_circle :
    Nat.card (ConnectedComponents (circle.sum circle).carrier) = 2 := by
  have h := Nat.card_congr (ConnectedComponents.equivSum circle.carrier circle.carrier)
  rw [Nat.card_sum, card_connectedComponents_circle] at h
  exact h

end Form

namespace AdaptedMorseFunction.Slicing

variable {M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- The number of circles of a level of a slicing is the number of connected components of the
level set. -/
theorem count_eq_ncard (s : f.Slicing oin oout) (i : Fin (s.slabs + 1)) :
    s.count i = {C : Set W.carrier | ∃ x, f.toFun x = s.level i ∧
      C = connectedComponentIn (f.toFun ⁻¹' {s.level i}) x}.ncard := by
  rw [← s.range_circle i, ← image_univ, ncard_image_of_injective _ (s.injective_circle i),
    ncard_univ, Nat.card_fin]

/-- **The numbers of circles of two consecutive levels.**  If the slab between two consecutive
levels of a slicing is an elementary cobordism whose exceptional component has the form of a
bordism `E` from `M'` to `N'`, then the number of circles of the upper level plus the number of
components of `M'` is the number of circles of the lower level plus the number of components of
`N'`. -/
theorem count_succ_add_card (s : f.Slicing oin oout) (i : Fin s.slabs) {x : W.carrier}
    {E : BordismB M' N'}
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.count i.succ + Nat.card (ConnectedComponents M'.carrier) =
      s.count i.castSucc + Nat.card (ConnectedComponents N'.carrier) := by
  rw [s.count_eq_ncard, s.count_eq_ncard]
  exact h.ncard_add_card (s.range_circle _ ▸ finite_range _) (s.range_circle _ ▸ finite_range _)

/-- **The ends of the exceptional component are circles of the levels.**  If the slab between
two consecutive levels of a slicing is an elementary cobordism whose exceptional component has
the form of a bordism `E` from `M'` to `N'`, then the lower level has at least as many circles
as `M'` has components, and the upper level at least as many as `N'`. -/
theorem card_le_count (s : f.Slicing oin oout) (i : Fin s.slabs) {x : W.carrier}
    {E : BordismB M' N'}
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    Nat.card (ConnectedComponents M'.carrier) ≤ s.count i.castSucc ∧
      Nat.card (ConnectedComponents N'.carrier) ≤ s.count i.succ := by
  rw [s.count_eq_ncard, s.count_eq_ncard,
    h.ncard_left (s.range_circle _ ▸ finite_range _),
    h.ncard_right (s.range_circle _ ▸ finite_range _)]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- **The numbers of circles of consecutive levels.**  According to the form of the exceptional
component of the slab between two consecutive levels of a slicing, the upper level has one
circle more than the lower level (a disc with outgoing boundary, or a pair of pants with one
incoming and two outgoing circles) or one circle less (a disc with incoming boundary, or a pair
of pants with two incoming circles and one outgoing circle). -/
theorem count_succ_of_isElementaryBetween (s : f.Slicing oin oout) (i : Fin s.slabs)
    (x : W.carrier) :
    (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x disc →
        s.count i.succ = s.count i.castSucc + 1) ∧
      (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x cap →
        s.count i.succ + 1 = s.count i.castSucc) ∧
      (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x pants →
        s.count i.succ + 1 = s.count i.castSucc) ∧
      (IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x copants →
        s.count i.succ = s.count i.castSucc + 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := s.count_succ_add_card i h
    rw [card_connectedComponents_empty, card_connectedComponents_circle] at h1
    exact h1
  · have h1 := s.count_succ_add_card i h
    rw [card_connectedComponents_empty, card_connectedComponents_circle] at h1
    exact h1
  · have h1 := s.count_succ_add_card i h
    rw [card_connectedComponents_circle_sum_circle, card_connectedComponents_circle] at h1
    exact Nat.succ.inj h1
  · have h1 := s.count_succ_add_card i h
    rw [card_connectedComponents_circle_sum_circle, card_connectedComponents_circle] at h1
    exact Nat.succ.inj h1

end AdaptedMorseFunction.Slicing

end BordismB
