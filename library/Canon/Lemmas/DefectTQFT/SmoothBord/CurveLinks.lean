/-
The links of the vertices of triangulated curves.
-/
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.SmoothBord.CircleLinks
import Canon.Lemmas.OrientedStratified.LocalSign

/-!
# The links of the vertices of triangulated curves

Near a vertex of an oriented triangulated curve the label of a point depends only on the side of the
vertex on which it lies.  So the labels and the orientation near the vertex determine its link.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isSignedPair_link`: the two sides of a vertex.
* `DefectTQFT.StratifiedComplex.equivalent_link_of_isOriented`
-/

open Filter Topology SignedModel

universe u

namespace DefectTQFT.StratifiedComplex

section Link

variable {n : ℕ} {L : Fin (n + 2) → Type u} {P Q : StratifiedComplex L n} {X : Type*}
  [TopologicalSpace X] {f : X → P.Space} {f' : X → Q.Space} {C : Set (Fin 1 → ℝ)}
  {e : OpenPartialHomeomorph X (SignedModel C)} {x : X} {v w : ℕ}

/-- The link of a vertex of an oriented curve consists of two points of opposite signs, which have
the labels of the curve on the two sides of the vertex. -/
theorem exists_isSignedPair_link (hf : IsOpenEmbedding f) (he : P.IsOriented f e)
    (hx : x ∈ e.source) (hi : ((e x).2 : Fin 1 → ℝ) ∈ interior C) (hv : (f x).1 = Pi.single v 1) :
    ∃ Λ, IsSignedPair (P.link v) Λ ∧ ∀ᶠ y in 𝓝 x, ∀ σ : ℤˣ,
      0 < sign (σ * (e x).1) * (((e x).2 : Fin 1 → ℝ) 0 - ((e y).2 : Fin 1 → ℝ) 0) →
        P.labelAt (f y) = some (Λ σ) := by
  have hvs := support_eq_singleton hv
  have hvP : v ∈ P.vertices := mem_vertices_of_mem (f x).2.2.2.1 (by simp [hvs])
  have hp : P.underlying.IsPart (0 + 1 + n) (P.underlyingSpace ∘ f) := by
    rw [show 0 + 1 + n = n + 1 by omega]
    exact isPart_underlying hf
  obtain ⟨a, b, τ, g, hab, hiff, ha, hb, hg, hfg⟩ := IsOriented.exists_cofaces (m := 0) (F := {v})
    hp ((isOriented_underlying_iff (by omega)).2 he) hx hi
    (.of_forall fun z => by simp only [labelAt_underlying])
    ((FieldTheoryResults.RTDefect.support_underlying P _).trans hvs) (by simp)
  have hfg' : ∀ᶠ y in 𝓝 x, (f y).1 a - (f y).1 b = g (e y).2 0 := hfg.mono fun y hy => by
    rw [← hy]
    rfl
  obtain ⟨Λ, hΛ⟩ := HasTwoCofaces.exists_isSignedPair hvP ⟨a, b, hab, hiff, by rw [ha, hb]⟩
  refine ⟨Λ, hΛ, ?_⟩
  have hda := (hiff a).2 (.inl rfl)
  have hdb := (hiff b).2 (.inr rfl)
  rw [isCoface_underlying_iff hvP] at hda hdb
  have hex : Tendsto (fun y => ((e y).2 : Fin 1 → ℝ)) (𝓝 x) (𝓝 (e x).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hx)
  have hgx : g (e x).2 0 = 0 := by
    have h1 := (mem_vertices_link.1 hda).1
    have h2 := (mem_vertices_link.1 hdb).1
    rw [← hfg'.self_of_nhds, hv, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm, sub_zero]
  -- points inside an edge
  have key {d : ℕ} (hd : d ∈ (P.link v).vertices) {y : X} (hyv : 0 < (f y).1 v)
      (hyd : 0 < (f y).1 d) : P.labelAt (f y) = some (Λ ((P.link v).orient {d})) := by
    have hvd := (mem_vertices_link.1 hd).1
    have hs : {v, d} = P.support (f y).1 := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (f y).2.2.2.1
      have h1 := P.card_le hz
      have h2 := z.1.is_le
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset
        ((ne_zero_iff_mem_support _ v).1 hyv.ne') (Finset.singleton_subset_iff.2
          ((ne_zero_iff_mem_support _ d).1 hyd.ne'))) ?_
      rw [Finset.card_pair hvd]
      omega
    rw [labelAt, ← hs, ← label_link_singleton hvd]
    exact hΛ.label_eq hd
  have hvc : ∀ᶠ y in 𝓝 x, 0 < (f y).1 v :=
    ((continuous_apply v).comp (continuous_subtype_val.comp hf.continuous)).continuousAt.eventually
      (lt_mem_nhds (by simp [hv]))
  filter_upwards [hfg', hex.eventually hg.eventually_pos, hvc] with y hy hgy hyv σ hσ
  have hne : ((e y).2 : Fin 1 → ℝ) ≠ (e x).2 := fun h => by simp [h] at hσ
  have h1 := hgy hne
  rw [hgx, sub_zero, ← hy] at h1
  have h2 := (f y).2.1 a
  have h3 := (f y).2.1 b
  have h4 := Int.units_mul_self (e x).1
  obtain rfl | rfl : σ = τ * (e x).1 ∨ σ = -(τ * (e x).1) :=
    or_iff_not_imp_left.2 Int.units_ne_iff_eq_neg.1
  · rw [mul_assoc, h4, mul_one] at hσ
    have h5 : 0 < (f y).1 b := by nlinarith
    rw [key hdb hyv h5, orient_link_eq_neg_cofaceSign hdb, hb, neg_neg]
  · rw [neg_mul, mul_assoc, h4, mul_one, show sign (-τ) = -sign τ by simp [sign]] at hσ
    have h5 : 0 < (f y).1 a := by nlinarith
    rw [key hda hyv h5, orient_link_eq_neg_cofaceSign hda, ha]

/-- There are points on both sides. -/
theorem frequently_side (hx : x ∈ e.source) (hi : ((e x).2 : Fin 1 → ℝ) ∈ interior C) (τ : ℤˣ) :
    ∃ᶠ y in 𝓝 x, 0 < sign τ * (((e x).2 : Fin 1 → ℝ) 0 - ((e y).2 : Fin 1 → ℝ) 0) := by
  obtain ⟨U, γ, hU, hxU, hc, hγ, hγe⟩ := exists_localInverse hx hi
  let p (t : ℝ) : Fin 1 → ℝ := fun i => ((e x).2 : Fin 1 → ℝ) i - sign τ * t
  have hp : Tendsto p (𝓝[>] 0) (𝓝 (e x).2) := by
    have : Continuous p := by fun_prop
    exact (this.tendsto' 0 _ (by simp [p])).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (γ ∘ p) (𝓝[>] 0) (𝓝 x) := by
    have := hc.continuousAt (hU.mem_nhds hxU)
    rw [ContinuousAt, hγe x hx rfl] at this
    exact this.comp hp
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [hp.eventually (hU.mem_nhds hxU), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [Function.comp_apply, (hγ _ ht).2]
  nlinarith [sign_mul_self τ]

/-- The labels and the orientation near a vertex of a curve determine the link of the vertex. -/
theorem equivalent_link_of_isOriented (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (he : P.IsOriented f e) (he' : Q.IsOriented f' e) (hx : x ∈ e.source)
    (hi : ((e x).2 : Fin 1 → ℝ) ∈ interior C) (hv : (f x).1 = Pi.single v 1)
    (hw : (f' x).1 = Pi.single w 1) (hl : ∀ᶠ y in 𝓝 x, P.labelAt (f y) = Q.labelAt (f' y)) :
    Equivalent (P.link v) (Q.link w) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_isSignedPair_link hf he hx hi hv
  obtain ⟨Λ', hΛ', h'⟩ := exists_isSignedPair_link hf' he' hx hi hw
  refine hΛ.equivalent ((funext fun σ => ?_ : Λ' = Λ) ▸ hΛ')
  obtain ⟨y, hy, h1, h2, h3⟩ := ((frequently_side hx hi (σ * (e x).1)).and_eventually
    (h.and (h'.and hl))).exists
  exact Option.some_inj.1 ((h2 σ hy).symm.trans (h3.symm.trans (h1 σ hy)))

/-- The link of a vertex inside a region consists of two points of that region. -/
theorem equivalent_link_of_region (hf : IsOpenEmbedding f) (he : P.IsOriented f e)
    (hx : x ∈ e.source) (hi : ((e x).2 : Fin 1 → ℝ) ∈ interior C) (hv : (f x).1 = Pi.single v 1)
    {u : L (Fin.last (n + 1))} (hl : ∀ᶠ y in 𝓝 x, P.labelAt (f y) = some ⟨_, u⟩) :
    Equivalent (P.link v) (joinSphere (n + 1) ⟨_, u⟩ 1 (empty L (n + 2))) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_isSignedPair_link hf he hx hi hv
  refine hΛ.equivalent ((funext fun σ => ?_ : (fun _ => ⟨_, u⟩) = Λ) ▸
    isSignedPair_joinSphere_region u 1)
  obtain ⟨y, hy, h1, h2⟩ := ((frequently_side hx hi (σ * (e x).1)).and_eventually (h.and hl)).exists
  exact Option.some_inj.1 (h2.symm.trans (h1 σ hy))

end Link

end DefectTQFT.StratifiedComplex
