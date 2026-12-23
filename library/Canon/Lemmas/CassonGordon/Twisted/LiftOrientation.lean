/-
Lifts of fundamental chains to the finite cover of a cocycle.
-/
import Canon.Lemmas.CassonGordon.Twisted.FiniteCover
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.Duality.SmallCochains

/-!
# Lifts of fundamental chains

Let `p : E → X` be a finite cover of a cocycle and a covering map.  If `X` is an oriented manifold
the sum of the lifts of a fundamental chain of a compact set is a fundamental chain of its preimage
for the pulled back orientation.  If an open subset of `X` is an oriented manifold and a chain of
`X` restricts to its fundamental chains, the sum of the lifts does so for the open subset's
preimage.

## Main results

* `Knot.CassonGordon.IsCocycleCover.isOrientedFundamentalChain_liftChain`.
* `Knot.CassonGordon.IsCocycleCover.exists_restrict_liftChain`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set

noncomputable section

namespace Knot.CassonGordon

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  [Fintype G] {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The lifts of a chain that avoids `S` avoid the preimage of `S`. -/
theorem IsCocycleCover.liftChain_mem_singularChainsIn (hp : IsCocycleCover a p b) {n : ℕ}
    {S : Set X} {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    hp.liftChain n c ∈ singularChainsIn E (p ⁻¹' S) n := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [hp.liftChain_single]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1)
  show p (toMap (hp.liftSimplex σ g) t) ∈ S
  rw [show p (toMap (hp.liftSimplex σ g) t) = toMap σ t from
    congrArg (fun q => toMap q t) (hp.liftSimplex_spec σ g).1]
  exact (mem_singularChainsIn_iff c).1 hc σ hσ t

/-- Homologous chains have homologous sums of lifts. -/
theorem IsCocycleCover.homologousRel_liftChain (hp : IsCocycleCover a p b) {n : ℕ} {S : Set X}
    {c c' : singularChain X n} (h : HomologousRel S c c') :
    HomologousRel (p ⁻¹' S) (hp.liftChain n c) (hp.liftChain n c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨hp.liftChain (n + 1) w, hp.liftChain n u, hp.liftChain_mem_singularChainsIn hu, ?_⟩
  rw [hp.singularChainBoundary_liftChain, hw, map_sub, map_sub]

/-- Over a set with a section `s` through `x`, the sum of the lifts of a chain is the image of
the chain under `s`, up to simplices that avoid `x`. -/
theorem IsCocycleCover.liftChain_sub_section_mem (hp : IsCocycleCover a p b)
    (hc : IsCoveringMap p) {W : Set X} {s : C(W, E)} (hs : ∀ y, p (s y) = y) {x : E}
    (hx : ∀ y : W, (y : X) = p x → s y = x) {n : ℕ} (d : singularChain W n) :
    hp.liftChain n (singularChainPush n (subsetInclusion W) d) - singularChainPush n s d ∈
      singularChainsIn E {x}ᶜ n := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hf hg
  | single ρ j =>
    have hj : (Finsupp.single ρ j : singularChain W n) = j • Finsupp.single ρ 1 := by simp
    rw [hj, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
    refine Submodule.smul_mem _ j ?_
    rw [singularChainPush_single, singularChainPush_single, hp.liftChain_single, one_smul]
    set σ := singularSimplexMap n (subsetInclusion W) ρ
    set τ := singularSimplexMap n s ρ
    have hτσ : singularSimplexMap n p τ = σ := ext_toMap fun t => hs (toMap ρ t)
    set g₀ := b (toMap τ (stdSimplex.vertex 0))
    have hτg : hp.liftSimplex σ g₀ = τ :=
      ((hp.lift n σ g₀).choose_spec.2 τ ⟨hτσ, rfl⟩).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀), hτg, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun g hg =>
      single_mem_singularChainsIn_of_forall_mem _ (fun t ht => ?_) 1
    have ht' : toMap (hp.liftSimplex σ g) t = x := ht
    have hcomp : ∀ y, p (toMap (hp.liftSimplex σ g) y) = p (toMap τ y) := fun y =>
      congrArg (fun q => toMap q y) ((hp.liftSimplex_spec σ g).1.trans hτσ.symm)
    have hτt : toMap τ t = x := hx (toMap ρ t) <| by
      rw [← hs (toMap ρ t), ← ht']
      exact (hcomp t).symm
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    have heq : hp.liftSimplex σ g = τ := ext_toMap (congrFun (hc.eq_of_comp_eq
      (toMap _).continuous (toMap τ).continuous (funext hcomp) t (ht'.trans hτt.symm)))
    exact (Finset.mem_erase.1 hg).1 ((hp.liftSimplex_spec σ g).2.symm.trans (by rw [heq]))

/-- **The sum of the lifts of a fundamental chain is a fundamental chain.** -/
theorem IsCocycleCover.isOrientedFundamentalChain_liftChain [T2Space X]
    (hp : IsCocycleCover a p b) (hc : IsCoveringMap p) {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) {K : Set X} {z : singularChain X n}
    (hz : IsOrientedFundamentalChain O K z) :
    IsOrientedFundamentalChain (pullbackOrientation p O) (p ⁻¹' K) (hp.liftChain n z) := by
  refine ⟨?_, fun x hx => ?_⟩
  · cases n with
    | zero =>
      rw [show singularChainBoundary E 0 = 0 from rfl, LinearMap.zero_apply]
      exact zero_mem _
    | succ k =>
      rw [← preimage_compl, hp.singularChainBoundary_liftChain]
      exact hp.liftChain_mem_singularChainsIn (n := k) (S := Kᶜ) hz.1
  obtain ⟨e, hxe, hpe⟩ := hc.isLocalHomeomorph x
  have hinj : InjOn p e.source := fun a ha b hb h => e.injOn ha hb (by rwa [← hpe])
  have hxt : p x ∈ e.target := by rw [hpe]; exact e.map_source hxe
  obtain ⟨z₀, hz₀W, hz₀⟩ := exists_isOrientedFundamentalChain_mem hO
    (isCompact_singleton (x := p x)) e.open_target (singleton_subset_iff.2 hxt)
  have h1 := hp.homologousRel_liftChain
    ((hz.mono (singleton_subset_iff.2 hx)).homologousRel hO isCompact_singleton hz₀)
  have hsub : p ⁻¹' ({p x}ᶜ) ⊆ {x}ᶜ := fun y hy hyx => hy (congrArg p hyx)
  -- the lift in the sheet through `x`
  obtain ⟨d, hd⟩ := hz₀W
  change singularChainPush n (subsetInclusion e.target) d = z₀ at hd
  subst hd
  let s : C(e.target, E) := ⟨fun y => e.symm y, e.continuousOn_symm.domRestrict⟩
  have hs : ∀ y : e.target, p (s y) = y := fun y => by
    show p (e.symm y) = (y : X)
    rw [hpe]
    exact e.right_inv y.2
  have hsx : ∀ y : e.target, (y : X) = p x → s y = x := fun y hy =>
    hinj (e.map_target y.2) hxe ((hs y).trans hy)
  refine ⟨e.source, e.open_source, hxe, hinj, singularChainPush n s d,
    singularChainPush_mem_singularChainsIn_of_forall n s (fun y => e.map_target y.2) d,
    (h1.mono hsub).trans ⟨0, _, Submodule.neg_mem _ (hp.liftChain_sub_section_mem hc hs hsx d), ?_⟩,
    ?_⟩
  · rw [map_zero, sub_neg_eq_add]
    abel
  · rw [← singularChainPush_comp,
      show p.comp s = subsetInclusion e.target from ContinuousMap.ext hs]
    exact hz₀.2 _ rfl

omit [Fintype G] in
/-- The cover restricted to a subset of the base. -/
theorem IsCocycleCover.restrict (hp : IsCocycleCover a p b) (U : Set X) :
    IsCocycleCover (fun e => a (singularSimplexMap 1 (subsetInclusion U) e))
      ⟨U.restrictPreimage p, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
      (fun e : p ⁻¹' U => b e) where
  edge e := hp.edge (singularSimplexMap 1 (subsetInclusion (p ⁻¹' U)) e)
  lift n σ g := by
    obtain ⟨τ, ⟨hτ, hτg⟩, hu⟩ := hp.lift n (singularSimplexMap n (subsetInclusion U) σ) g
    have hmem : ∀ t, toMap τ t ∈ p ⁻¹' U := fun t => by
      show p (toMap τ t) ∈ U
      rw [show p (toMap τ t) = (toMap σ t : X) from congrArg (fun q => toMap q t) hτ]
      exact (toMap σ t).2
    refine ⟨restrictSimplex τ hmem, ⟨ext_toMap fun t => Subtype.ext ?_, ?_⟩, fun ρ hρ => ?_⟩
    · exact (congrArg p (toMap_restrictSimplex τ hmem t)).trans (congrArg (fun q => toMap q t) hτ)
    · rw [← hτg]
      exact congrArg b (toMap_restrictSimplex τ hmem _)
    · have h := hu (singularSimplexMap n (subsetInclusion (p ⁻¹' U)) ρ) ⟨ext_toMap fun t =>
        congrArg Subtype.val (congrArg (fun q => toMap q t) hρ.1), hρ.2⟩
      subst h
      exact ext_toMap fun t => Subtype.ext (toMap_restrictSimplex _ hmem t).symm

/-- The lifts of a simplex in an open subset are lifts in the whole space. -/
theorem IsCocycleCover.liftChain_singularChainPush (hp : IsCocycleCover a p b) (U : Set X) {n : ℕ}
    (c : singularChain U n) :
    hp.liftChain n (singularChainPush n (subsetInclusion U) c) =
      singularChainPush n (subsetInclusion (p ⁻¹' U)) ((hp.restrict U).liftChain n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single ρ j =>
    have hj : (Finsupp.single ρ j : singularChain U n) = j • Finsupp.single ρ 1 := by simp
    rw [hj]
    simp only [map_zsmul, singularChainPush_single, IsCocycleCover.liftChain_single, one_smul,
      map_sum]
    refine congrArg (j • ·) (Finset.sum_congr rfl fun g _ => congrArg (Finsupp.single · 1) ?_)
    obtain ⟨h1, h2⟩ := (hp.restrict U).liftSimplex_spec ρ g
    refine ((hp.lift n _ g).choose_spec.2
      (singularSimplexMap n (subsetInclusion (p ⁻¹' U)) ((hp.restrict U).liftSimplex ρ g))
      ⟨ext_toMap fun t => ?_, h2⟩).symm
    exact congrArg Subtype.val (congrArg (fun q => toMap q t) h1)

/-- **The lifts of a relative fundamental chain.**  If the chain `z` of `X` restricts to the
fundamental chains of the open set `U`, the sum of its lifts restricts to those of the preimage. -/
theorem IsCocycleCover.exists_restrict_liftChain [T2Space X] (hp : IsCocycleCover a p b)
    (hc : IsCoveringMap p) (U : Set X) {n : ℕ} {O : singularChain U n → U → Prop}
    (hO : IsOrientation O) {z : singularChain X n}
    (hz : ∀ K : Set U, IsCompact K → ∃ c, IsOrientedFundamentalChain O K c ∧
      HomologousRel (Subtype.val '' K)ᶜ z (singularChainPush n (subsetInclusion U) c))
    {L : Set (p ⁻¹' U)} (hL : IsCompact L) :
    ∃ c, IsOrientedFundamentalChain (pullbackOrientation
        ⟨U.restrictPreimage p, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩ O) L c ∧
      HomologousRel (Subtype.val '' L)ᶜ (hp.liftChain n z)
        (singularChainPush n (subsetInclusion (p ⁻¹' U)) c) := by
  obtain ⟨c, hc', hzc⟩ := hz (U.restrictPreimage p '' L) (hL.image
    ((p.continuous.comp continuous_subtype_val).subtype_mk _))
  refine ⟨(hp.restrict U).liftChain n c, ((hp.restrict U).isOrientedFundamentalChain_liftChain
    (hc.restrictPreimage U) hO hc').mono (subset_preimage_image _ _), ?_⟩
  rw [← hp.liftChain_singularChainPush]
  refine (hp.homologousRel_liftChain hzc).mono fun y hy hyL => ?_
  obtain ⟨w, hw, rfl⟩ := hyL
  exact absurd ⟨_, mem_image_of_mem _ hw, rfl⟩ hy

end Knot.CassonGordon
