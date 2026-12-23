/-
Surfaces in `G × ℝ` crossed once by the lines project to the surface `G` by degree one.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surface.BorderedGroup
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Bridge.Proofs.Covering.LineDegreeOne
import Canon.Lemmas.FurtherNotions.Hopfian
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PlanarLoops
import Canon.Lemmas.Surface.PlanarProduct
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Surface.ChiMinus
import Canon.Surface.ConjugacyProblem.Proofs.ResidualFinite

/-!
# Degree one projections of surfaces in `G × ℝ`

Let `G` and `S` be compact connected surfaces, `S` collared in `G × ℝ` and crossed algebraically
once by a line `{x} × ℝ`. Then the projection `S → G` is onto on fundamental groups, as a lift of
the collar to a covering is crossed once only if the covering has one sheet; and `S` has boundary
exactly when `G` has. So `χ₋ S ≥ χ₋ G`, and with equality the projection is an isomorphism on
fundamental groups, free groups and surface groups being Hopfian.

## Main results

* `Surface.IsOfType.bijective_of_surjective`: a surjection between the fundamental groups of two
  surfaces of the same `χ₋ > 0`, both closed or both bordered, is bijective.
* `Surface.IsOfType.surjective_map_of_crossed_once`, `Surface.IsOfType.eq_zero_iff_of_crossed_once`:
  the projection is onto and the boundaries go together.
* `Surface.IsOfType.degreeOne_of_separates`: the conclusions for a surface separating the two
  ends of a line.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real unitInterval

namespace Surface

/-! ### Fundamental groups -/

/-- The fundamental group of a closed surface is the standard surface group. -/
theorem IsOfType.nonempty_mulEquiv_surfaceGroup {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (x : S) :
    Nonempty (FundamentalGroup S x ≃*
      Canon.CharacterVariety.CharacterRigidity.SurfaceGroup g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  let e' : S ≃ₜ standard g :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨f⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (e' x)
  obtain ⟨c⟩ := e'.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  let em : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun z => if z.2 = 0 then Sum.inl z.1 else Sum.inr z.1
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun z => by
        obtain ⟨i, b⟩ := z
        fin_cases b <;> simp }
  have hrel : FreeGroup.freeGroupCongr em (surfaceRelator g) =
      Canon.SurfaceWord.orientableWord g := by
    rw [surfaceRelator, Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    simp [em, commutatorElement_def]
  exact ⟨c.trans (f.trans ((PresentedGroup.equivPresentedGroup _ em).trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [image_singleton, hrel]))))⟩

/-- A surjection between the fundamental groups of two closed surfaces of one genus is
bijective. -/
theorem IsOfType.bijective_of_surjective_closed {S G : Type} [TopologicalSpace S]
    [TopologicalSpace G] {g : ℕ} (hG : IsOfType G g 0 0) (hS : IsOfType S g 0 0) {s : S} {x : G}
    {f : FundamentalGroup S s →* FundamentalGroup G x} (hf : Surjective f) : Bijective f := by
  obtain ⟨a⟩ := hS.nonempty_mulEquiv_surfaceGroup s
  obtain ⟨b⟩ := hG.nonempty_mulEquiv_surfaceGroup x
  have := NormalSurfaces.Conjugacy.residuallyFinite_orientableWord g
  have : Group.FG (PresentedGroup {Canon.SurfaceWord.orientableWord g}) := QuotientGroup.fg _
  have := FurtherNotions.injective_of_surjective_endomorphism
    (f := (b.toMonoidHom.comp f).comp a.symm.toMonoidHom)
    ((b.surjective.comp hf).comp a.symm.surjective)
  exact ⟨fun u v huv => a.injective (this (by simp [huv])), hf⟩

/-- **A surjection between the fundamental groups of two surfaces with the same `χ₋ > 0`**, both
closed or both bordered, is bijective. -/
theorem IsOfType.bijective_of_surjective {S G : Type} [TopologicalSpace S] [TopologicalSpace G]
    {g n g' n' : ℕ} (hG : IsOfType G g n 0) (hS : IsOfType S g' n' 0) (hχ : 2 < 2 * g + n)
    (hn : n' = 0 ↔ n = 0) (heq : chiMinusOfType g' n' = chiMinusOfType g n) {s : S} {x : G}
    {f : FundamentalGroup S s →* FundamentalGroup G x} (hf : Surjective f) : Bijective f := by
  refine ⟨?_, hf⟩
  unfold chiMinusOfType at heq
  obtain rfl | hpos := Nat.eq_zero_or_pos n
  · obtain rfl := hn.2 rfl
    obtain rfl : g' = g := by omega
    exact (hG.bijective_of_surjective_closed hS hf).1
  · have hpos' : 0 < n' := Nat.pos_of_ne_zero fun h => hpos.ne' (hn.1 h)
    obtain ⟨a⟩ := hS.nonempty_mulEquiv_freeGroup hpos' s
    obtain ⟨b⟩ := hG.nonempty_mulEquiv_freeGroup hpos x
    let a' := a.trans (FreeGroup.freeGroupCongr
      (finCongr (show 2 * g' + n' - 1 = 2 * g + n - 1 by omega)))
    have := Canon.injective_of_surjective_freeGroup
      (f := (b.toMonoidHom.comp f).comp a'.symm.toMonoidHom)
      ((b.surjective.comp hf).comp a'.symm.surjective)
    intro u v huv
    exact a'.injective (this (by simp [huv]))

/-- A surjection of fundamental groups does not lower `χ₋`, for two surfaces both closed or both
bordered. -/
theorem IsOfType.chiMinusOfType_le_of_surjective {S G : Type} [TopologicalSpace S]
    [TopologicalSpace G] {g n g' n' : ℕ} (hG : IsOfType G g n 0) (hS : IsOfType S g' n' 0)
    (hn : n' = 0 ↔ n = 0) {s : S} {x : G} {f : FundamentalGroup S s →* FundamentalGroup G x}
    (hf : Surjective f) : chiMinusOfType g n ≤ chiMinusOfType g' n' := by
  obtain ⟨k, ⟨a⟩, hk, hk0⟩ := hS.exists_addEquiv_abelianization s
  obtain ⟨l, ⟨b⟩, hl, hl0⟩ := hG.exists_addEquiv_abelianization x
  have hab : Surjective (Abelianization.map f) := fun y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := hf y
    exact ⟨Abelianization.of z, rfl⟩
  let F : (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ) :=
    ((b.toAddMonoidHom.comp (MonoidHom.toAdditive (Abelianization.map f))).comp
      a.symm.toAddMonoidHom).toIntLinearMap
  have := LinearMap.finrank_range_le F
  rw [LinearMap.range_eq_top.2 ((b.surjective.comp hab).comp a.symm.surjective),
    finrank_top] at this
  simp only [Module.finrank_pi, Fintype.card_fin] at this
  unfold chiMinusOfType
  rcases Nat.eq_zero_or_pos n with h | h
  · have := hk0 (hn.2 h); have := hl0 h; have := hn.2 h; omega
  · have hpos' : 0 < n' := Nat.pos_of_ne_zero fun h' => h.ne' (hn.1 h')
    have := hk hpos'; have := hl h; omega

/-! ### The projection -/

variable {G S : Type} [TopologicalSpace G] [TopologicalSpace S] {g n g' n' : ℕ}
  (hG : IsOfType G g n 0) (hS : IsOfType S g' n' 0) {c : S × Ioo (-1 : ℝ) 1 → G × ℝ}
  (hc : IsOpenEmbedding c) {p : C(S, G)} (hp : ∀ s, p s = (c (s, ⟨0, by norm_num⟩)).1)
  {ρ : C(ℝ, ℝ)} (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) {x : G}
  {a : C(ℝ, ℝ)} (ha : ∀ t z, c z = (x, t) → Circle.exp (a t) = Circle.exp (2 * π * ρ z.2))
  (ha' : ∀ t, (x, t) ∉ range c → Circle.exp (a t) = 1) (habot : ∀ᶠ t in atBot, a t = 0)
  {e : ℝ} (he : |e| = 2 * π) (hatop : ∀ᶠ t in atTop, a t = e)

include hG hS hc hp h0 h1 ha ha' habot he hatop in
/-- **A surface crossed once projects onto on fundamental groups.** -/
theorem IsOfType.surjective_map_of_crossed_once (s : S) :
    Surjective (FundamentalGroup.map p s) := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have := hG.connectedSpace
  have := hG.t2Space
  have := hG.locallyPathConnectedSpace
  obtain ⟨W, _, w, hw⟩ := hG.isTopologicalManifold.toOther.exists_isUniversalCover
  have : PathConnectedSpace G := hG.pathConnectedSpace
  exact CrossingLine.surjective_map_of_crossed_once hw hc hp h0 h1 ha ha' habot he hatop s

omit hp ha ha' habot he hatop h0 h1 in
include hG hS hc in
/-- Planar points of a collared surface lie over planar points. -/
theorem IsOfType.isPlanarAt_iff_of_collar (v : S × Ioo (-1 : ℝ) 1) :
    IsPlanarAt v.1 ↔ IsPlanarAt (c v).1 := by
  have hT : ∀ t : Ioo (-1 : ℝ) 1, ∃ ψ : OpenPartialHomeomorph (Ioo (-1 : ℝ) 1) ℝ, t ∈ ψ.source :=
    fun t => by
      have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨t⟩
      exact ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ t⟩
  have h₁ := isPlanarAt_iff_of_isLocalHomeomorph hT hS (fun u => c (u.2, u.1))
    (hc.comp (Homeomorph.prodComm _ _).isOpenEmbedding).isLocalHomeomorph v.2 v.1
  have h₂ := isPlanarAt_iff_of_isLocalHomeomorph
    (fun t : ℝ => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hG (fun u => (u.2, u.1))
    (Homeomorph.prodComm ℝ G).isLocalHomeomorph (c v).2 (c v).1
  exact h₁.trans h₂.symm

include hG hS hc h0 h1 ha ha' habot he hatop in
/-- **A surface crossed once has boundary exactly when the base has.** -/
theorem IsOfType.eq_zero_iff_of_crossed_once : n' = 0 ↔ n = 0 := by
  have := hS.compactSpace
  have := hG.connectedSpace
  have := hG.t2Space
  have hall : ∀ {F : Type} [TopologicalSpace F] {g₀ n₀ : ℕ}, IsOfType F g₀ n₀ 0 →
      ((∀ s : F, IsPlanarAt s) ↔ n₀ = 0) := fun h₀ =>
    h₀.isTopologicalManifold.boundary_eq_empty_iff.symm.trans
      h₀.topManifold_boundary_eq_empty_iff
  rw [← hall hS, ← hall hG]
  refine ⟨fun h y => ?_,
    fun h s => (hG.isPlanarAt_iff_of_collar hS hc (s, ⟨0, by norm_num⟩)).2 (h _)⟩
  obtain ⟨z, -, rfl⟩ := CrossingLine.exists_mem_collar hc h0 h1 ha ha' habot
    (e := e) (fun h => by simp [h, Real.pi_ne_zero] at he) hatop y
  exact (hG.isPlanarAt_iff_of_collar hS hc z).1 (h _)

omit ha ha' habot he hatop h0 h1 in
include hG hS hc hp in
/-- **The degree one projection.** If a collared surface in `G × ℝ` separates the two ends of a
line, its projection is onto on fundamental groups, the two surfaces have boundary together,
`χ₋` of the surface is at least that of `G`, and with equality and `χ(G) < 0` the projection is
bijective on fundamental groups. -/
theorem IsOfType.degreeOne_of_separates {A B : Set (G × ℝ)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcov : A ∪ B = (range fun s => c (s, ⟨0, by norm_num⟩))ᶜ) {x : G}
    {R : ℝ} (hline : ∀ t ≥ R, (x, -t) ∈ A ∧ (x, t) ∈ B) :
    (∀ s, Surjective (FundamentalGroup.map p s)) ∧ (n' = 0 ↔ n = 0) ∧
      chiMinusOfType g n ≤ chiMinusOfType g' n' ∧
      (2 < 2 * g + n → chiMinusOfType g' n' = chiMinusOfType g n →
        ∀ s, Bijective (FundamentalGroup.map p s)) := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hG.connectedSpace
  have := hG.t2Space
  let ρ : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (t + 1 / 2)), by fun_prop⟩
  have h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1 := fun t ht => by
    show max 0 (min 1 (t + 1 / 2)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hZ : c '' {z | (z.2 : ℝ) = 0} = range fun s => c (s, ⟨0, by norm_num⟩) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun s => ⟨_, rfl, rfl⟩)
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    exact ⟨s, congrArg (fun u => c (s, u)) (Subtype.ext ht.symm)⟩
  rw [← hZ] at hcov
  obtain ⟨w, e, he, hwc, hw1, hwA, hwB⟩ := CrossingLine.exists_step_of_separates hc h0 h1 hA hB
    hAB (hline R le_rfl).2 ⟨_, (hline R le_rfl).1⟩ hcov.ge
    (subset_compl_iff_disjoint_right.1 (subset_union_left.trans hcov.le))
    (subset_compl_iff_disjoint_right.1 (subset_union_right.trans hcov.le))
  obtain ⟨R', hR'⟩ := ((CrossingLine.isCompact_core hc.continuous).image
    continuous_snd).isBounded.exists_norm_le
  let a : C(ℝ, ℝ) := w.comp ⟨fun t => (x, t), by fun_prop⟩
  have hfar : ∀ t, R' < |t| → (x, t) ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} :=
    fun t ht h => (hR' t ⟨_, h, rfl⟩).not_gt ht
  have ha : ∀ t z, c z = (x, t) → Circle.exp (a t) = Circle.exp (2 * π * ρ z.2) := fun t z hz => by
    show Circle.exp (w (x, t)) = _
    rw [← hz, hwc]
  have ha' : ∀ t, (x, t) ∉ range c → Circle.exp (a t) = 1 := fun t ht => hw1 _ ht
  have habot : ∀ᶠ t in atBot, a t = 0 := by
    filter_upwards [eventually_le_atBot (-R), eventually_lt_atBot (-|R'|)] with t ht ht'
    exact hwA _ ⟨by simpa using (hline (-t) (by linarith)).1,
      hfar t (by linarith [neg_le_abs t, le_abs_self R'])⟩
  have hatop : ∀ᶠ t in atTop, a t = e := by
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop |R'|] with t ht ht'
    exact hwB _ ⟨(hline t ht).2, hfar t (by linarith [le_abs_self t, le_abs_self R'])⟩
  have hn := hG.eq_zero_iff_of_crossed_once hS hc h0 h1 ha ha' habot he hatop
  have hsur := hG.surjective_map_of_crossed_once hS hc hp h0 h1 ha ha' habot he hatop
  obtain ⟨s⟩ := hS.connectedSpace.toNonempty
  exact ⟨hsur, hn, hG.chiMinusOfType_le_of_surjective hS hn (hsur s),
    fun hχ heq s => hG.bijective_of_surjective hS hχ hn heq (hsur s)⟩

end Surface

end
