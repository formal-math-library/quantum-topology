/-
The groups of the stages of some filled strands and of their surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CappedGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandArcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.TubeTurn
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain

/-!
# The groups of the stages of strands

With some strands filled the group of the stage is that of the first piece with the circles at
their ends killed, and the group of the punctured stage surface is that of what lies outside the
discs with the circles of the filled strands killed.  A circle at an end of an unfilled strand is
not killed, when the surface stays injective with the strands filled.

## Main results

* `CyclicSurgery.Split.exists_stage_quotient`, `ker_map_stage_strands`, `exists_strands_group`,
  `exists_strands_group_of_clopen`
* `CyclicSurgery.Split.circle_notMem_filled`
-/

open Set Function Metric Topology Real FundamentalGroup
open scoped NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

open TubedPosition.SolidParam

/-- A map with bijective homomorphism of groups at a point has it at any name of the image. -/
theorem bijective_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {x : X} {y : Y} (h : f x = y) (hb : Bijective (FundamentalGroup.map f x)) :
    Bijective (mapOfEq f h) := by
  subst h
  convert hb using 1
  exact funext fun c => mapOfEq_rfl_apply f c

namespace Split

section Stage

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [T2Space W] {S : Split M}
  {P : TubedPosition W} (E : P.SolidParam) {j : M → W} (hnum : P.num = S.num)
  (hj : IsEmbedding j) (hone : P.pieceOne = j '' S.pieceOne)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  [PathConnectedSpace S.surface] [PathConnectedSpace S.pieceOne]

include hnum hj hone hpos in
/-- **The group of the stage of some strands.** -/
theorem exists_stage_quotient (x₀ : S.surface) (L : Finset ℕ)
    (k : C(S.pieceOne, E.stage (strandArcs P.num L))) (hk : ∀ z, (k z : W) = j z) :
    ∃ θ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L) ≃*
        FundamentalGroup (E.stage (strandArcs P.num L)) (k (Set.inclusion inter_subset_left x₀)),
      ∀ g, θ (QuotientGroup.mk g) = FundamentalGroup.map k _ g := by
  set x : S.pieceOne := Set.inclusion inter_subset_left x₀
  let L' : Set ℕ := (fun i => 2 * i + 1) '' L
  obtain ⟨hsur, hker⟩ := S.ker_map_stage E (isArcs_strandArcs P.num_pos L) hj hone hpos
    (L := L') (by rintro _ ⟨i, -, rfl⟩; exact odd_two_mul_add_one i)
    (by
      rintro _ ⟨i, hi, rfl⟩
      rw [← hnum]
      exact mem_strandArcs.2 ⟨i, hi, _, ⟨le_rfl, by linarith⟩, rfl⟩)
    (fun θ hθ => by
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_strandArcs.1 hθ
      exact ⟨_, ⟨i, hi, rfl⟩, t, ht, by rw [hnum]⟩) hk x
  have hK : S.circleKernel x L' = S.circleKernel x (filledCircles L) := by
    refine le_antisymm (S.circleKernel_mono x ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, hi, .inl rfl⟩
    · rw [S.circleKernel_filledCircles x₀ L]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [show L' = (· + 1) '' ((2 * ·) '' (L : Set ℕ)) by simp only [L', image_image],
        S.circleKernel_eq_normalClosure_map x₀]
      exact Subgroup.subset_normalClosure ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (hker.trans hK).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsur), fun g => rfl⟩

omit [PathConnectedSpace S.surface] in
include hnum hj hone hpos in
/-- **The stage of some strands at any point of the first piece.** -/
theorem ker_map_stage_strands (L : Finset ℕ) (k : C(S.pieceOne, E.stage (strandArcs P.num L)))
    (hk : ∀ z, (k z : W) = j z) (x : S.pieceOne) :
    Surjective (FundamentalGroup.map k x) ∧
      (FundamentalGroup.map k x).ker = S.circleKernel x (filledCircles L) := by
  have hlow : ∀ l ∈ filledCircles L,
      Circle.exp (π * l / S.num) ∈ strandArcs P.num L := fun l hl =>
    hnum ▸ (mem_caps_strandArcs.2 ⟨l, hl, rfl⟩).1
  let L' : Set ℕ := (fun i => 2 * i + 1) '' L
  have hL' : L' ⊆ filledCircles L := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi, .inl rfl⟩
  obtain ⟨hsur, hker⟩ := S.ker_map_stage E (isArcs_strandArcs P.num_pos L) hj hone hpos
    (L := L') (by rintro _ ⟨i, -, rfl⟩; exact odd_two_mul_add_one i) (fun l hl => hlow l (hL' hl))
    (fun θ hθ => by
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_strandArcs.1 hθ
      exact ⟨_, ⟨i, hi, rfl⟩, t, ht, by rw [hnum]⟩) hk x
  exact ⟨hsur, le_antisymm (hker.le.trans (S.circleKernel_mono x hL'))
    (S.circleKernel_le_ker_map_stage E hpos hlow hk x)⟩

end Stage

section Punctured

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
  [SecondCountableTopology W] {S : Split M} {P : TubedPosition W} (E : P.SolidParam)
  (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} (hnum : P.num = S.num) (hj : IsEmbedding j)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))

include hW hflat hnum hj hpos in
/-- **The group of a punctured part of the surface of some strands.** -/
theorem exists_strands_group_of_clopen {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num)
    (hK : K ⊆ Finset.range P.num) (hLK : Disjoint L K) {C : Set W}
    (hC : C ⊆ E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K)) (hCc : IsClosed C)
    (hrest : IsClosed (E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K) \ C))
    {Y : Set M} [PathConnectedSpace Y]
    (hY : j '' Y = C \ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num L ∪ strandArcs P.num K)))
    {X : Type} [TopologicalSpace X] (Φ : X ≃ₜ C) {Q : Set X}
    (hQ : ∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres (strandArcs P.num K))
    (s : C(Y, (Qᶜ : Set X))) (hs : ∀ y, (Φ (s y) : W) = j y) (x : Y) :
    Surjective (FundamentalGroup.map s x) ∧
      (FundamentalGroup.map s x).ker = S.circleKernel x (filledCircles L) := by
  let U := strandArcs P.num L ∪ strandArcs P.num K
  let e : (Qᶜ : Set X) ≃ₜ ↥(C \ E.centres (strandArcs P.num K)) :=
    { toFun := fun p => ⟨Φ p, (Φ p).2, fun h => p.2 ((hQ _).2 h)⟩
      invFun := fun y => ⟨Φ.symm ⟨y, y.2.1⟩, fun h => y.2.2 (by
        simpa using (hQ _).1 h)⟩
      left_inv := fun p => Subtype.ext (Φ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨hsur, hker⟩ := exists_punctured_group_of_clopen E (isArcs_strandArcs P.num_pos L)
    (isArcs_strandArcs P.num_pos K) (disjoint_strandArcs P.num_pos hL hK hLK) hW hflat hj hpos
    hC hCc hrest hY x (L := filledCircles L) (fun θ hθ => by
      obtain ⟨k, hk, rfl⟩ := mem_caps_strandArcs.1 hθ
      exact ⟨k, hk, by rw [hnum]⟩)
    ((⟨e, e.continuous⟩ : C(_, _)).comp s) fun y => hs y
  have he := FundamentalGroup.map_homeomorph_bijective e (s x)
  refine ⟨fun c => ?_, le_antisymm (fun c hc => hker ?_) ?_⟩
  · obtain ⟨d, hd⟩ := hsur (FundamentalGroup.map ⟨e, e.continuous⟩ (s x) c)
    rw [map_comp_apply] at hd
    exact ⟨d, he.1 hd⟩
  · rw [MonoidHom.mem_ker, map_comp_apply, MonoidHom.mem_ker.1 hc, map_one]
  -- the circles of the filled strands bound discs
  refine S.circleKernel_le_ker _ fun l hl g hg u c m => ?_
  have hθ : Circle.exp (π * l / S.num) ∈ caps P (strandArcs P.num L) :=
    hnum ▸ mem_caps_strandArcs.2 ⟨l, hl, rfl⟩
  set θ := Circle.exp (π * l / S.num)
  have hUm : ∀ z : ℂ, E.hat (z, θ) ∈ C := fun z =>
    E.hat_mem_of_clopen hCc hrest (z := ((1 : Circle) : ℂ)) ⟨.inl hθ.1, hθ.2⟩ (by
      rw [hat_rim E hpos, show j (S.torus (1, θ)) = j (g 1) from congrArg j (hg 1).symm]
      exact (hY.subset (mem_image_of_mem j (g 1).2)).1) z
  let D : C(ℂ, (Qᶜ : Set X)) :=
    ⟨fun z => ⟨Φ.symm ⟨E.hat (z, θ), hUm z⟩, fun h => by
      obtain ⟨⟨w, η⟩, ⟨-, hη⟩, he⟩ : E.hat (z, θ) ∈ E.centres (strandArcs P.num K) := by
        simpa using (hQ _).1 h
      obtain rfl : η = θ := congrArg Prod.snd (E.isOpenEmbedding_hat.injective he)
      exact disjoint_left.1 (disjoint_strandArcs P.num_pos hL hK hLK) hθ.1 hη.1⟩,
      (Φ.symm.continuous.comp
        ((E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).subtype_mk _)).subtype_mk _⟩
  have hnull : (s.comp g).Nullhomotopic := by
    have h1 : s.comp g = D.comp ⟨fun v : Circle => (v : ℂ), by fun_prop⟩ :=
      ContinuousMap.ext fun v => Subtype.ext (Φ.injective (Subtype.ext (by
        show (Φ (s (g v)) : W) = (Φ (Φ.symm ⟨E.hat ((v : ℂ), θ), hUm v⟩) : W)
        rw [hs, hg, Homeomorph.apply_symm_apply]
        exact (hat_rim E hpos v θ).symm)))
    rw [h1]
    exact ((contractible_iff_id_nullhomotopic ℂ).1 inferInstance).comp_right D |>.comp_left _
  have h := Canon.killsLoopsThrough_of_nullhomotopic
    (MonoidHom.id (FundamentalGroup (Qᶜ : Set X) (s x))) hnull u (c.map s.continuous) m
  refine Eq.trans ?_ h
  refine congrArg qmk ?_
  beta_reduce
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

include hW hflat hnum hj hpos in
/-- **The group of the punctured surface of some strands.** -/
theorem exists_strands_group {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num)
    (hK : K ⊆ Finset.range P.num) (hLK : Disjoint L K) {Y : Set M} [PathConnectedSpace Y]
    (hY : j '' Y = E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K) \
      E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num L ∪ strandArcs P.num K)))
    {X : Type} [TopologicalSpace X]
    (Φ : X ≃ₜ E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K)) {Q : Set X}
    (hQ : ∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres (strandArcs P.num K))
    (s : C(Y, (Qᶜ : Set X))) (hs : ∀ y, (Φ (s y) : W) = j y) (x : Y) :
    Surjective (FundamentalGroup.map s x) ∧
      (FundamentalGroup.map s x).ker = S.circleKernel x (filledCircles L) :=
  exists_strands_group_of_clopen E hW hflat hnum hj hpos hL hK hLK subset_rfl
    (E.frontier_stage ((isArcs_strandArcs P.num_pos L).union (isArcs_strandArcs P.num_pos K))
      hflat ▸ isClosed_frontier) (by simp) hY Φ hQ s hs x

end Punctured

section Alive

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface]
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (x₀ : S.surface) {L : Finset ℕ} (hL : L ⊆ Finset.range S.num)
  (hinjL : (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
    (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L))

include hor hbd hflat hL hinjL in
/-- **An unfilled circle stays alive.** -/
theorem circle_notMem_filled {m : ℕ} (hm : m < S.num) (hmL : m ∉ L) {k : ℕ}
    (hk : k = 2 * m + 1 ∨ k = 2 * m + 2) {y : FundamentalGroup S.surface x₀}
    (hy : RepresentsLoop y (S.surfaceCircle k)) :
    S.surfaceHomOne x₀ y ∉
      S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L) := by
  have := hor.1.t2Space
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  set K := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) (filledCircles L)
  have hlow : ∀ y : FundamentalGroup S.surface x₀,
      RepresentsLoop y (S.surfaceCircle (2 * m + 1)) → S.surfaceHomOne x₀ y ∉ K := by
    intro y hy hmem
    obtain ⟨g, -, hgen⟩ := S.exists_pairGenerators hor hbd hsurf hflat
    obtain ⟨θ₀, θ, hθ₀, -, -, -, ⟨e, he⟩, -⟩ := hgen (2 * m + 1) x₀
    have hothers : filledCircles L ⊆ S.otherCircles (2 * m + 1) := by
      rintro _ ⟨i, hi, h⟩
      have hin := Finset.mem_range.1 (hL hi)
      have hne : i ≠ m := fun h => hmL (h ▸ hi)
      constructor <;> intro hmod <;> rcases h with rfl | rfl
      · exact hne ((filledCircles_modEq hin hm (.inl rfl) (.inl rfl)).1 hmod).1
      · exact hne ((filledCircles_modEq hin hm (.inr rfl) (.inl rfl)).1 hmod).1
      · exact hne ((filledCircles_modEq hin hm (.inl rfl) (.inr rfl)).1 hmod).1
      · exact hne ((filledCircles_modEq hin hm (.inr rfl) (.inr rfl)).1 hmod).1
    obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj he)
    have h1 : θ₀ (FreeGroup.of (Sum.inr ()) ^ (e : ℤ)) ∈
        S.circleKernel x₀ (S.otherCircles (2 * m + 1)) := by
      rw [map_zpow, ← hc]
      exact S.circleKernel_mono x₀ hothers
        ((S.circleKernel_normal x₀ _).conj_mem _ (hinjL hmem) c)
    have h2 : FreeGroup.of (Sum.inr ()) ^ (e : ℤ) = (1 : FreeGroup ((Fin g × Fin 2) ⊕ Unit)) :=
      Subgroup.mem_bot.1 (hθ₀ ▸ h1)
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp at h2
  rcases hk with rfl | rfl
  · exact hlow y hy
  intro hmem
  obtain ⟨a, a', u, ha, ha', hu, -⟩ := S.exists_tube_turn hsurf (2 * m + 1) x₀
  obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj ha')
  refine hlow a ha ?_
  have h1 : S.surfaceHomOne x₀ a' ∈ K := by
    rw [← hc, map_mul, map_mul, map_inv]
    exact (S.circleKernel_normal _ _).conj_mem _ hmem _
  have h2 := congrArg (S.tubedHomOne x₀ m) hu
  rw [map_mul, map_mul, map_inv] at h2
  rw [← DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ m) a, MonoidHom.comp_apply, ← h2,
    ← MonoidHom.comp_apply, DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ m) a']
  exact (S.circleKernel_normal _ _).conj_mem _ h1 _

end Alive

end Split

end CyclicSurgery

end
