import Canon.Lemmas.DiscEmbedding.Grope.CompactRelations
import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops

/-!
# Punctured dual tori in an open set

The setting of the disjoint dual discs: an open set `W`, the complement of finitely many cores
and of what was built so far, and for each core a family of tori which at levels `w.re ≤ 0` are
punctured at one point of the core and otherwise lie in `W`, close down on what is missing from
`W` as the level falls, and have both curves null-homotopic in `W`.

A dual disc is a thickened disc in `W` which near its rim is the torus of one level minus a small
disc about the puncture.  When it and the small disc are removed from `W`, deep enough levels
still miss them; the point of the construction is that the curves stay null-homotopic as well.

## Main definitions

* `DiscEmbedding.DualSystem`: the tori.
* `DiscEmbedding.DualDisc`: a dual disc at a level of one of them.
* `DiscEmbedding.IsInCommutatorKer`: a curve of a torus lies in the commutator subgroup of the
  kernel of a bigger open set.

## Main results

* `DiscEmbedding.DualSystem.exists_notMem_block`: deep levels miss it.
* `DiscEmbedding.IsTube.translate_snd`: a tube with translated fibre coordinate.
-/

open Set Metric Function Complex
open FundamentalGroup (RepresentsLoop)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

/-- Tori in `W`, punctured at the points over the periods, with null-homotopic curves. -/
structure DualSystem (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (W : Set M) (ι : Type*) where
  /-- The tori. -/
  torus : ι → ℂ × ℂ → M
  /-- Each is a family of tori. -/
  isTube : ∀ i, IsTube J gaussLattice (torus i)
  /-- At levels up to `0` they lie in `W` exactly away from the punctures. -/
  mem_iff : ∀ i z w, w.re ≤ 0 → (torus i (z, w) ∈ W ↔ z ∉ gaussLattice)
  /-- Low tori avoid every compact set of `W`. -/
  thin : ∀ K ⊆ W, IsCompact K → ∃ N : ℝ, ∀ i z w, w.re < N → torus i (z, w) ∉ K
  /-- Two tori are the same or are disjoint at levels up to `0`. -/
  eq_or_ne : ∀ i k, torus i = torus k ∨ ∀ p q : ℂ × ℂ, p.2.re ≤ 0 → torus i p ≠ torus k q
  /-- The first curve is null-homotopic in `W`. -/
  null_fst : ∀ i w, w.re ≤ 0 → IsNullIn W (torus i) (Complex.I / 2) 1 w
  /-- The second curve is null-homotopic in `W`. -/
  null_snd : ∀ i w, w.re ≤ 0 → IsNullIn W (torus i) (1 / 2) Complex.I w

variable {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {W : Set M} {ι : Type*}

/-- A tube with its fibre coordinate translated is a tube. -/
theorem IsTube.translate_snd {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R) (c : ℂ) :
    IsTube J Λ fun p => R (p.1, c + p.2) :=
  isTube_comp isOpen_univ h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p)
    (fun p _ => h.mem_interior p) (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
    (fun q => by
      refine ⟨_, hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_add c), fun a b h => ?_⟩
      simpa [Prod.ext_iff] using h)
    (fun _ => mem_univ _)
    fun p q => by simp [h.eq_iff]

/-- Any element which the loop `s ↦ R (c + s d, w)` of `S` represents lies in the commutator
subgroup of the kernel of `π₁ S → π₁ Y`. -/
def IsInCommutatorKer {S Y : Set M} (h : S ⊆ Y) (R : ℂ × ℂ → M) (c d w : ℂ) : Prop :=
  ∃ γ : C(Circle, S), (∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = R (c + s * d, w)) ∧
    ∀ (y : S) (g : FundamentalGroup S y), RepresentsLoop g γ →
      g ∈ ⁅(inclusionHom h y).ker, (inclusionHom h y).ker⁆

/-- A thickened disc in `W` whose germ at the rim is that of the torus of one level outside a
small disc about its puncture. -/
structure DualDisc (S : DualSystem J W ι) (i : ι) where
  /-- The level. -/
  level : ℝ
  /-- The radius of the small disc. -/
  holeRadius : ℝ
  /-- The disc. -/
  disc : PlumbedDiscs J M Unit
  /-- The level is at most `0`. -/
  level_nonpos : level ≤ 0
  /-- The small disc is small. -/
  holeRadius_mem : 0 < holeRadius ∧ holeRadius < 1 / 4
  /-- Near its rim the disc is the torus, the small disc turned inside out. -/
  germ : ∃ r' < (1 : ℝ), ∀ x v : ℂ, r' < ‖x‖ → ‖x‖ < 2 → ‖v‖ < disc.radius →
    disc.toFun () (x, v) = S.torus i (holeRadius / x, level + v)
  /-- The disc lies in `W`. -/
  support_subset : disc.support ⊆ W
  /-- It meets the small disc in the rim alone. -/
  torus_mem : ∀ z : ℂ, ‖z‖ < holeRadius → S.torus i (z, (level : ℂ)) ∉ disc.support

namespace DualDisc

variable {S : DualSystem J W ι} {i : ι}

/-- The small disc about the puncture. -/
def hole (δ : DualDisc S i) : Set M :=
  (fun z => S.torus i (z, (δ.level : ℂ))) '' closedBall 0 δ.holeRadius

/-- What a dual disc takes away from `W`: the disc and the small disc about the puncture. -/
def block (δ : DualDisc S i) : Set M := δ.disc.support ∪ δ.hole

/-- The hole is compact. -/
theorem isCompact_hole (δ : DualDisc S i) : IsCompact δ.hole :=
  (isCompact_closedBall _ _).image ((S.isTube i).contMDiff.continuous.comp (by fun_prop))

/-- The small disc is in `W` away from its centre. -/
theorem mem_of_ne_zero (δ : DualDisc S i) {z : ℂ} (hz : ‖z‖ ≤ δ.holeRadius) (h0 : z ≠ 0) :
    S.torus i (z, (δ.level : ℂ)) ∈ W := by
  refine (S.mem_iff i z _ (by simpa using δ.level_nonpos)).2 fun hl => ?_
  have h1 := one_le_norm_of_mem_gaussLattice hl h0
  linarith [δ.holeRadius_mem.2]

/-- The block is compact. -/
theorem isCompact_block (δ : DualDisc S i) : IsCompact δ.block := by
  refine IsCompact.union ?_ δ.isCompact_hole
  refine isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn ?_
  exact (δ.disc.contMDiffOn j).continuousOn.comp (by fun_prop) fun x hx =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
      mem_ball_self δ.disc.radius_pos⟩

end DualDisc

namespace DualSystem

variable [T2Space M] {i : ι}

omit [T2Space M] in
/-- A point determines the level. -/
theorem level_eq (S : DualSystem J W ι) (i k : ι) (p q : ℂ × ℂ) (hp : p.2.re ≤ 0)
    (h : S.torus i p = S.torus k q) : p.2.re = q.2.re := by
  rcases S.eq_or_ne i k with he | hne
  · exact congrArg Complex.re (((S.isTube k).eq_iff p q).1 (he ▸ h)).1
  · exact absurd h (hne p q hp)

omit [T2Space M] in
/-- Deep levels meet the block of a dual disc in their punctures alone. -/
theorem exists_notMem_block (S : DualSystem J W ι) (δ : DualDisc S i) :
    ∃ N : ℝ, ∀ k z w, w.re < N → z ∉ gaussLattice → S.torus k (z, w) ∉ δ.block := by
  obtain ⟨N, hN⟩ := S.thin δ.disc.support δ.support_subset
    (isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn
      ((δ.disc.contMDiffOn j).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
          mem_ball_self δ.disc.radius_pos⟩))
  refine ⟨min N δ.level, fun k z w hw hz h => ?_⟩
  rcases h with h | ⟨z', -, he⟩
  · exact hN k z w (hw.trans_le (min_le_left _ _)) h
  · have h2 : δ.level = w.re := by
      simpa using S.level_eq i k (z', (δ.level : ℂ)) (z, w) (by simpa using δ.level_nonpos) he
    linarith [min_le_right N δ.level]

end DualSystem

end DiscEmbedding
