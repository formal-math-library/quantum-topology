import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique
import Canon.Lemmas.Surface.FirstCohomologyRank

/-!
# The maps to the circle of a standard surface with holes

The classes of maps to the circle of the standard surface of genus `g` with `h > 0` holes have
rank at most `2 g + h - 1`, and `2 g` without holes.  The closed discs of such a surface are only
embedded topologically; every map extends to the surface with slightly smaller holes, whose rims
are bicollared.

## Main results

* `ComplementaryLemmas.BorderedDisc.isOfType_compl_discs`: the type of a closed surface without discs.
* `ComplementaryLemmas.BorderedDisc.rank_le_of_iInter`: the rank of a descending intersection.
-/

open Set Metric Topology Module Bruschlinsky
open Canon.Skein (ClosedSurface BorderedSurface Disc)

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

/-- A closed surface of genus `g` from which finitely many open discs with disjoint closures are
removed has genus `g`, and a boundary circle for each disc. -/
theorem isOfType_compl_discs {M ι : Type*} [TopologicalSpace M] [Fintype ι] {g : ℕ}
    (hM : Surface.IsOfType M g 0 0) {D : ι → EuclideanSpace ℝ (Fin 2) → M}
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    Surface.IsOfType ↥(⋃ i, D i '' ball 0 1)ᶜ g (Fintype.card ι) 0 := by
  obtain ⟨-, ⟨e⟩⟩ := hM.homeomorph_standard_of_isPlanarAt hM.isPlanarAt_of_closed
  let f := (Fintype.equivFin ι).symm
  refine ⟨fun j => e ∘ D (f j), ∅, fun j => e.isOpenEmbedding.comp (hD _), fun i j hij => ?_,
    fun _ => by simp, rfl, ⟨e.subtype fun x => ?_⟩⟩
  · have := (disjoint_image_iff e.injective).2 (hdisj (f.injective.ne hij))
    rwa [← image_comp, ← image_comp] at this
  · have h (j) : e x ∈ e ∘ D (f j) '' ball 0 1 ↔ x ∈ D (f j) '' ball 0 1 := by
      rw [image_comp, e.injective.mem_set_image]
    simp only [Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, h]
    rw [f.surjective.exists]

/-- The maps to the circle of a descending intersection of closed sets extend to one of the sets,
so a bound for the ranks of their classes holds for the intersection. -/
theorem rank_le_of_iInter {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {K : ℕ → Set M} (hK : Antitone K) (hc : ∀ n, IsClosed (K n)) {N : ℕ}
    (hN : ∀ n, Module.Finite ℤ (H1 (K n)) ∧ finrank ℤ (H1 (K n)) ≤ N) :
    Module.rank ℤ (H1 ↥(⋂ n, K n)) ≤ N := by
  have key (α : H1 ↥(⋂ n, K n)) : ∃ n, ∀ m, n ≤ m → ∃ β : H1 (K m),
      pullback ⟨inclusion (iInter_subset K m), continuous_inclusion _⟩ β = α := by
    obtain ⟨u, rfl⟩ := cls_surjective α
    let u' : C(↥(⋂ n, K n), ℂ) := ⟨fun x => u x, by fun_prop⟩
    obtain ⟨v, hv⟩ := u'.exists_restrict_eq (isClosed_iInter hc)
    have hv (x : ↥(⋂ n, K n)) : v x = u x := DFunLike.congr_fun hv x
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (U := {x | v x ≠ 0})
      (hK.directed_ge) (fun n => (hc n).isCompact) fun x hx =>
        (isOpen_ne.preimage v.continuous).mem_nhds (by
          show v x ≠ 0
          rw [hv ⟨x, hx⟩]
          exact Circle.coe_ne_zero _)
    refine ⟨n, fun m hm => ?_⟩
    have h0 (x : K m) : v x ≠ 0 := hn (hK hm x.2)
    have h1 (x : K m) : v x / ‖v x‖ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (h0 x))]
    refine ⟨cls ⟨fun x => ⟨v x / ‖v x‖, h1 x⟩, Continuous.subtype_mk
      (.div (by fun_prop) (by fun_prop) fun x => by simpa using h0 x) h1⟩, ?_⟩
    rw [pullback_cls]
    congr 1
    ext x
    show v x / ‖v x‖ = u x
    rw [hv, Circle.norm_coe, Complex.ofReal_one, div_one]
  choose n hn using key
  refine rank_le fun s hs => ?_
  choose β hβ using fun α : s => hn α (s.sup n) (Finset.le_sup α.2)
  have hli : LinearIndependent ℤ β := by
    refine LinearIndependent.of_comp (pullback ⟨inclusion (iInter_subset K (s.sup n)),
      continuous_inclusion _⟩) ?_
    convert hs using 1
    exact funext hβ
  have := (hN (s.sup n)).1
  exact (Fintype.card_coe s ▸ hli.fintype_card_le_finrank).trans (hN _).2

/-- A standard surface with holes is not empty. -/
theorem nonempty_carrier (B : BorderedSurface) : Nonempty B.Carrier := by
  have hg := StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface B.genus
  obtain ⟨x⟩ := hg.connectedSpace.toNonempty
  by_cases hx : x ∈ FurtherTheory.SurfaceGenus.kept B
  · exact ⟨⟨x, hx⟩⟩
  · simp only [FurtherTheory.SurfaceGenus.kept, mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, -⟩ := hx
    have h : B.hole i ⟨1, by simp⟩ ∈ B.hole i '' {z | ‖(z : ℂ)‖ = 1} := ⟨_, by simp, rfl⟩
    rw [← FurtherTheory.SurfaceGenus.kept_inter_range] at h
    exact ⟨⟨_, h.1⟩⟩

/-- The plane as the open unit disc. -/
def plane (v : EuclideanSpace ℝ (Fin 2)) : Disc :=
  ⟨Homeomorph.unitBall (Complex.orthonormalBasisOneI.repr.symm v),
    ball_subset_closedBall (Subtype.prop _)⟩

/-- The plane is embedded as the open unit disc. -/
theorem isEmbedding_plane : IsEmbedding plane :=
  (IsEmbedding.inclusion ball_subset_closedBall).comp (Homeomorph.unitBall.isEmbedding.comp
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding)

/-- The plane is embedded onto the open unit disc. -/
theorem range_plane : range plane = {z : Disc | ‖(z : ℂ)‖ < 1} := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨v, rfl⟩
    exact mem_ball_zero_iff.1 (Homeomorph.unitBall (Complex.orthonormalBasisOneI.repr.symm v)).2
  · refine ⟨Complex.orthonormalBasisOneI.repr
      (Homeomorph.unitBall.symm ⟨z, mem_ball_zero_iff.2 hz⟩), Subtype.ext ?_⟩
    simp [plane]

/-- The classes of maps to the circle of the standard surface of genus `g` have rank at most
`2 g + h - 1` if there are `h > 0` holes, and at most `2 g` if there are none. -/
theorem rank_carrier_le (B : BorderedSurface) :
    Module.rank ℤ (H1 B.Carrier) ≤ (2 * B.genus + (B.holes - 1) : ℕ) := by
  have hg := StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface B.genus
  have := FurtherTheory.SurfaceGenus.t2Space_closedSurface B.genus
  have := FurtherTheory.SurfaceGenus.compactSpace_closedSurface B.genus
  let D (n : ℕ) (i : Fin B.holes) (v : EuclideanSpace ℝ (Fin 2)) : ClosedSurface B.genus :=
    B.hole i (plane ((n + 1 : ℝ) • v))
  have hball (n i) : D n i '' ball 0 1 = B.hole i '' (plane '' ball 0 (n + 1)) := by
    have h : (fun v : EuclideanSpace ℝ (Fin 2) => (n + 1 : ℝ) • v) '' ball 0 1 =
        ball 0 (n + 1) := by
      rw [image_smul, smul_unitBall (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [← h, image_image, image_image]
  have hD (n i) : IsOpenEmbedding (D n i) := by
    refine ⟨(B.isEmbedding_hole i).comp (isEmbedding_plane.comp
      (Homeomorph.smulOfNeZero (n + 1 : ℝ) (by positivity)).isEmbedding), ?_⟩
    have : range (D n i) = B.hole i '' {z | ‖(z : ℂ)‖ < 1} := by
      rw [← range_plane, ← range_comp]
      exact (Homeomorph.smulOfNeZero (n + 1 : ℝ) (by positivity)).surjective.range_comp
        (B.hole i ∘ plane)
    rw [this]
    exact FurtherTheory.SurfaceGenus.isOpen_hole_image_ball B i
  let K (n : ℕ) : Set (ClosedSurface B.genus) := (⋃ i, D n i '' ball 0 1)ᶜ
  have hK : Antitone K := fun n m hnm => compl_subset_compl.2 <| iUnion_mono fun i => by
    rw [hball, hball]
    exact image_mono (image_mono (ball_subset_ball (by gcongr)))
  have hcap : ⋂ n, K n = FurtherTheory.SurfaceGenus.kept B := by
    ext x
    simp only [K, hball, mem_iInter, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h i z hz hx
      obtain ⟨v, rfl⟩ : z ∈ range plane := range_plane ▸ hz
      obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
      exact h n i ⟨_, ⟨v, mem_ball_zero_iff.2 (hn.trans (lt_add_one _)), rfl⟩, hx⟩
    · rintro h n i ⟨_, ⟨v, -, rfl⟩, hx⟩
      exact h i _ (range_plane.subset (mem_range_self v)) hx
  have hrank (n) : Module.Finite ℤ (H1 (K n)) ∧
      finrank ℤ (H1 (K n)) ≤ 2 * B.genus + (B.holes - 1) := by
    have h := (isOfType_compl_discs hg (hD n) fun i j hij => ?_).finrank_H1
    · rw [Fintype.card_fin] at h
      refine ⟨h.1, ?_⟩
      rcases Nat.eq_zero_or_pos B.holes with h0 | h0
      · have h1 : finrank ℤ (H1 (K n)) = 2 * B.genus := h.2.2 h0
        omega
      · have h1 : finrank ℤ (H1 (K n)) + 1 = 2 * B.genus + B.holes := h.2.1 h0
        omega
    · exact (B.pairwise_disjoint_hole hij).mono
        (image_subset_iff.2 fun v _ => mem_range_self _)
        (image_subset_iff.2 fun v _ => mem_range_self _)
  refine le_trans (le_of_eq ?_) (rank_le_of_iInter hK (fun n => ?_) hrank)
  · exact (pullbackEquiv (Homeomorph.setCongr hcap)).rank_eq
  · exact (isOpen_iUnion fun i => (hD n i).isOpenMap _ isOpen_ball).isClosed_compl

end ComplementaryLemmas.BorderedDisc
