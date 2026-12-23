/-
The coordinates of one plumbed disc off the preimages of double points, and moves along the disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Moves along one of plumbed discs

About an open disc of plumbed discs, less the preimages of its double points, the thickening is a
chart of the manifold in which all discs together are the plane `ℂ × 0`.  A supported family of
`ℂ × ℂ` which keeps that plane is therefore a diffeomorphism of the manifold which keeps every
disc.

## Main results

* `DiscEmbedding.PlumbedDiscs.strip`: the domain of the chart.
* `DiscEmbedding.PlumbedDiscs.strip_mem_disc_iff`: the discs in the chart.
* `DiscEmbedding.PlumbedDiscs.exists_discMove`: the diffeomorphisms.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

namespace PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (D : PlumbedDiscs J M ι)

/-- The preimages of double points in the disc `j`. -/
def centres (j : ι) : Set ℂ := {c | ∃ pq ∈ D.pairs, pq.1 = (j, c) ∨ pq.2 = (j, c)}

/-- The thickening of the open disc `j` less the cones over the preimages of double points. -/
def strip (j : ι) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < D.radius ∧ ∀ c ∈ D.centres j, ‖z.2‖ < ‖z.1 - c‖}

/-- There are finitely many preimages. -/
theorem finite_centres (j : ι) : (D.centres j).Finite := by
  refine ((D.pairs.finite_toSet.image fun pq => pq.1.2).union
    (D.pairs.finite_toSet.image fun pq => pq.2.2)).subset ?_
  rintro c ⟨pq, h, h' | h'⟩
  · exact Or.inl ⟨pq, h, congrArg Prod.snd h'⟩
  · exact Or.inr ⟨pq, h, congrArg Prod.snd h'⟩

/-- The domain is open. -/
theorem isOpen_strip (j : ι) : IsOpen (D.strip j) := by
  have h : IsOpen (⋂ c ∈ D.centres j, {z : ℂ × ℂ | ‖z.2‖ < ‖z.1 - c‖}) :=
    (D.finite_centres j).isOpen_biInter fun c _ => isOpen_lt (by fun_prop) (by fun_prop)
  convert ((isOpen_lt (f := fun z : ℂ × ℂ => ‖z.1‖) (g := fun _ => (1 : ℝ))
    (by fun_prop) continuous_const).inter (isOpen_lt (f := fun z : ℂ × ℂ => ‖z.2‖)
      (g := fun _ => D.radius) (by fun_prop) continuous_const)).inter h using 1
  ext z
  simp only [strip, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  tauto

/-- A point of the open disc off the preimages is in the domain. -/
theorem mk_zero_mem_strip {j : ι} {y : ℂ} (hy : ‖y‖ < 1) (hc : y ∉ D.centres j) :
    (y, (0 : ℂ)) ∈ D.strip j :=
  ⟨hy, by simpa using D.radius_pos, fun c hc' => by
    simpa [sub_eq_zero] using fun h : y = c => hc (h ▸ hc')⟩

/-- The domain lies where the thickening is regular. -/
theorem strip_subset (j : ι) : D.strip j ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
  fun _ hz => ⟨mem_ball_zero_iff.2 (hz.1.trans one_lt_two), mem_ball_zero_iff.2 hz.2.1⟩

/-- The thickening is injective on the domain. -/
theorem injOn_strip (j : ι) : InjOn (D.toFun j) (D.strip j) := by
  rintro ⟨y, v⟩ hz ⟨y', v'⟩ hz' he
  obtain ⟨-, rfl, rfl⟩ | ⟨pq, h, ⟨h1, h2, hy, hy'⟩ | ⟨h2, h1, hy', hy⟩⟩ :=
    eq_cases (mem_closedBall_zero_iff.2 hz.1.le) (mem_closedBall_zero_iff.2 hz'.1.le) hz.2.1
      hz'.2.1 he
  · rfl
  · have l1 := hz.2.2 _ ⟨pq, h, Or.inl (Prod.ext h1 rfl)⟩
    have l2 := hz'.2.2 _ ⟨pq, h, Or.inr (Prod.ext h2 rfl)⟩
    dsimp only at hy hy' l1 l2
    rw [hy, add_sub_cancel_left, norm_sheetFlip] at l1
    rw [hy', add_sub_cancel_left, norm_sheetFlip] at l2
    linarith
  · have l1 := hz'.2.2 _ ⟨pq, h, Or.inl (Prod.ext h1 rfl)⟩
    have l2 := hz.2.2 _ ⟨pq, h, Or.inr (Prod.ext h2 rfl)⟩
    dsimp only at hy hy' l1 l2
    rw [hy', add_sub_cancel_left, norm_sheetFlip] at l1
    rw [hy, add_sub_cancel_left, norm_sheetFlip] at l2
    linarith

/-- In the chart all discs are the plane. -/
theorem strip_mem_disc_iff {i j : ι} {z : ℂ × ℂ} (hz : z ∈ D.strip j) :
    D.toFun j z ∈ D.disc i ↔ i = j ∧ z.2 = 0 := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨hij, -, h0⟩ | ⟨pq, h, ⟨-, h2, -, hy⟩ | ⟨-, h1, hy, -⟩⟩ :=
      eq_cases hx (mem_closedBall_zero_iff.2 hz.1.le) (by simpa using D.radius_pos) hz.2.1 he
    · exact ⟨hij, h0.symm⟩
    · have l := hz.2.2 _ ⟨pq, h, Or.inr (Prod.ext h2 rfl)⟩
      rw [sheetFlip_zero, add_zero] at hy
      simp [hy] at l
      linarith [norm_nonneg z.2]
    · have l := hz.2.2 _ ⟨pq, h, Or.inl (Prod.ext h1 rfl)⟩
      rw [sheetFlip_zero, add_zero] at hy
      simp [hy] at l
      linarith [norm_nonneg z.2]
  · rintro ⟨rfl, h⟩
    exact ⟨z.1, mem_closedBall_zero_iff.2 hz.1.le, congrArg (D.toFun i) (Prod.ext rfl h.symm)⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A supported family which keeps the plane moves along the disc.**  Its last stage, read in
the chart, is a diffeomorphism of the manifold with compact support in a given open set, which
keeps every disc. -/
theorem exists_discMove (j : ι) {W : Set M} {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hW : IsOpen W) (hΘ : Manifold.IsSupportedFamily (D.strip j ∩ D.toFun j ⁻¹' W) Θ)
    (hkeep : ∀ t z, (Θ t z).2 = 0 ↔ z.2 = 0) :
    ∃ Φ : M ≃ₘ⟮J, J⟯ M, (∃ C, IsCompact C ∧ C ⊆ W ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x, Φ x ∈ D.disc i ↔ x ∈ D.disc i) ∧
      ∀ z ∈ D.strip j, Φ (D.toFun j z) = D.toFun j (Θ 1 z) := by
  set q := D.toFun j
  set O := D.strip j ∩ q ⁻¹' W
  have hsub : O ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    inter_subset_left.trans (D.strip_subset j)
  have hO : IsOpen O :=
    ((D.contMDiffOn j).continuousOn.mono (D.strip_subset j)).isOpen_inter_preimage
      (D.isOpen_strip j) hW
  have hinj : InjOn q O := (D.injOn_strip j).mono inter_subset_left
  obtain ⟨ψ, -, hoff, hon⟩ := hΘ.exists_isFixingIsotopy hO
    (fun z hz => D.isLocalDiffeomorphAt_toFun j (hsub hz)) hinj
    fun z hz => D.mem_interior j z (hsub hz)
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  have hfix : ∀ z ∈ D.strip j, ψ 1 (q z) = q (Θ 1 z) := fun z hz => by
    by_cases hzW : q z ∈ W
    · exact hon 1 z ⟨hz, hzW⟩
    · rw [hoff 1 _ fun ⟨w, hw, hwe⟩ => hzW (hwe ▸ hw.2), hΘ.eq_of_notMem 1 fun h => hzW h.2]
  refine ⟨ψ 1, ⟨q '' C, hC.image_of_continuousOn
    ((D.contMDiffOn j).continuousOn.mono (hCO.trans hsub)), ?_, fun x hx => ?_⟩, fun i x => ?_,
    hfix⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hCO hz).2, D.mem_interior j z (hsub (hCO hz))⟩
  · by_cases hxO : x ∈ q '' O
    · obtain ⟨z, hz, rfl⟩ := hxO
      rw [hon 1 z hz, hid 1 z fun h => hx (mem_image_of_mem q h)]
    · exact hoff 1 x hxO
  · by_cases hxO : x ∈ q '' O
    · obtain ⟨z, hz, rfl⟩ := hxO
      rw [hon 1 z hz, D.strip_mem_disc_iff hz.1, D.strip_mem_disc_iff (hΘ.mapsTo 1 hz).1,
        hkeep 1 z]
    · rw [hoff 1 x hxO]

end PlumbedDiscs

end DiscEmbedding
