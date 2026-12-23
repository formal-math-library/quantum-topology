/-
The copies of the root curves die off the root surface and off all translates.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers
import Canon.Lemmas.DiscEmbedding.Good.NullCaps.Kill
import Canon.Lemmas.DiscEmbedding.Good.NullCaps.RootZone
import Canon.Lemmas.DiscEmbedding.Good.PunctureData
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered

/-!
# The commutations of the static construction of null caps

When there are fewer colours than `2 ^ k`, colour commutations in the union of the copies of depth
`k` give a compact set in which the curves of the copy of the root surface are null-homotopic.
Together with a closed zone about the root surface, and with a thin compact set reaching from the
zone to the copy of the root (the collars of the caps to be made), it is disjoint from its
translates, and downstairs it misses the zone and stays in any open set which holds the copies
and their puncture discs.  So the caps built near it and the collars meet the root surface only
along their curves and lift to one sheet.

## Main results

* `DiscEmbedding.CopyRoutes.exists_compact_nullhomotopic_rootLines`: this set.
* `DiscEmbedding.CopyRoutes.support_subset_interior`: the copies lie in the interior.
-/

open Set Complex Topology Module
open FundamentalGroup (circleClass fundamentalGroupMulEquivOfPath)
open scoped Pointwise Manifold ContDiff

noncomputable section

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

namespace CopyRoutes

variable {G EM : Type*} [Group G] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {E : Type*} [TopologicalSpace E] [ChartedSpace H E] [MulAction G E]
  {A : CopyInput G E} {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ)
  [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The copies lie in the interior when the coordinates do. -/
theorem support_subset_interior (hsmul : ∀ g : G, IsLocalDiffeomorph J J ∞ fun y : E => g • y)
    (h₀ : ∀ u, squareNorm u.2 < A.δ → A.φ₀ u ∈ J.interior E)
    (h₁ : ∀ c u, squareNorm u.2 < A.δ → A.φ₁ c u ∈ J.interior E)
    (h₂ : ∀ c u, ‖u.1‖ ≤ 1 → squareNorm u.2 < A.δ → A.φ₂ c u ∈ J.interior E) :
    (R.layout k).support ⊆ J.interior E := by
  have key : ∀ (g : G) {y : E}, y ∈ J.interior E → g • y ∈ J.interior E := fun g y hy =>
    ((hsmul g y).isInteriorPoint_iff (by simp)).1 hy
  have hL := R.isValid_layout k
  simp only [CopyLayout.support, union_subset_iff, iUnion_subset_iff, image_subset_iff]
  refine ⟨⟨fun g c u hu => key g ?_, fun g c u hu => key g ?_⟩, fun g u hu => key g ?_⟩
  · exact h₂ c u (CopyLayout.squareNorm_lt_of_mem_capChartPart hL hu).1
      (CopyLayout.squareNorm_lt_of_mem_capChartPart hL hu).2
  · exact h₁ c u (CopyLayout.squareNorm_lt_of_mem_childChartPart hL hu)
  · exact h₀ u (CopyLayout.squareNorm_lt_of_mem_rootChartPart hL hu)

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ E] [T2Space E] [LocallyPathConnectedSpace E]
  [DecidableEq G] {M : Type*} [TopologicalSpace M] [T2Space M] {p : E → M}

/-- **The root curves die off the root surface and off all translates.** -/
theorem exists_compact_nullhomotopic_rootLines [CompactSpace A.Ω₀] [∀ c, CompactSpace (A.Ω₁ c)]
    (hp : IsQuotientCoveringMap p G) (hdim : 3 < finrank ℝ EM)
    (hA : A.RimInLines) (hsmul : ∀ g : G, IsLocalDiffeomorph J J ∞ fun y : E => g • y)
    (hφ : ∀ c, ∀ u : ℂ × ℂ, ‖u.1‖ < 1 - A.δ → squareNorm u.2 < A.δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (A.φ₂ c) u)
    (hi : (R.layout k).support ⊆ J.interior E)
    (hk : (P.colours ^ (2 * k + 1)).card < 2 ^ k) {b : ℝ} (hb : b < (R.layout k).a₀)
    {W : Set M} (hW : IsOpen W) (hSW : MapsTo p (R.layout k).support W)
    (heW : ∀ (t : Puncture R k) (z : ℂ), ‖z‖ ≤ 1 → p (punctureChart t (z, 0)) ∈ W)
    {Y : Set E} (hY : IsCompact Y) (hcov : IsSurfaceCovered J ((R.layout k).support ∪ Y))
    (hYa : Y ⊆ A.φ₀ '' {u | squareNorm u.2 < (R.layout k).a₀ ∨
      u.2 = diagPoint (R.layout k).a₀}) :
    ∃ K : Set E, IsCompact K ∧
      p '' K ⊆ W ∩ (p '' J.interior E \ p '' (A.φ₀ '' {u | squareNorm u.2 ≤ b})) ∧
      (∀ x : G, x ≠ 1 → Disjoint (K ∪ (A.φ₀ '' {u | squareNorm u.2 ≤ b} ∪ Y))
        (x • (K ∪ (A.φ₀ '' {u | squareNorm u.2 ≤ b} ∪ Y)))) ∧
      (∀ ν, A.φ₀ (ν, diagPoint (R.layout k).a₀) ∈ K) ∧
      ∀ c : A.ι × Bool, ∀ γ : C(Circle, K), (∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
        (γ (Circle.exp (2 * Real.pi * y)) : E) = A.φ₀ (A.σ c.1 (torusPoint c.2 y (R.layout k).a₀),
          diagPoint (R.layout k).a₀)) → γ.Nullhomotopic := by
  have := hp.toContinuousConstSMul
  have : Finite (R.layout k).CapCopy := inferInstanceAs (Finite (CapIndex P k))
  have : Finite (R.layout k).Move := inferInstanceAs (Finite (MoveIndex P k))
  have : Finite (R.layout k).StageCopy :=
    inferInstanceAs (Finite ((A.ι × Bool) ⊕ MoveIndex P k))
  set S := (R.layout k).support
  set a₀ := (R.layout k).a₀
  have hL := R.isValid_layout k
  have ha₀ := hL.a₀_mem
  have hdiag : squareNorm (diagPoint a₀) = a₀ := squareNorm_diagPoint ha₀.1.le
  have hroot : ∀ ν, A.φ₀ (ν, diagPoint a₀) ∈ S := fun ν =>
    Or.inr (mem_iUnion.2 ⟨1, (ν, diagPoint a₀), Or.inl ⟨rfl, Or.inl rfl⟩, one_smul G _⟩)
  set Z := A.φ₀ '' {u | squareNorm u.2 ≤ b} ∪ Y
  -- all lies in the copies and the thin root surface
  have hbig : S ∪ Z ⊆ S ∪ A.φ₀ '' {u | squareNorm u.2 < a₀} := by
    refine union_subset subset_union_left (union_subset ?_ (hYa.trans ?_))
    · exact (image_mono fun u hu => lt_of_le_of_lt hu hb).trans subset_union_right
    · rintro _ ⟨⟨ν, v⟩, hv | hv, rfl⟩
      · exact Or.inr ⟨_, hv, rfl⟩
      · obtain rfl : v = diagPoint a₀ := hv
        exact Or.inl (hroot ν)
  have hd : ∀ x : G, x ≠ 1 → Disjoint (S ∪ Z) (x • (S ∪ Z)) := fun x hx =>
    (R.disjoint_smul_union_rootZone k hx).mono hbig (smul_set_mono hbig)
  have hSY : ∀ x : G, x ≠ 1 → Disjoint S (x • Y) := fun x hx =>
    (hd x hx).mono subset_union_left (smul_set_mono (subset_union_right.trans subset_union_right))
  have hYd : ∀ x : G, x ≠ 1 → Disjoint Y (x • Y) := fun x hx =>
    (hd x hx).mono (subset_union_right.trans subset_union_right)
      (smul_set_mono (subset_union_right.trans subset_union_right))
  have hYc : ∀ t : Puncture R k, ∀ x : G, Disjoint (range (punctureChart t)) (x • Y) := fun t x =>
    disjoint_left.2 fun y ⟨q, hq⟩ ⟨y', hy', hxy⟩ => by
      obtain ⟨⟨ν, v⟩, hv, rfl⟩ := hYa hy'
      refine punctureChart_ne_smul_root t q x ?_ (hq.trans hxy.symm)
      rcases hv with hv | hv
      · exact hv.trans ha₀.2
      · rw [show (ν, v).2 = _ from hv, hdiag]
        exact ha₀.2
  -- the open set downstairs
  have hbδ : b < A.δ := hb.trans ha₀.2
  have hZb : IsCompact (A.φ₀ '' {u : A.Ω₀ × ℂ | squareNorm u.2 ≤ b}) := by
    refine IsCompact.image_of_continuousOn ?_
      (A.continuous_φ₀.mono fun u hu => lt_of_le_of_lt hu hbδ)
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (2 * b))).of_isClosed_subset
      (isClosed_le (continuous_squareNorm.comp continuous_snd) continuous_const) fun u hu => ?_
    exact ⟨mem_univ _, mem_closedBall_zero_iff.2 ((norm_le_two_mul_squareNorm _).trans
      (by linarith [show squareNorm u.2 ≤ b from hu]))⟩
  set W₀ := W ∩ (p '' J.interior E \ p '' (A.φ₀ '' {u | squareNorm u.2 ≤ b}))
  have hW₀ : IsOpen W₀ := hW.inter ((hp.isOpenQuotientMap.isOpenMap _
    (J.isOpen_interior (n := ∞) (by simp))).sdiff
      (hZb.image hp.isCoveringMap.continuous).isClosed)
  have hoff : ∀ q, q ∈ J.interior E → (∀ (g : G) (u : A.Ω₀ × ℂ), squareNorm u.2 ≤ b →
      g • A.φ₀ u ≠ q) → p q ∈ p '' J.interior E \ p '' (A.φ₀ '' {u | squareNorm u.2 ≤ b}) :=
    fun q hq hne => ⟨mem_image_of_mem p hq, by
      rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 he.symm
      exact hne g u hu hg⟩
  have hSW₀ : MapsTo p S W₀ := fun q hq => ⟨hSW hq, hoff q (hi hq) fun g u hu h =>
    R.smul_root_notMem_support k g (lt_of_le_of_lt hu hb) (h ▸ hq)⟩
  -- the surfaces
  have hSc : IsCompact S :=
    CopyLayout.isCompact_support hL (R.isCompact_arc k) (R.isCompact_path k)
  have hall : IsSurfaceCovered J (S ∪ Y ∪ ⋃ t : Puncture R k, punctureColour t • S) :=
    hcov.union (.iUnion fun t => .of_image (hsmul (punctureColour t)⁻¹)
      (hSc.smul (punctureColour t)) ((hcov.mono subset_union_left).mono <| by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simpa using hq))
  obtain ⟨F, hF, hFo, hFu, hFcov⟩ := hall.exists_family
  -- the pairs
  obtain ⟨ι, hι, g, s, s', w, hs, hkill⟩ := R.exists_finite_kill_rootLines k hA hk
  choose t ht hmer using fun i => exists_mem_meridianClasses (hs i).2.2.1
  choose t' ht' hmer' using fun i => exists_mem_meridianClasses (hs i).2.2.2
  -- the commutations
  obtain ⟨K, h, hK, hKd, hKY, hKW, hfix, hcomm⟩ := exists_colourFingers (J := J) hp hdim
    hSc (fun x hx => CopyLayout.disjoint_smul_support hL hx) hi
    (punctureColour (R := R) (k := k)) punctureColour_ne_one punctureChart
    (fun t => isLocalDiffeomorph_punctureChart t hφ hsmul) injective_punctureChart
    (fun _ _ => disjoint_range_punctureChart) punctureChart_mem_smul_support_iff
    (fun t x h1 hx => disjoint_left.2 fun y ⟨q, hq⟩ hy =>
      punctureChart_notMem_smul_support t q h1 hx (hq ▸ hy))
    (fun t q => eq_zero_of_punctureChart_mem_support t)
    (fun x hx t t' z z' _ _ h => hx (punctureChart_eq_smul h).1)
    (fun t t' z _ h => punctureColour_ne_one t' (inv_eq_one.1 (punctureChart_eq_smul h).1))
    hW₀ hSW₀
    (fun t z hz => ⟨heW t z hz, hoff _
      (((isLocalDiffeomorph_punctureChart t hφ hsmul _).isInteriorPoint_iff
      (by simp)).1 BoundarylessManifold.isInteriorPoint) fun g u hu h =>
        punctureChart_ne_smul_root t _ g (lt_of_le_of_lt hu hbδ) h.symm⟩)
    hY hYd hSY hYc hFo hFu hFcov t t' (fun i => (ht i).trans (ht' i).symm) (fun i => s i 1)
    (fun i => circleClass (s i))
    (fun i => fundamentalGroupMulEquivOfPath (w i).symm (circleClass (s' i)))
    (fun i => hmer i _ _ (FundamentalGroup.representsLoop_circleClass _))
    (fun i => hmer' i _ _ ⟨w i, by
      refine Eq.trans ?_
        (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply (w i).symm _)
      rw [Path.symm_symm]
      rfl⟩)
    (R := (fun ν => A.φ₀ (ν, diagPoint a₀)) '' univ)
    (isCompact_univ.image (A.continuous_φ₀.comp_continuous
      (continuous_id.prodMk continuous_const) fun ν => show squareNorm (diagPoint a₀) < A.δ by
        rw [hdiag]; exact ha₀.2))
    (fun t ⟨ν, _, hν⟩ => punctureChart_ne_smul_root t 0 (punctureColour t)
      (w := (ν, diagPoint a₀)) (show squareNorm (diagPoint a₀) < A.δ by rw [hdiag]; exact ha₀.2)
      (by rw [show A.φ₀ (ν, diagPoint a₀) = _ from hν, smul_inv_smul]))
  refine ⟨K, hK, fun y hy => (hKW hy).1, fun x hx => ?_,
    fun ν => (congrArg (· ∈ K) (hfix ⟨_, hroot ν⟩ ⟨ν, mem_univ _, rfl⟩)).mp (h _).2,
    fun c γ hγ => ?_⟩
  · -- translates
    have hKZ : ∀ x : G, x ≠ 1 → Disjoint K (x • Z) := fun x hx => by
      refine disjoint_left.2 fun y hy ⟨z, hz, hxz⟩ => ?_
      rcases hz with hz | hz
      · refine (hKW (mem_image_of_mem p hy)).1.2.2 ⟨z, hz, ?_⟩
        rw [← show x • z = y from hxz, hp.map_smul]
      · exact disjoint_left.1 (hKY x hx) hy ⟨z, hz, hxz⟩
    rw [smul_set_union, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hKd x hx, hKZ x hx⟩, ?_,
      (hd x hx).mono subset_union_right (smul_set_mono subset_union_right)⟩
    refine disjoint_left.2 fun z hz ⟨y, hy, hxy⟩ =>
      disjoint_left.1 (hKZ x⁻¹ (inv_ne_one.2 hx)) hy ⟨z, hz, ?_⟩
    simp only at hxy ⊢
    rw [← hxy, inv_smul_smul]
  · obtain ⟨γ₀, hγ₀⟩ := R.exists_isRootLine k c
    obtain rfl : γ = h.comp γ₀ := circleMap_ext fun y hy => Subtype.ext <| by
      rw [hγ y hy, ContinuousMap.comp_apply,
        hfix (γ₀ _) ⟨_, mem_univ _, (hγ₀ y hy).symm⟩, hγ₀ y hy]
    exact hkill h hcomm c γ₀ hγ₀

end CopyRoutes

end DiscEmbedding
