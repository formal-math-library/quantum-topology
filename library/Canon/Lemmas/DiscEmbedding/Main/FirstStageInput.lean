/-
First stages from thickened discs with balanced double points and dual spheres.
-/
import Canon.Lemmas.DiscEmbedding.Main.CrossingSign
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Arrange
import Canon.Lemmas.DiscEmbedding.Plumbing.Normal
import Canon.Lemmas.DiscEmbedding.Tower.FirstStage
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The input of the first stages

Finitely many thickened discs in an oriented four-manifold preserve orientation and cross
themselves and one another transversely, without triple points, the crossings carrying labels
which name at least the two discs in order, and the signed count of each label being zero; each
disc has a sphere meeting the discs once, in it and transversely.  After a change of the fibres over
the double points and a reparametrisation of the discs, both the identity near the circles, they
are paired discs with dual spheres, the two crossings of a couple having one label.

## Main results

* `DiscEmbedding.exists_pairedDiscs_isDualSphere`: the paired discs and their spheres.
-/

open Set Metric Function Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open Plumbing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The sign of a pair of preimages for the cores of thickened discs. -/
def coreSign [IsManifold J 1 M] (o : Manifold.Orientation J M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : ι → ℂ × ℂ → M)
    (z : (ι × ℂ) × (ι × ℂ)) : ℤ :=
  intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc) o (fun x => h z.1.1 (x, 0))
    (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2

/-- Either sheet of a crossing may come first. -/
theorem coreSign_swap [IsManifold J 1 M] (o : Manifold.Orientation J M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : ι → ℂ × ℂ → M)
    (z : (ι × ℂ) × (ι × ℂ)) : coreSign o oc h (z.2, z.1) = coreSign o oc h z := by
  rw [coreSign, coreSign, intersectionSign_swap, Complex.finrank_real_complex]
  norm_num

omit [FiniteDimensional ℝ EM] in
/-- The differential of a core is that of the thickened disc along it. -/
theorem mfderiv_core {G : ℂ × ℂ → M} {x : ℂ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J G (x, 0)) (u : ℂ) :
    (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun q => G (q, 0)) x u) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J G (x, 0) (u, 0) := by
  have h1 : HasFDerivAt (fun q : ℂ => (q, (0 : ℂ)))
      ((ContinuousLinearMap.id ℝ ℂ).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
  rw [← comp_def G, (hG.hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv]
  rfl

variable [T2Space M] [IsManifold J ∞ M] [Finite ι]

omit [T2Space M] [Finite ι] in
/-- Plumbed discs equal to orientation preserving thickened discs near the rims preserve
orientation. -/
theorem preservesOrientation_of_eq_near_rim (D : PlumbedDiscs J M ι)
    {o : Manifold.Orientation J M} {oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
    {h : ι → ℂ × ℂ → M} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      (squareOrientation oc).PreservesAt o (h i) p)
    (hr₁ : r₁ < 1) (hrim : ∀ i (x v : ℂ), r₁ ≤ ‖x‖ → D.toFun i (x, v) = h i (x, v)) :
    D.PreservesOrientation (_root_.Orientation.prod oc oc) o := fun i => by
  have hU := (isOpen_ball : IsOpen (ball (0 : ℂ) 2)).prod
    (isOpen_ball : IsOpen (ball (0 : ℂ) D.radius))
  set q₀ : ℂ × ℂ := (((max r₁ 0 + 1) / 2 : ℝ), 0)
  have h0 : ‖q₀.1‖ = (max r₁ 0 + 1) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr1' : max r₁ 0 < 1 := max_lt hr₁ one_pos
  have hmem : ∀ {r : ℝ}, 0 < r → q₀ ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r := fun hr =>
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr⟩
  have hev : h i =ᶠ[𝓝 q₀] D.toFun i := by
    filter_upwards [(continuous_fst.norm.continuousAt (x := q₀)).eventually
      (eventually_ge_nhds (by rw [h0]; linarith [le_max_left r₁ 0] : r₁ < ‖q₀.1‖))] with q hq
    exact (hrim i q.1 q.2 hq).symm
  exact fun p hp => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) D.radius)).isPreconnected
    (fun q hq => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ((hU.eventually_mem hq).mono fun q' hq' =>
        (D.contMDiffOn i).contMDiffAt (hU.mem_nhds hq')) (D.bijective_mfderiv i q hq))
    (hmem D.radius_pos) ((hpos i q₀ (hmem hr₀)).congr_of_eventuallyEq hev) hp

/-- **The input of the first stages.** Discs with crossings balanced label by label and spheres
meeting them once become paired discs with dual spheres, unchanged near the circles, the couples
consisting of crossings of one label. -/
theorem exists_pairedDiscs_isDualSphere {o : Manifold.Orientation J M}
    {oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))} {h : ι → ℂ × ℂ → M} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsmooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (ball 0 2 ×ˢ ball 0 r₀))
    (hint : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀, h i p ∈ J.interior M)
    (hpos : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      (squareOrientation oc).PreservesAt o (h i) p)
    (hnorm : ∀ z ∈ coincidences h, ‖z.1.2‖ < 1)
    (hspan : ∀ z ∈ coincidences h, Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J
      (fun x => h z.1.1 (x, 0)) (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2))
    (huniq : ∀ z ∈ coincidences h, ∀ z' ∈ coincidences h, z.1 = z'.1 → z.2 = z'.2)
    {α : Type*} (lab : (ι × ℂ) × (ι × ℂ) → α) (σ : α → α)
    (hlab : ∀ z z', lab z = lab z' → z.1.1 = z'.1.1 ∧ z.2.1 = z'.2.1)
    (hswap : ∀ z ∈ coincidences h, lab z.swap = σ (lab z))
    (hbal : ∀ a, ∑ᶠ z ∈ {z | z ∈ coincidences h ∧ lab z = a}, coreSign o oc h z = 0)
    {X : Set M} (hX : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, h i (x, 0) ∈ X ↔ ‖x‖ = 1)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {p : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {y : ι → ℂ}
    (hg : ∀ i, ContMDiff (𝓡 2) J ∞ (g i)) (hgX : ∀ i a, g i a ∈ J.interior M \ X)
    (hgy : ∀ i, h i (y i, 0) = g i (p i)) (hy : ∀ i, ‖y i‖ < 1)
    (hgone : ∀ i a j, ∀ x ∈ closedBall (0 : ℂ) 1,
      h j (x, 0) = g i a → a = p i ∧ j = i ∧ x = y i)
    (hgspan : ∀ i, Surjective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) J
      (fun x => h i (x, 0)) (g i) (y i) (p i))) :
    ∃ P : PairedDiscs J M ι, P.radius ≤ r₀ ∧ P.AttachedTo X ∧
      P.PreservesOrientation (_root_.Orientation.prod oc oc) o ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ → P.toFun i (x, v) = h i (x, v)) ∧
      (∀ i, P.disc i = (fun x => h i (x, 0)) '' closedBall 0 1) ∧
      (∀ i, ∃ x, P.IsDualSphere X i (g i) (p i) x) ∧
      ∃ φ : ι → ℂ → ℂ, (∀ i, Continuous (φ i)) ∧ (∀ i x, ‖x‖ ≤ 1 → ‖φ i x‖ ≤ 1) ∧
        (∀ i x, ‖x‖ = 1 → φ i x = x) ∧ (∀ i x, P.toFun i (x, 0) = h i (φ i x, 0)) ∧
        ∀ k ∈ P.couples, ∃ a, ∀ b, lab (Prod.map (fun q => (q.1, φ q.1 q.2))
          (fun q => (q.1, φ q.1 q.2)) (endPair P.halfLength k b)) = a := by
  classical
  have hd : ∀ i {q : ℂ × ℂ}, q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ →
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (h i) q := fun i _ hq =>
    ((hsmooth i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hbij : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) q) := fun i q hq => by
    obtain ⟨A, hA, -⟩ := hpos i q hq
    rw [show (⇑(mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) q)) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hdom : ∀ {x : ℂ}, ‖x‖ ≤ 1 → (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ := fun hx =>
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr₀⟩
  -- spanning differentials are one to one
  have hrank : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → finrank ℝ (ℂ × ℂ) = finrank ℝ EM := fun i x hx =>
    (LinearEquiv.ofBijective
      (show ℂ × ℂ →ₗ[ℝ] EM from (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) (x, 0)).toLinearMap)
      (hbij i _ (hdom hx))).finrank_eq
  have hinj : ∀ z ∈ coincidences h, Injective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J
      (fun x => h z.1.1 (x, 0)) (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2) := fun z hz =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank z.1.1 hz.2.1)).2 (hspan z hz)
  have H : IsTransverseFamily J h r₀ :=
    { radius_pos := hr₀
      contMDiffOn := hsmooth
      bijective_mfderiv := hbij
      mem_interior := hint
      norm_lt := hnorm
      transverse := fun z hz u w he => by
        have h1 : sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun x => h z.1.1 (x, 0))
            (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2 (u, -w) = 0 := by
          rw [sumDeriv_apply]
          refine (congrArg₂ (fun a b : EM => a + b) ((mfderiv_core (hd _ (hdom hz.2.1)) u).trans he)
            (map_neg (show ℂ →L[ℝ] EM from
              mfderiv 𝓘(ℝ, ℂ) J (fun x => h z.2.1 (x, 0)) z.2.2) w)).trans ?_
          rw [← mfderiv_core (hd _ (hdom hz.2.2.1)) w]
          exact add_neg_cancel _
        have h2 := hinj z hz (h1.trans (map_zero _).symm)
        simpa using h2
      oriented := fun z hz A hA => det_pos_of_preservesAt (hpos _ _ (hdom hz.2.1))
        (hpos _ _ (hdom hz.2.2.1)) hz.2.2.2 hA
      unique := huniq }
  obtain ⟨D, hDr, hDcore, ⟨r₁, hr₁, hDrim⟩, hpairs, hall⟩ := Plumbing.exists_plumbedDiscs H
  -- the plumbed discs preserve orientation
  have hDpos := preservesOrientation_of_eq_near_rim D hr₀ hpos hr₁ hDrim
  have hsign : ∀ z ∈ D.pairs, coreSign o oc h z = if D.sign z then 1 else -1 := fun z hz => by
    rw [← intersectionSign_pair D o oc hz (hDpos _ _
      ⟨mem_ball_zero_iff.2 (by linarith [(D.norm_pairs z hz).1, D.radius_pos]),
        mem_ball_self D.radius_pos⟩)]
    simp only [coreSign, hDcore]
  -- balance
  have hbal' : ∀ e : Sym2 α,
      (D.pairs.filter fun z => D.sign z = true ∧ s(lab z, lab z.swap) = e).card =
        (D.pairs.filter fun z => D.sign z = false ∧ s(lab z, lab z.swap) = e).card := fun e => by
    set S := H.finite_coincidences.toFinset
    have hS : S = D.pairs ∪ D.pairs.image Prod.swap := by
      ext z
      simp only [S, Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_image]
      refine ⟨fun hz => (hall z hz).imp id fun h' => ⟨_, h', rfl⟩, ?_⟩
      rintro (h' | ⟨w, hw, rfl⟩)
      exacts [hpairs z h', IsTransverseFamily.swap_mem (hpairs w hw)]
    have hdisj : Disjoint D.pairs (D.pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
      exact D.fst_ne_snd hz hw rfl
    set G : (ι × ℂ) × (ι × ℂ) → ℤ := fun z =>
      if s(lab z, lab z.swap) = e then coreSign o oc h z else 0 with hG
    have hzero : ∑ z ∈ S, G z = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem lab hz)]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hfib : ∀ z ∈ S.filter fun z => lab z = a,
          G z = if s(a, σ a) = e then coreSign o oc h z else 0 := fun z hz => by
        obtain ⟨hzS, hza⟩ := Finset.mem_filter.1 hz
        simp only [hG, hswap z ((Set.Finite.mem_toFinset _).1 hzS), hza]
      rw [Finset.sum_congr rfl hfib]
      split_ifs
      · rw [← hbal a, finsum_mem_eq_finite_toFinset_sum _
          (H.finite_coincidences.subset fun z hz => hz.1)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext
        simp [S]
      · exact Finset.sum_const_zero
    have hsw : ∀ z, G (Prod.swap z) = G z := fun z => by
      show (if s(lab (z.2, z.1), lab z) = e then coreSign o oc h (z.2, z.1) else 0) =
        if s(lab z, lab (z.2, z.1)) = e then coreSign o oc h z else 0
      rw [Sym2.eq_swap, coreSign_swap]
    rw [hS, Finset.sum_union hdisj, Finset.sum_image (by simp [Prod.swap_injective.injOn]),
      Finset.sum_congr rfl fun z _ => hsw z] at hzero
    have hG' : ∑ z ∈ D.pairs, G z =
        ((D.pairs.filter fun z => D.sign z = true ∧ s(lab z, lab z.swap) = e).card : ℤ) -
          (D.pairs.filter fun z => D.sign z = false ∧ s(lab z, lab z.swap) = e).card := by
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [hG, hsign z hz]
      cases D.sign z <;> by_cases c : s(lab z, lab z.swap) = e <;> simp [c]
    rw [hG'] at hzero
    omega
  -- the points of the spheres
  set S : Finset (ι × ℂ) := (Set.finite_range fun i => (i, y i)).toFinset
  have hyp : ∀ i, ∀ z ∈ D.pairs, z.1 ≠ (i, y i) ∧ z.2 ≠ (i, y i) := fun i z hz => by
    obtain ⟨-, n1, n2, he⟩ := hpairs z hz
    refine ⟨fun e1 => ?_, fun e2 => ?_⟩
    · obtain ⟨-, h1, h2⟩ := hgone i (p i) z.2.1 z.2.2 (mem_closedBall_zero_iff.2 n2)
        (by rw [← he, e1]; exact hgy i)
      exact D.fst_ne_snd hz hz (e1.trans (Prod.ext h1 h2).symm)
    · obtain ⟨-, h1, h2⟩ := hgone i (p i) z.1.1 z.1.2 (mem_closedBall_zero_iff.2 n1)
        (by rw [he, e2]; exact hgy i)
      exact D.fst_ne_snd hz hz ((Prod.ext h1 h2 : z.1 = (i, y i)).trans e2.symm)
  obtain ⟨P, hPr, φ, ψ, hφψ, ⟨r₂, hr₂, hφid⟩, hPD, hPdisc, hPX, hPlab, hPS⟩ :=
    D.exists_pairedDiscs lab hlab hbal' S fun q hq => by
      obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
      exact ⟨hy i, hyp i⟩
  have hPcore : ∀ i x, P.toFun i (x, 0) = h i (φ i x, 0) := fun i x => by rw [hPD, hDcore]
  have hback : ∀ i x, r₂ ≤ ‖φ i x‖ → φ i x = x := fun i x hx => by
    have h1 := congrArg (ψ i) (hφid i _ hx)
    rwa [(hφψ i).2.2.1, (hφψ i).2.2.1] at h1
  have hball : ∀ i x, ‖x‖ ≤ 1 → ‖φ i x‖ ≤ 1 := fun i x hx => by
    by_contra hlt
    rw [hback i x (by linarith)] at hlt
    exact hlt hx
  have hPrim : ∀ i (x v : ℂ), max r₁ r₂ ≤ ‖x‖ → P.toFun i (x, v) = h i (x, v) := fun i x v hx => by
    rw [hPD, hφid i x ((le_max_right _ _).trans hx)]
    exact hDrim i x v ((le_max_left _ _).trans hx)
  refine ⟨P, hPr.trans hDr, hPX X fun i x hx => by rw [hDcore]; exact hX i x hx,
    preservesOrientation_of_eq_near_rim P.toPlumbedDiscs hr₀ hpos (max_lt hr₁ hr₂) hPrim,
    ⟨max r₁ r₂, max_lt hr₁ hr₂, hPrim⟩, fun i => ?_, fun i => ⟨ψ i (y i), ?_⟩,
    φ, fun i => (hφψ i).1.continuous, hball, fun i x hx => hφid i x (by linarith), hPcore, hPlab⟩
  · rw [(hPdisc i).1, PlumbedDiscs.disc]
    simp only [hDcore]
  have hψy : φ i (ψ i (y i)) = y i := (hφψ i).2.2.2 _
  have hψn : ‖ψ i (y i)‖ < 1 := by
    rcases lt_or_ge ‖ψ i (y i)‖ r₂ with h' | h'
    · exact h'.trans hr₂
    · have h1 := hφid i _ h'
      rw [hψy] at h1
      rw [← h1]
      exact hy i
  refine ⟨hg i, hgX i, by rw [hPcore, hψy, hgy], hψn, fun a j x hx he => ?_,
    fun k hk hki t _ he => ?_, fun u v he => ?_⟩
  · rw [hPcore] at he
    obtain ⟨h1, rfl, h3⟩ := hgone i a j _
      (mem_closedBall_zero_iff.2 (hball j x (mem_closedBall_zero_iff.1 hx))) he
    exact ⟨h1, rfl, by rw [← h3, (hφψ j).2.2.1]⟩
  · have h1 := (hPS (i, y i) ((Set.Finite.mem_toFinset _).2 ⟨i, rfl⟩) k hk).2 hki
    simp only [he, add_sub_cancel_left, Complex.ofReal_im, abs_zero] at h1
    linarith [P.radius_pos]
  · have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ i) (ψ i (y i)) :=
      ((hφψ i).1.differentiable (by simp) _).mdifferentiableAt
    have hcd : MDifferentiableAt 𝓘(ℝ, ℂ) J (fun x => h i (x, 0)) (φ i (ψ i (y i))) := by
      rw [hψy]
      exact (hd i (hdom (hy i).le)).comp (y i)
        (differentiableAt_id.prodMk (differentiableAt_const 0)).mdifferentiableAt
    have hPd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (P.toFun i) (ψ i (y i), 0) :=
      ((P.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self P.radius_pos⟩)).mdifferentiableAt
        (by simp)
    have h1 : (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun x => h i (x, 0)) (y i)
        (fderiv ℝ (φ i) (ψ i (y i)) u)) = mfderiv (𝓡 2) J (g i) (p i) v := by
      refine Eq.trans ?_ ((mfderiv_core hPd u).trans he)
      rw [show (fun q => P.toFun i (q, 0)) = (fun x => h i (x, 0)) ∘ φ i from
        funext (hPcore i), mfderiv_comp _ hcd hφd, hψy, mfderiv_eq_fderiv]
      rfl
    have h2 : sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) J (fun x => h i (x, 0)) (g i) (y i) (p i)
        (fderiv ℝ (φ i) (ψ i (y i)) u, -v) = 0 := by
      rw [sumDeriv_apply]
      exact (congrArg₂ (fun a b : EM => a + b) h1 (map_neg
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EM from mfderiv (𝓡 2) J (g i) (p i)) v)).trans
          (add_neg_cancel _)
    have hfin : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) = finrank ℝ EM := by
      rw [← hrank i (hy i).le]
      simp [Complex.finrank_real_complex]
    have h3 := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 (hgspan i))
      (h2.trans (map_zero _).symm)
    exact neg_eq_zero.1 (congrArg Prod.snd h3)

end DiscEmbedding
