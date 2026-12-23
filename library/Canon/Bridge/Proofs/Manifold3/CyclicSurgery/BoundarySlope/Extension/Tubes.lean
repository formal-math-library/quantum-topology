/-
The surface with the annuli of one piece, and the labels of the torus with the pieces beside it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Labels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedPieces
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The tubed spine

The surface with the annuli of the first piece is the spine of the closed surface parallel to the
frontier of that piece.  Two sets that together hold the torus, each annulus in one of them, label
their union by the cosets of a subgroup that holds their loops: a short path at the torus is
deformed in the coordinates of the collar to radial, meridional and longitudinal steps, each in one
of the two sets.  Squashing the collar deforms a closed side onto such a union.

## Main definitions

* `CyclicSurgery.Split.tubesOne`: the surface with the annuli of the first piece.

## Main results

* `CyclicSurgery.Split.exists_spineLabelling`: the labels of a union.
* `CyclicSurgery.Split.exists_squash`: the squash.
-/

open Set Topology Real
open scoped unitInterval NNReal
open Canon
open CyclicSurgery.Compress
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The surface with the annuli of the first piece. -/
def tubesOne : Set M := S.surface ∪ S.pieceOne ∩ range S.torus

/-- The exchanged split has the same torus. -/
theorem range_swap_torus : range S.swap.torus = range S.torus := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q.1, q.2 * Circle.exp (π / S.num)), rfl⟩
  · rintro _ ⟨q, rfl⟩
    refine ⟨(q.1, q.2 * (Circle.exp (π / S.num))⁻¹), ?_⟩
    show S.collar ((q.1, q.2 * (Circle.exp (π / S.num))⁻¹ * Circle.exp (π / S.num)), 0) = _
    rw [inv_mul_cancel_right]
    rfl

/-- The spine of the exchanged split. -/
theorem swap_tubesOne : S.swap.tubesOne = S.surface ∪ S.pieceTwo ∩ range S.torus := by
  rw [tubesOne, swap_surface, range_swap_torus]
  rfl

/-- The spine lies on the first piece. -/
theorem tubesOne_subset_pieceOne : S.tubesOne ⊆ S.pieceOne :=
  union_subset inter_subset_left inter_subset_left

/-- The height test on the torus, piece by piece, between two integers. -/
theorem torus_mem_piece_of_mem_Icc (m : ℤ) {u : Circle} {t : ℝ} (ht : t ∈ Icc (m : ℝ) (m + 1)) :
    (Even m → S.torus (u, S.rimAngle t) ∈ S.pieceTwo) ∧
      (Odd m → S.torus (u, S.rimAngle t) ∈ S.pieceOne) := by
  have h0 : 0 ≤ sin (π * (t - m)) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (by linarith [ht.1]))
    (mul_le_of_le_one_right pi_pos.le (by linarith [ht.2]))
  have hs : sin (π * t) = (-1) ^ m * sin (π * (t - m)) := by
    rw [show π * t = π * (t - m) + m * π by ring, sin_add_int_mul_pi]
  constructor <;> intro hm
  · refine (S.collar_mem_pieceTwo _).2 ?_
    rw [S.im_rimAngle_pow, hs, hm.neg_one_zpow, one_mul]
    exact h0
  · refine (S.collar_mem_pieceOne _).2 ?_
    rw [S.im_rimAngle_pow, hs, hm.neg_one_zpow, neg_one_mul, neg_nonpos]
    exact h0

/-- A circle at an integral angle lies on the surface. -/
theorem torus_int_mem_surface (m : ℤ) (u : Circle) :
    S.torus (u, S.rimAngle m) ∈ S.surface := by
  have h : ((S.rimAngle m : ℂ) ^ S.num).im = 0 := by
    rw [S.im_rimAngle_pow, mul_comm, sin_int_mul_pi]
  exact ⟨(S.collar_mem_pieceOne _).2 h.le, (S.collar_mem_pieceTwo _).2 h.ge⟩

/-- The spine is path connected with the surface. -/
theorem isPathConnected_tubesOne (hsurf : IsPathConnected S.surface) :
    IsPathConnected S.tubesOne := by
  obtain ⟨a, ha, hj⟩ := hsurf
  refine ⟨a, .inl ha, fun {y} hy => ?_⟩
  rcases hy with hy | ⟨hy1, ⟨u, θ⟩, rfl⟩
  · exact (hj hy).mono subset_union_left
  obtain ⟨t, rfl⟩ := S.exists_rimAngle_eq θ
  rcases Int.even_or_odd ⌊t⌋ with hm | hm
  · have ht : t ∈ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1) := ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    exact (hj ⟨hy1, (S.torus_mem_piece_of_mem_Icc _ ht).1 hm⟩).mono subset_union_left
  · let f : ℝ → M := fun s => S.torus (u, S.rimAngle s)
    have hf : Continuous f :=
      S.torus.continuous.comp (continuous_const.prodMk S.continuous_rimAngle)
    have hI := ((convex_Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1)).isPathConnected
      (nonempty_Icc.2 (by linarith))).image hf
    refine ((hj (S.torus_int_mem_surface ⌊t⌋ u)).mono subset_union_left).trans
      ((hI.joinedIn _ ⟨_, left_mem_Icc.2 (by linarith), rfl⟩ _
        ⟨t, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩, rfl⟩).mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact .inr ⟨(S.torus_mem_piece_of_mem_Icc _ hs).2 hm, mem_range_self _⟩

/-- Near an angle the angles are in one annulus with it. -/
theorem exists_pos_forall_mem_Icc (t₀ : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      ∃ m : ℤ, t ∈ Icc (m : ℝ) (m + 1) ∧ t₀ ∈ Icc (m : ℝ) (m + 1) := by
  have h1 := Int.floor_le t₀
  have h2 := Int.lt_floor_add_one t₀
  rcases eq_or_lt_of_le h1 with h | h
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ht
    rcases le_total t₀ t with hle | hle
    · exact ⟨⌊t₀⌋, ⟨by linarith, by linarith⟩, h.le, h2.le⟩
    · exact ⟨⌊t₀⌋ - 1, ⟨by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; linarith, by push_cast; linarith⟩
  · refine ⟨min (t₀ - ⌊t₀⌋) (⌊t₀⌋ + 1 - t₀), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ht
    exact ⟨⌊t₀⌋, ⟨by linarith [min_le_left (t₀ - ⌊t₀⌋) (⌊t₀⌋ + 1 - t₀)],
      by linarith [min_le_right (t₀ - ⌊t₀⌋) (⌊t₀⌋ + 1 - t₀)]⟩, h.le, h2.le⟩

/-- **The labels of a spine.**  Two sets that hold the torus, each annulus in one of them, with
the second inside the first off the torus, label their union by the cosets of a subgroup that
holds their loops, when each of their points is reached from the base point within each set it
lies in. -/
theorem exists_spineLabelling [T2Space M] {x₀ : M} {A B : Set M} (hA : x₀ ∈ A) (hB : x₀ ∈ B)
    {K : Subgroup (FundamentalGroup M x₀)} (hKA : loopsIn hA ≤ K) (hKB : loopsIn hB ≤ K)
    (hroute : ∀ x ∈ A ∪ B, ∃ γ : Path x₀ x,
      (x ∈ A → ∀ t, γ t ∈ A) ∧ (x ∈ B → ∀ t, γ t ∈ B))
    (hBA : B \ range S.torus ⊆ A)
    (hrad : ∀ q (r s : ℝ≥0), S.collar (q, r) ∈ A → r ≠ 0 → s ≤ r → S.collar (q, s) ∈ A)
    (hann : ∀ m : ℤ, (∀ u, ∀ t ∈ Icc (m : ℝ) (m + 1), S.torus (u, S.rimAngle t) ∈ A) ∨
      ∀ u, ∀ t ∈ Icc (m : ℝ) (m + 1), S.torus (u, S.rimAngle t) ∈ B) :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : FundamentalGroup M x₀ ⧸ K) => g • v)
      (A ∪ B), L.toFun x₀ (.inl hA) (.refl x₀) = (1 : FundamentalGroup M x₀) := by
  choose γ hγA hγB using hroute
  let k : ∀ x ∈ A ∪ B, Path.Homotopic.Quotient x₀ x := fun x hx => qmk (γ x hx)
  let Good : ∀ ⦃x y : M⦄, Path.Homotopic.Quotient x y → Prop := fun x y η =>
    ∀ hx hy, conjLoop (k x hx) η (k y hy) ∈ K
  have good_piece : ∀ {x y : M} (η : Path x y), ((∀ t, η t ∈ A) ∨ ∀ t, η t ∈ B) →
      Good (qmk η) := by
    rintro x y η (h | h) hx hy
    · exact hKA (conjLoop_mem_loopsIn hA (hγA x hx (η.source ▸ h 0)) h
        (hγA y hy (η.target ▸ h 1)))
    · exact hKB (conjLoop_mem_loopsIn hB (hγB x hx (η.source ▸ h 0)) h
        (hγB y hy (η.target ▸ h 1)))
  have good_trans : ∀ {x y z : M} {η : Path.Homotopic.Quotient x y}
      {η' : Path.Homotopic.Quotient y z}, y ∈ A ∪ B → Good η → Good η' → Good (η.trans η') :=
    fun hy h h' hx hz => by
      rw [conjLoop_trans _ _ (k _ hy)]
      exact mul_mem (h hx hy) (h' hy hz)
  have hT : IsClosed (range S.torus) := (isCompact_range S.torus.continuous).isClosed
  have hloc : ∀ z ∈ A ∪ B, ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
      (η : Path x y), (∀ t, η t ∈ O ∩ (A ∪ B)) → conjLoop (k x hx) (qmk η) (k y hy) ∈ K := by
    intro z _
    by_cases hz : z ∈ range S.torus
    swap
    · exact ⟨_, hT.isOpen_compl.mem_nhds hz, fun x y hx hy η hη =>
        good_piece η (.inl fun t => (hη t).2.elim id fun h => hBA ⟨h, (hη t).1⟩) hx hy⟩
    obtain ⟨⟨u, θ⟩, rfl⟩ := hz
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t₀, rfl⟩ := S.exists_rimAngle_eq θ
    obtain ⟨δ, hδ, hin⟩ := exists_pos_forall_mem_Icc t₀
    obtain ⟨e, he, hee⟩ := S.isLocalHomeomorph_rimChart (s₀, t₀, 0)
    refine ⟨e '' (e.source ∩ {p | |p.2.1 - t₀| < δ}),
      (e.isOpen_image_of_subset_source (e.open_source.inter
        (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left).mem_nhds
        ⟨_, ⟨he, by simpa using hδ⟩, by rw [← hee]; rfl⟩,
      fun x y hx hy η hη => ?_⟩
    -- the path in coordinates
    have hlift : ∀ t, η t ∈ e.target ∧ |(e.symm (η t)).2.1 - t₀| < δ ∧
        S.rimChart (e.symm (η t)) = η t := fun t => by
      obtain ⟨⟨p, ⟨hp, hpt⟩, hpe⟩, -⟩ := hη t
      rw [← hpe]
      exact ⟨e.map_source hp, by rwa [e.left_inv hp], by rw [hee, e.left_inv hp]⟩
    let ψ : C(ℝ × ℝ × ℝ, M) := ⟨fun p => S.rimChart (p.1, p.2.1, p.2.2.toNNReal),
      S.isLocalHomeomorph_rimChart.continuous.comp (by fun_prop)⟩
    let c : C(I, ℝ × ℝ × ℝ) := ⟨fun t => ((e.symm (η t)).1, (e.symm (η t)).2.1,
      ((e.symm (η t)).2.2 : ℝ)), by
        refine (show Continuous fun p : ℝ × ℝ × ℝ≥0 => (p.1, p.2.1, (p.2.2 : ℝ)) by
          fun_prop).comp (continuous_iff_continuousAt.2 fun t => ?_)
        exact ContinuousAt.comp (f := η) (e.continuousAt_symm (hlift t).1)
          η.continuous.continuousAt⟩
    have hψc : ∀ t, ψ (c t) = η t := fun t => by
      simp [ψ, c, (hlift t).2.2]
    obtain ⟨a, b, r, hc0⟩ : ∃ a b r, c 0 = (a, b, r) := ⟨_, _, _, rfl⟩
    obtain ⟨a', b', r', hc1⟩ : ∃ a b r, c 1 = (a, b, r) := ⟨_, _, _, rfl⟩
    -- a point and its steps down to the middle angle
    have down : ∀ (a b r : ℝ) (t : I), c t = (a, b, r) →
        (∀ p ∈ segment ℝ ((a, b, r) : ℝ × ℝ × ℝ) (a, b, 0), ψ p ∈ A) ∨
          ∀ p ∈ segment ℝ ((a, b, r) : ℝ × ℝ × ℝ) (a, b, 0), ψ p ∈ B := by
      intro a b r t hct
      have hmem : ψ (a, b, r) ∈ A ∪ B := by rw [← hct, hψc]; exact (hη t).2
      have hr : 0 ≤ r := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hct
        exact (show ((e.symm (η t)).2.2 : ℝ) = r from this) ▸ NNReal.coe_nonneg _
      have hseg : segment ℝ ((a, b, r) : ℝ × ℝ × ℝ) (a, b, 0) ⊆ {a} ×ˢ {b} ×ˢ Icc 0 r :=
        ((convex_singleton a).prod ((convex_singleton b).prod (convex_Icc 0 r))).segment_subset
          ⟨rfl, rfl, right_mem_Icc.2 hr⟩ ⟨rfl, rfl, left_mem_Icc.2 hr⟩
      rcases hr.eq_or_lt with rfl | hr'
      · have : ∀ p ∈ segment ℝ ((a, b, 0) : ℝ × ℝ × ℝ) (a, b, 0), p = (a, b, 0) := by simp
        exact hmem.imp (fun h p hp => this p hp ▸ h) fun h p hp => this p hp ▸ h
      have hne : r.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hr').ne'
      have hA' : ψ (a, b, r) ∈ A := hmem.elim id fun h => hBA ⟨h, fun ⟨q, hq⟩ =>
        hne (congrArg Prod.snd (S.isOpenEmbedding_collar.injective hq)).symm⟩
      refine .inl fun p hp => ?_
      obtain ⟨a₁, b₁, r₁⟩ := p
      obtain ⟨rfl, rfl, h0, hle⟩ := hseg hp
      exact hrad _ _ _ hA' hne (Real.toNNReal_le_toNNReal hle)
    -- the meridional and longitudinal steps
    have flat : ∀ (a a' b b' : ℝ) (m : ℤ), b ∈ Icc (m : ℝ) (m + 1) → b' ∈ Icc (m : ℝ) (m + 1) →
        (∀ p ∈ segment ℝ ((a, b, 0) : ℝ × ℝ × ℝ) (a', b', 0), ψ p ∈ A) ∨
          ∀ p ∈ segment ℝ ((a, b, 0) : ℝ × ℝ × ℝ) (a', b', 0), ψ p ∈ B := by
      intro a a' b b' m hb hb'
      have hseg : segment ℝ ((a, b, 0) : ℝ × ℝ × ℝ) (a', b', 0) ⊆
          univ ×ˢ Icc (m : ℝ) (m + 1) ×ˢ {0} :=
        (convex_univ.prod ((convex_Icc _ _).prod (convex_singleton 0))).segment_subset
          ⟨trivial, hb, rfl⟩ ⟨trivial, hb', rfl⟩
      have : ∀ p ∈ segment ℝ ((a, b, 0) : ℝ × ℝ × ℝ) (a', b', 0),
          ψ p = S.torus (Circle.exp p.1, S.rimAngle p.2.1) ∧ p.2.1 ∈ Icc (m : ℝ) (m + 1) := by
        rintro ⟨a₁, b₁, r₁⟩ hp
        obtain ⟨-, h, rfl⟩ := hseg hp
        exact ⟨by simp [ψ, rimChart, torus], h⟩
      exact (hann m).imp (fun h p hp => (this p hp).1 ▸ h _ _ (this p hp).2)
        fun h p hp => (this p hp).1 ▸ h _ _ (this p hp).2
    have good_seg : ∀ P Q : ℝ × ℝ × ℝ,
        ((∀ p ∈ segment ℝ P Q, ψ p ∈ A) ∨ ∀ p ∈ segment ℝ P Q, ψ p ∈ B) →
          Good (qmk ((Path.segment P Q).map ψ.continuous)) := fun P Q h =>
      good_piece _ (h.imp (fun h t => h _ (Path.range_segment P Q ▸ mem_range_self t))
        fun h t => h _ (Path.range_segment P Q ▸ mem_range_self t))
    have hab : ∀ (a b r : ℝ) (t : I), c t = (a, b, r) →
        ∃ m : ℤ, b ∈ Icc (m : ℝ) (m + 1) ∧ t₀ ∈ Icc (m : ℝ) (m + 1) := fun a b r t h =>
      hin b ((show (e.symm (η t)).2.1 = b from congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h) ▸
        (hlift t).2.1)
    obtain ⟨m, hm, hm₀⟩ := hab a b r 0 hc0
    obtain ⟨m', hm', hm₀'⟩ := hab a' b' r' 1 hc1
    have hflat : ∀ (a : ℝ) {b : ℝ} {m : ℤ}, b ∈ Icc (m : ℝ) (m + 1) → ψ (a, b, 0) ∈ A ∪ B :=
      fun a b m hb => (flat a a b b m hb hb).elim (fun h => .inl (h _ (left_mem_segment ..)))
        fun h => .inr (h _ (left_mem_segment ..))
    let P₀ := Path.segment ((a, b, r) : ℝ × ℝ × ℝ) (a, b, 0)
    let P₁ := Path.segment ((a, b, 0) : ℝ × ℝ × ℝ) (a, t₀, 0)
    let P₂ := Path.segment ((a, t₀, 0) : ℝ × ℝ × ℝ) (a', t₀, 0)
    let P₃ := Path.segment ((a', t₀, 0) : ℝ × ℝ × ℝ) (a', b', 0)
    let P₄ := Path.segment ((a', b', 0) : ℝ × ℝ × ℝ) (a', b', r')
    let P := (((P₀.trans P₁).trans P₂).trans P₃).trans P₄
    have hP : Good (qmk (P.map ψ.continuous)) := by
      simp only [P, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      refine good_trans (hflat _ hm') (good_trans (hflat _ hm₀')
        (good_trans (hflat _ hm₀) (good_trans (hflat _ hm) ?_ ?_) ?_) ?_) ?_
      · exact good_seg _ _ (down a b r 0 hc0)
      · exact good_seg _ _ (flat _ _ _ _ m hm hm₀)
      · exact good_seg _ _ (flat _ _ _ _ m hm₀ hm₀)
      · exact good_seg _ _ (flat _ _ _ _ m' hm₀' hm')
      · exact good_seg _ _ (by rw [segment_symm]; exact down a' b' r' 1 hc1)
    let C : Path ((a, b, r) : ℝ × ℝ × ℝ) (a', b', r') := ⟨c, hc0, hc1⟩
    have hhom : qmk (P.map ψ.continuous) = qmk (C.map ψ.continuous) :=
      Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic P C).map ψ)
    rw [hhom] at hP
    have hx' : ψ (a, b, r) = x := by rw [← hc0, hψc, η.source]
    have hy' : ψ (a', b', r') = y := by rw [← hc1, hψc, η.target]
    subst hx' hy'
    rw [show η = C.map ψ.continuous from Path.ext (funext fun t => (hψc t).symm)]
    exact hP hx hy
  refine ⟨cosetLabelling K k hloc, ?_⟩
  refine QuotientGroup.eq.2 ?_
  rw [mul_one, inv_mem_iff]
  have := conjLoop_mem_loopsIn hA (p := Path.refl x₀) (γ := Path.refl x₀) (fun _ => hA)
    (fun _ => hA) (hγA x₀ (.inl hA) hA)
  exact hKA this

/-- The squashed height: everything below one to zero, nothing from two on moved. -/
def squashHeight (r : ℝ≥0) : ℝ≥0 := min r (2 * (r - 1))

/-- **The squash.**  The collar is pushed onto the torus up to height one, by a deformation of the
identity that keeps the two pieces and the torus. -/
theorem exists_squash [T2Space M] :
    ∃ (f : C(M, M)) (F : (ContinuousMap.id M).Homotopy f),
      (∀ s, ∀ x ∈ range S.torus, F (s, x) = x) ∧ MapsTo f S.pieceOne S.pieceOne ∧
      MapsTo f S.pieceTwo S.pieceTwo ∧ MapsTo f (S.collar '' {p | p.2 ≤ 1}) (range S.torus) := by
  classical
  let φ : I → ℝ≥0 → ℝ≥0 := fun t r =>
    ((1 - (t : ℝ)) * r + t * squashHeight r).toNNReal
  let move : I × M → M := fun p =>
    Function.extend S.collar (fun q => S.collar (q.1, φ p.1 q.2)) id p.2
  have hmove : ∀ t q, move (t, S.collar q) = S.collar (q.1, φ t q.2) := fun t q =>
    S.isOpenEmbedding_collar.injective.extend_apply _ _ q
  have hout : ∀ t x, x ∉ range S.collar → move (t, x) = x := fun t x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hfix : ∀ t (r : ℝ≥0), squashHeight r = r → φ t r = r := fun t r h => by
    simp only [φ, h]
    rw [show (1 - (t : ℝ)) * r + t * r = r by ring, Real.toNNReal_coe]
  have hhigh : ∀ r : ℝ≥0, 2 ≤ r → squashHeight r = r := fun r hr => by
    refine min_eq_left ?_
    have h1 : (1 : ℝ≥0) ≤ r := le_trans one_le_two hr
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub h1]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    linarith
  let A : Set M := S.collar '' {q | q.2 ≤ 2}
  let B : Set M := (S.collar '' {q | q.2 < 2})ᶜ
  have hA : IsCompact A := by
    refine IsCompact.image ?_ S.isOpenEmbedding_collar.continuous
    have : {q : (Circle × Circle) × ℝ≥0 | q.2 ≤ 2} = univ ×ˢ Icc 0 2 := by ext q; simp
    rw [this]
    exact isCompact_univ.prod isCompact_Icc
  have hB : IsClosed B := (S.isOpenEmbedding_collar.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have hcontA : ContinuousOn move (univ ×ˢ A) := by
    let e := S.isOpenEmbedding_collar.toOpenPartialHomeomorph S.collar
    have hs : ContinuousOn (fun p : I × M => e.symm p.2) (univ ×ˢ range S.collar) :=
      e.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by simpa [e] using hp.2
    have hg : ContinuousOn (fun p : I × M => S.collar ((e.symm p.2).1, φ p.1 (e.symm p.2).2))
        (univ ×ˢ range S.collar) := by
      refine S.isOpenEmbedding_collar.continuous.comp_continuousOn ?_
      exact (show Continuous fun z : I × (Circle × Circle) × ℝ≥0 => (z.2.1, φ z.1 z.2.2) by
        simp only [φ, squashHeight]; fun_prop).comp_continuousOn
          (continuous_fst.continuousOn.prodMk hs)
    refine (hg.mono (prod_mono subset_rfl (image_subset_range _ _))).congr ?_
    rintro ⟨t, _⟩ ⟨-, q, -, rfl⟩
    rw [hmove]
    show _ = S.collar ((e.symm (e q)).1, φ t (e.symm (e q)).2)
    rw [e.left_inv (by simp [e])]
  have hcontB : ContinuousOn move (univ ×ˢ B) :=
    continuous_snd.continuousOn.congr fun ⟨t, x⟩ hp => by
      by_cases hr : x ∈ range S.collar
      · obtain ⟨q, rfl⟩ := hr
        rw [hmove, hfix t _ (hhigh _ (not_lt.1 fun h => hp.2 ⟨q, h, rfl⟩))]
      · exact hout t x hr
  have hcont : Continuous move := by
    have := hcontA.union_of_isClosed hcontB (isClosed_univ.prod hA.isClosed)
      (isClosed_univ.prod hB)
    rw [← prod_union, show A ∪ B = univ from eq_univ_of_forall fun x => by
      by_cases h : x ∈ S.collar '' {q | q.2 < 2}
      · obtain ⟨q, hq, rfl⟩ := h
        exact .inl ⟨q, le_of_lt (a := q.2) hq, rfl⟩
      · exact .inr h, univ_prod_univ] at this
    exact continuousOn_univ.1 this
  have hkeep : ∀ (X : Set M) (P : Circle × Circle → Prop), (∀ q, S.collar q ∈ X ↔ P q.1) →
      MapsTo (fun x => move (1, x)) X X := fun X P hX x hx => by
    by_cases hr : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := hr
      show move (1, S.collar q) ∈ X
      rw [hmove, hX]
      exact (hX q).1 hx
    · show move (1, x) ∈ X
      rwa [hout _ _ hr]
  refine ⟨⟨fun x => move (1, x), hcont.comp (Continuous.prodMk_right 1)⟩,
    { toFun := move
      continuous_toFun := hcont
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }, ?_, 
    hkeep _ (fun q => ((q.2 : ℂ) ^ S.num).im ≤ 0) S.collar_mem_pieceOne,
    hkeep _ (fun q => 0 ≤ ((q.2 : ℂ) ^ S.num).im) S.collar_mem_pieceTwo, ?_⟩
  · show move (0, x) = x
    by_cases hr : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := hr
      rw [hmove]
      simp [φ]
    · exact hout _ _ hr
  · rintro s _ ⟨q, rfl⟩
    show move (s, S.collar (q, 0)) = S.collar (q, 0)
    rw [hmove, hfix s 0 (by simp [squashHeight])]
  · rintro _ ⟨⟨q, r⟩, (hr : r ≤ 1), rfl⟩
    refine ⟨q, ?_⟩
    show S.collar (q, 0) = move (1, S.collar (q, r))
    rw [hmove]
    simp [φ, squashHeight, tsub_eq_zero_of_le hr]

end CyclicSurgery.Split

end
