/-
A smooth family of ribbon diagrams over a surface is a sequence of isotopies, each fixed except in
the interior of a 3-ball.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Exists
import Canon.Lemmas.RibbonGraph.Surface.Bordered

/-!
# Smooth families of ribbon diagrams are sequences of isotopies inside balls

Two ribbon diagrams over an open subset `U` of a surface `S` that are joined by a smooth family of
diagrams over `U` are isomorphic diagrams of `S`.

For a short time the coupons can be moved one after the other, each with the ends of its ribbons
inside a cube, and what remains moves the ribbons away from their ends, which is a motion of space.

## Main results

* `ComplementaryLemmas.isomorphic_toIn_of_isDeformationStep`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open FurtherNotions FurtherNotions.RibbonGraphB.SurfaceDiagram FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

universe v u

namespace ComplementaryLemmas

/-! ### Weights -/

/-- The smooth functions `n` on the ribbons and the numbers `m` of the coupons of a ribbon graph
agree near the ends that are attached to coupons, and `n` is constant near the free ends. -/
structure IsWeight (Γ : RibbonGraphB) (w : ℝ) (n : Fin Γ.ribbons → ℝ → ℝ)
    (m : Fin Γ.coupons → ℝ) : Prop where
  contDiff (r : Fin Γ.ribbons) : ContDiff ℝ ∞ (n r)
  periodic (r : Fin Γ.ribbons) : Γ.annular r = true → Function.Periodic (n r) 1
  leg {c : Fin Γ.coupons} {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) {s : ℝ}
    (hs : |s - level b.2| < w) : n b.1 s = m c
  free {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) {s : ℝ} (hs : |s - level b.2| < w) :
    n b.1 s = n b.1 (level b.2)

variable {Γ : RibbonGraphB} {w : ℝ}

/-- How near the coupons of a set a point is, is a weight. -/
theorem isWeight_nearness (hw : 0 < w) (hw' : w ≤ 1 / 4) (I : Finset (Fin Γ.coupons)) :
    IsWeight Γ w (nearness Γ w I) fun c => if c ∈ I then 1 else 0 where
  contDiff := contDiff_nearness w I
  periodic r hr s := by rw [nearness_of_annular w I hr, nearness_of_annular w I hr]
  leg hb s hs := nearness_of_mem hw hw' I hb hs.le
  free hb s hs := by
    rw [nearness_of_isFree hw I hb (by linarith), nearness_of_isFree hw I hb
      (by rw [sub_self, abs_zero]; linarith)]

/-- Weights can be mixed. -/
theorem IsWeight.mix {n n' : Fin Γ.ribbons → ℝ → ℝ} {m m' : Fin Γ.coupons → ℝ}
    (h : IsWeight Γ w n m) (h' : IsWeight Γ w n' m') (u : ℝ) :
    IsWeight Γ w (fun r s => (1 - u) * n r s + u * n' r s) fun c => (1 - u) * m c + u * m' c where
  contDiff r := (contDiff_const.mul (h.contDiff r)).add (contDiff_const.mul (h'.contDiff r))
  periodic r hr s := by beta_reduce; rw [h.periodic r hr, h'.periodic r hr]
  leg hb s hs := by rw [h.leg hb hs, h'.leg hb hs]
  free hb s hs := by rw [h.free hb hs, h'.free hb hs]

/-- The values of a weight and its derivative are at most `L`. -/
structure IsWeight.BoundedBy (n : Fin Γ.ribbons → ℝ → ℝ) (m : Fin Γ.coupons → ℝ) (L : ℝ) :
    Prop where
  ribbon (r : Fin Γ.ribbons) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) : |n r s| ≤ L ∧ |deriv (n r) s| ≤ L
  coupon (c : Fin Γ.coupons) : |m c| ≤ L

/-- A mixture of two numbers of size at most `L` has size at most `L`. -/
theorem abs_mix_le {a b L u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |(1 - u) * a + u * b| ≤ L := by
  rw [abs_le] at *
  constructor <;> nlinarith [hu.1, hu.2]

/-- Mixing keeps a bound. -/
theorem IsWeight.BoundedBy.mix {n n' : Fin Γ.ribbons → ℝ → ℝ} {m m' : Fin Γ.coupons → ℝ} {L u : ℝ}
    (hn : IsWeight Γ w n m) (hn' : IsWeight Γ w n' m') (h : BoundedBy n m L)
    (h' : BoundedBy n' m' L) (hu : u ∈ Icc (0 : ℝ) 1) :
    BoundedBy (fun r s => (1 - u) * n r s + u * n' r s) (fun c => (1 - u) * m c + u * m' c) L where
  ribbon r s hs := by
    refine ⟨abs_mix_le hu (h.ribbon r hs).1 (h'.ribbon r hs).1, ?_⟩
    have hd := (((hn.contDiff r).differentiable (by simp) s).hasDerivAt.const_mul (1 - u)).add
      (((hn'.contDiff r).differentiable (by simp) s).hasDerivAt.const_mul u)
    rw [show (fun s => (1 - u) * n r s + u * n' r s) = (fun s => (1 - u) * n r s) +
      fun s => u * n' r s from rfl, hd.deriv]
    exact abs_mix_le hu (h.ribbon r hs).2 (h'.ribbon r hs).2
  coupon c := abs_mix_le hu (h.coupon c) (h'.coupon c)

/-! ### Diagrams with weighted times -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The curves, framings and squares of a family, each point taken at the time `t₀` plus `q` times
its weight. -/
def weightedData (x : Γ.Colouring C) (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
    (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ) (t₀ q : ℝ)
    (n : Fin Γ.ribbons → ℝ → ℝ) (m : Fin Γ.coupons → ℝ) : Data C M :=
  ⟨Γ, x, fun r s => γ r (t₀ + q * n r s, s), fun r s => ν r (t₀ + q * n r s, s),
    fun c y => κ c (t₀ + q * m c, y)⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {x : Γ.Colouring C}
  {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- For a short time the data with weighted times are those of a diagram. -/
theorem exists_diagram_weighted (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ E : SurfaceDiagram U A B, E.data = dataAt x γ ν κ t) (t₀ : ℝ) (hw : 0 < w) {L : ℝ}
    (hL : 0 < L) : ∃ η > 0, ∀ q, |q| < η → ∀ n m, IsWeight Γ w n m → IsWeight.BoundedBy n m L →
      ∃ E : SurfaceDiagram U A B, E.data = weightedData x γ ν κ t₀ q n m := by
  obtain ⟨δ, hδ, h⟩ := exists_diagram_reclock hs hS t₀ hw
  refine ⟨δ / L, div_pos hδ hL, fun q hq n m hn hb => h _ (fun c => t₀ + q * m c)
    (fun r => contDiff_const.add (contDiff_const.mul (hn.contDiff r))) (fun r hr s => ?_)
    (fun r s hs => ⟨?_, ?_⟩) (fun c => ?_) (fun c top b hc s hs => ?_) fun b hb s hs => ?_⟩
  all_goals rw [lt_div_iff₀ hL] at hq
  · rw [hn.periodic r hr]
  · rw [add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb.ribbon r hs).1 (abs_nonneg q)).trans_lt hq
  · have hd := ((((hn.contDiff r).differentiable (by simp) s).hasDerivAt.const_mul q).const_add t₀)
    rw [hd.deriv, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb.ribbon r hs).2 (abs_nonneg q)).trans_lt hq
  · rw [add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb.coupon c) (abs_nonneg q)).trans_lt hq
  · rw [hn.leg hc hs]
  · rw [hn.free hb hs]

omit [IsOrientedAtlas M] [T2Space M] in
/-- A family that is smooth on a set of times is smooth on a smaller set. -/
theorem isSmoothFamily_mono {J J' : Set ℝ} (h : J' ⊆ J) (hs : IsSmoothFamily J γ ν κ) :
    IsSmoothFamily J' γ ν κ where
  strand r := ⟨(hs.strand r).1.mono (prod_mono h Subset.rfl),
    (hs.strand r).2.mono (prod_mono h Subset.rfl)⟩
  framing r := ⟨(hs.framing r).1.mono (prod_mono h Subset.rfl),
    (hs.framing r).2.mono (prod_mono h Subset.rfl)⟩
  plaque c := ⟨(hs.plaque c).1.mono (prod_mono h Subset.rfl),
    (hs.plaque c).2.mono (prod_mono h Subset.rfl)⟩

omit [IsOrientedAtlas M] [T2Space M] in
/-- The mixtures of two weights make a smooth family. -/
theorem isSmoothFamily_mix (hs : IsSmoothFamily univ γ ν κ) {n n' : Fin Γ.ribbons → ℝ → ℝ}
    {m m' : Fin Γ.coupons → ℝ} (hn : IsWeight Γ w n m) (hn' : IsWeight Γ w n' m') (t₀ q : ℝ)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsSmoothFamily univ
      (fun r p => γ r (t₀ + q * ((1 - θ p.1) * n r p.2 + θ p.1 * n' r p.2), p.2))
      (fun r p => ν r (t₀ + q * ((1 - θ p.1) * n r p.2 + θ p.1 * n' r p.2), p.2))
      fun c p => κ c (t₀ + q * ((1 - θ p.1) * m c + θ p.1 * m' c), p.2) :=
  isSmoothFamily_comp_time hs
    (T := fun r p => t₀ + q * ((1 - θ p.1) * n r p.2 + θ p.1 * n' r p.2))
    (fun r => contDiff_const.add (contDiff_const.mul
      (((contDiff_const.sub (hθ.comp contDiff_fst)).mul ((hn.contDiff r).comp contDiff_snd)).add
        ((hθ.comp contDiff_fst).mul ((hn'.contDiff r).comp contDiff_snd)))))
    (τ := fun c p => t₀ + q * ((1 - θ p) * m c + θ p * m' c))
    fun _ => contDiff_const.add (contDiff_const.mul
      (((contDiff_const.sub hθ).mul contDiff_const).add (hθ.mul contDiff_const)))

/-! ### Balls round the coupons -/

variable {S : Set M}

omit [IsOrientedAtlas M] in
/-- The interior of a cube over an open subset of the surface is in the interior of a 3-ball. -/
theorem isInBall_cube (h : (U : Set M) ⊆ S) {ε : ℝ × ℝ × ℝ → M × ℝ} (hε : IsSurfaceCube U ε) :
    DiagramIn.IsInBall S (ε '' openCube) := by
  have hc : CompactSpace (Icc (0 : ℝ × ℝ × ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have e : Icc (0 : ℝ × ℝ × ℝ) 1 ≃ₜ ε '' Icc 0 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn ε _ hε.2.2.1)
      (hε.contMDiff.continuous.continuousOn.domRestrict.subtype_mk _)
  obtain ⟨b⟩ := isThreeBall_cube
  refine ⟨hε.isOpen_image, hε.image_subset.trans (prod_mono (subset_univ _) Subset.rfl),
    ε '' Icc 0 1, ⟨e.symm.trans b⟩, ?_,
    inter_subset_left.trans (image_mono openCube_subset_Icc)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨subset_closure (h (hε.2.2.2 x hx).1), (hε.2.2.2 x hx).2.1⟩

/-- In a family of diagrams every coupon stays for a short time, with the ends of the ribbons that
are attached to it, in the interior of one 3-ball. -/
theorem exists_isInBall_coupon (h : (U : Set M) ⊆ S) (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ E : SurfaceDiagram U A B, E.data = dataAt x γ ν κ t) (t₀ : ℝ)
    (c : Fin Γ.coupons) : ∃ (W : Set (M × ℝ)) (ρ : ℝ), DiagramIn.IsInBall S W ∧ 0 < ρ ∧
      ∀ t, |t - t₀| < ρ → (∀ q ∈ unitSquare, κ c (t, q) ∈ W) ∧
        ∀ top, ∀ b ∈ Γ.legs c top, ∀ s, |s - level b.2| < ρ → γ b.1 (t, s) ∈ W := by
  obtain ⟨ε, b', b, hε⟩ := CouponCube.exists_isCouponCube (ofData _ (hS t₀)) c
    (x := fun top i => (i + 1) / ((Γ.legs c top).length + 1)) (fun top i j hij => by
      have : (i : ℝ) < j := by exact_mod_cast hij
      show ((i : ℝ) + 1) / _ < (j + 1) / _
      gcongr) fun top i => by
      have : (i : ℝ) < (Γ.legs c top).length := by exact_mod_cast i.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hW := isInBall_cube h hε.isSurfaceCube
  have hWo := hε.isSurfaceCube.isOpen_image
  have hκ (q : ℝ × ℝ) (hq : q ∈ unitSquare) : κ c (t₀, q) ∈ ε '' openCube := by
    obtain ⟨z, hz, e, -⟩ := hε.plaque q hq
    exact ⟨z, hz, e⟩
  have hκc : Continuous (κ c) := by
    have h := hs.plaque c
    rw [univ_prod_univ, contMDiffOn_univ, contDiffOn_univ] at h
    exact h.1.continuous.prodMk h.2.continuous
  have hγc (r : Fin Γ.ribbons) : Continuous (γ r) := by
    have h := hs.strand r
    rw [univ_prod_univ, contMDiffOn_univ, contDiffOn_univ] at h
    exact h.1.continuous.prodMk h.2.continuous
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ unitSquare, κ c (t, q) ∈ ε '' openCube :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq =>
      hκc.continuousAt.eventually (hWo.mem_nhds (hκ q hq))
  have h2 (b : Fin Γ.ribbons × Bool) : ∃ ρ > 0, (∃ top, b ∈ Γ.legs c top) →
      ∀ t s, |t - t₀| < ρ → |s - level b.2| < ρ → γ b.1 (t, s) ∈ ε '' openCube := by
    by_cases hb : ∃ top, b ∈ Γ.legs c top
    · obtain ⟨top, hb⟩ := hb
      obtain ⟨y, -, hy⟩ := CouponCube.exists_places (ofData _ (hS t₀)) c top
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
      have h0 : γ ((Γ.legs c top).get i).1 (t₀, level ((Γ.legs c top).get i).2) ∈
          ε '' openCube := by
        have e : γ ((Γ.legs c top).get i).1 (t₀, level ((Γ.legs c top).get i).2) =
            κ c (t₀, y i, level top) := (hy i).2.1
        rw [e]
        exact hκ _ ⟨Ioo_subset_Icc_self (hy i).1, by cases top <;> norm_num [level]⟩
      obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
        ((hγc _).continuousAt.eventually (hWo.mem_nhds h0))
      refine ⟨ρ, hρ, fun _ t s ht hs => h ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ht hs
    · exact ⟨1, one_pos, fun h => (hb h).elim⟩
  choose ρ hρ h2 using h2
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ρ₂, hρ₂, h3, h4⟩ := CouponCube.exists_pos_lt hρ hρ₁
  exact ⟨ε '' openCube, ρ₂, hW, hρ₂, fun t ht => ⟨h1 ((Real.dist_eq t t₀).trans_lt (ht.trans h3)),
    fun top b hb s hs => h2 b ⟨top, hb⟩ t s (ht.trans (h4 b)) (hs.trans (h4 b))⟩⟩

/-! ### The sequence of isotopies -/

/-- In a family of diagrams whose ribbons stand still near their free ends, the isomorphism class of
the diagram is locally constant in the time. -/
theorem eventually_isomorphic (h : (U : Set M) ⊆ S) (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ E : SurfaceDiagram U A B, E.data = dataAt x γ ν κ t) (t₀ : ℝ) {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hfree : ∀ b, Γ.IsFree b → ∀ t s, |s - level b.2| < w₀ →
      γ b.1 (t, s) = γ b.1 (t₀, s) ∧ ν b.1 (t, s) = ν b.1 (t₀, s)) :
    ∀ᶠ t in 𝓝 t₀, RibbonGraphB.DiagramIn.Isomorphic ((ofData _ (hS t)).toIn h)
      ((ofData _ (hS t₀)).toIn h) := by
  choose W ρ hW hρ hin using exists_isInBall_coupon h hs hS t₀
  obtain ⟨w, hw, hw', hwρ⟩ := CouponCube.exists_pos_lt (fun c => half_pos (hρ c))
    (lt_min (by norm_num : (0 : ℝ) < 1 / 4) hw₀)
  have hw4 : w ≤ 1 / 4 := hw'.le.trans (min_le_left _ _)
  have hww₀ : w ≤ w₀ := hw'.le.trans (min_le_right _ _)
  obtain ⟨K, hK0, hK⟩ := exists_nearness_bound Γ w
  have hL : 0 < K + 1 := by positivity
  obtain ⟨η₁, hη₁, hyb⟩ := exists_diagram_weighted hs hS t₀ hw hL
  obtain ⟨η, hη, hηη, hηρ⟩ := CouponCube.exists_pos_lt (fun c => div_pos (hρ c) hL) hη₁
  -- the weights
  have hwt (I : Finset (Fin Γ.coupons)) := isWeight_nearness (Γ := Γ) hw hw4 I
  have hbd (I : Finset (Fin Γ.coupons)) : IsWeight.BoundedBy (nearness Γ w I)
      (fun c => if c ∈ I then 1 else 0) (K + 1) :=
    ⟨fun r s hs => ⟨(hK I r s hs).1.trans (by linarith), (hK I r s hs).2.trans (by linarith)⟩,
      fun c => by split_ifs <;> simp <;> linarith⟩
  have hwt1 : IsWeight Γ w (fun _ _ => 1) fun _ => 1 :=
    ⟨fun _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hbd1 : IsWeight.BoundedBy (Γ := Γ) (fun _ _ => 1) (fun _ => 1) (K + 1) :=
    ⟨fun r s hs => by simp; constructor <;> linarith, fun c => by simp; linarith⟩
  -- the mixtures
  have hθ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hθs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hq' {q : ℝ} (hq : |q| < η) : |q| < η₁ := hq.trans hηη
  have htime (c : Fin Γ.coupons) {q a : ℝ} (hq : |q| < η) (ha : |a| ≤ K + 1) :
      |t₀ + q * a - t₀| < ρ c := by
    rw [add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg q)).trans_lt
      ((lt_div_iff₀ hL).1 (hq.trans (hηρ c)))
  -- the coupons move one after the other
  have hstep {q : ℝ} (hq : |q| < η) (I : Finset (Fin Γ.coupons)) (c : Fin Γ.coupons) :
      RibbonGraphB.DiagramIn.Isomorphic
        ((ofData _ (hyb q (hq' hq) _ _ (hwt I) (hbd I))).toIn h)
        ((ofData _ (hyb q (hq' hq) _ _ (hwt (insert c I)) (hbd (insert c I)))).toIn h) := by
    have hsm := isSmoothFamily_mix hs (hwt I) (hwt (insert c I)) t₀ q hθs
    have hoth (c' : Fin Γ.coupons) (h : c' ≠ c) :
        (if c' ∈ insert c I then (1 : ℝ) else 0) = if c' ∈ I then 1 else 0 :=
      if_congr (Finset.mem_insert.trans (or_iff_right h)) rfl rfl
    refine .rel _ _ (.inr ⟨_, _, _, isSmoothFamily_mono (subset_univ _) hsm, fun t _ => ?_, ?_, ?_,
      W c, hW c, fun t _ => ⟨fun r s hs => ?_, fun c' y hy => ?_⟩⟩)
    · obtain ⟨E, hE⟩ := hyb q (hq' hq) _ _
        ((hwt I).mix (hwt (insert c I)) (Real.smoothTransition t))
        ((hbd I).mix (hwt I) (hwt (insert c I)) (hbd (insert c I)) (hθ t))
      exact ⟨E.toIn h, hE⟩
    · change weightedData x γ ν κ t₀ q _ _ = dataAt x _ _ _ 0
      simp [dataAt, weightedData]
    · change weightedData x γ ν κ t₀ q _ _ = dataAt x _ _ _ 1
      simp [dataAt, weightedData]
    · by_cases hr : ∃ e top, (r, e) ∈ Γ.legs c top ∧ |s - level e| < 2 * w
      · obtain ⟨e, top, he, hse⟩ := hr
        have hs' : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hmem (t : ℝ) := (hin c _ (htime c hq (((hbd I).mix (hwt I) (hwt (insert c I))
          (hbd (insert c I)) (hθ t)).ribbon r hs').1)).2 top (r, e) he s
            (hse.trans (by linarith [hwρ c]))
        exact .inl ⟨hmem 0, hmem t⟩
      · push Not at hr
        have e : nearness Γ w (insert c I) r s = nearness Γ w I r s := nearness_insert hw I c hr
        simp only [e, ← add_mul, sub_add_cancel, and_self, or_true]
    · by_cases hc' : c' = c
      · subst hc'
        have hmem (t : ℝ) := (hin c' _ (htime c' hq (((hbd I).mix (hwt I) (hwt (insert c' I))
          (hbd (insert c' I)) (hθ t)).coupon c'))).1 y hy
        exact .inl ⟨hmem 0, hmem t⟩
      · simp only [hoth c' hc', ← add_mul, sub_add_cancel, or_true]
  have hmoved {q : ℝ} (hq : |q| < η) (I : Finset (Fin Γ.coupons)) :
      RibbonGraphB.DiagramIn.Isomorphic ((ofData _ (hS t₀)).toIn h)
        ((ofData _ (hyb q (hq' hq) _ _ (hwt I) (hbd I))).toIn h) := by
    induction I using Finset.induction_on with
    | empty =>
      have e : ofData _ (hS t₀) = ofData _ (hyb q (hq' hq) _ _ (hwt ∅) (hbd ∅)) :=
        data_injective (by simp [dataAt, weightedData, nearness])
      rw [← e]
      exact .refl _
    | insert c I _ ih => exact ih.trans _ _ _ (hstep hq I c)
  -- then the ribbons move away from the coupons
  have hlast {q : ℝ} (hq : |q| < η) :
      (ofData _ (hyb q (hq' hq) _ _ (hwt Finset.univ) (hbd Finset.univ))).SpaceIsotopic
        (ofData _ (hS (t₀ + q))) := by
    have hD (t : ℝ) := hyb q (hq' hq) _ _ ((hwt Finset.univ).mix hwt1 (Real.smoothTransition t))
      ((hbd Finset.univ).mix (hwt Finset.univ) hwt1 hbd1 (hθ t))
    have h := isomorphic_of_ribbon_motion (isSmoothFamily_mix hs (hwt Finset.univ) hwt1 t₀ q hθs)
      (S := fun t => ofData _ (hD t)) (x := x) (fun t => rfl) (fun c t y => by simp)
      (fun r hr e => ?_) 0 1
    · have e0 : ofData _ (hD 0) =
          ofData _ (hyb q (hq' hq) _ _ (hwt Finset.univ) (hbd Finset.univ)) :=
        data_injective (by simp [weightedData])
      have e1 : ofData _ (hD 1) = ofData _ (hS (t₀ + q)) :=
        data_injective (by simp [dataAt, weightedData])
      rwa [e0, e1] at h
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (level e) hw] with s hse t
      rw [Metric.mem_ball, Real.dist_eq] at hse
      by_cases hb : Γ.IsFree (r, e)
      · have h1 := hfree (r, e) hb
        exact ⟨((h1 _ s (hse.trans_le hww₀)).1).trans (h1 _ s (hse.trans_le hww₀)).1.symm,
          ((h1 _ s (hse.trans_le hww₀)).2).trans (h1 _ s (hse.trans_le hww₀)).2.symm⟩
      · obtain ⟨c, top, hc⟩ : ∃ c top, (r, e) ∈ Γ.legs c top := by
          by_contra! h
          exact hb ⟨hr, h⟩
        have h1 : nearness Γ w Finset.univ r s = 1 := by
          simpa using (hwt Finset.univ).leg hc hse
        simp only [h1, mul_one, sub_add_cancel, and_self]
  have h1 : ∀ᶠ q in 𝓝 (0 : ℝ), RibbonGraphB.DiagramIn.Isomorphic
      ((ofData _ (hS (t₀ + q))).toIn h) ((ofData _ (hS t₀)).toIn h) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
    exact ((hmoved hq _).trans _ _ _ ((hlast hq).toIn h)).symm
  have h2 : Filter.Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  filter_upwards [h2.eventually h1] with t ht
  rwa [add_sub_cancel] at ht

/-- **A smooth family of diagrams is a sequence of isotopies inside balls.** Diagrams over an open
subset of the surface `S` that are joined by a smooth family are isomorphic diagrams of `S`. -/
theorem isomorphic_toIn_of_isDeformationStep (h : (U : Set M) ⊆ S) {F G : SurfaceDiagram U A B}
    (hFG : F.IsDeformationStep G) :
    RibbonGraphB.DiagramIn.Isomorphic (F.toIn h) (G.toIn h) := by
  obtain ⟨F', G', γ, ν, κ, w, hF, hG, hs, hS, h0, h1, hw, hfree⟩ := exists_still_free_ends hFG
  let R : Setoid (RibbonGraphB.DiagramIn (A.toIn h) (B.toIn h)) :=
    ⟨RibbonGraphB.DiagramIn.Isomorphic, Relation.EqvGen.is_equivalence _⟩
  have hloc : IsLocallyConstant fun t => Quotient.mk R ((ofData _ (hS t)).toIn h) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (eventually_isomorphic h hs hS t hw fun b hb t' s hs =>
        ⟨(hfree b.1 b.2 hb t' s hs).1.trans (hfree b.1 b.2 hb t s hs).1.symm,
          (hfree b.1 b.2 hb t' s hs).2.trans (hfree b.1 b.2 hb t s hs).2.symm⟩).mono
        fun _ => Quotient.sound (s := R)
  have e0 : F' = ofData _ (hS 0) := data_injective h0
  have e1 : G' = ofData _ (hS 1) := data_injective h1
  have h01 := Quotient.exact (hloc.apply_eq_of_preconnectedSpace 0 1)
  rw [← e0, ← e1] at h01
  exact (hF.toIn h).trans _ _ _ (h01.trans _ _ _ (hG.toIn h).symm)

/-- Isomorphic diagrams over an open subset of the surface `S` are isomorphic diagrams of `S`. -/
theorem _root_.RibbonGraphB.SurfaceDiagram.Isomorphic.toIn (h : (U : Set M) ⊆ S)
    {F G : SurfaceDiagram U A B} (hFG : F.Isomorphic G) :
    RibbonGraphB.DiagramIn.Isomorphic (F.toIn h) (G.toIn h) := by
  induction hFG with
  | rel F G r =>
    exact r.elim (fun ⟨H, hH⟩ => .rel _ _ (.inl ⟨H, hH.toIn h⟩))
      (isomorphic_toIn_of_isDeformationStep h)
  | refl F => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end ComplementaryLemmas
