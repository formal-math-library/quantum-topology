/-
Every pointed diagram with one basepoint is carried by a diffeomorphism of its surface to one
whose discs are regular for the complex structure.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerAnalysis.GenericCurves.DenseCleanStrands
import Canon.Lemmas.FloerAnalysis.GenericCurves.Flatten
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedCircles
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedDiscs
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovingFamily
import Canon.Lemmas.FloerAnalysis.GenericCurves.Subdiagram
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.DenseClean

/-!
# Diagrams with regular discs

A pointed diagram with one basepoint is carried by a diffeomorphism of its surface, which fixes
the crossings and the basepoint, to a diagram such that all discs for the complex structure are
regular, those of index one have clean curves, and the others are limits of discs with clean
curves.

First the crossings are made flat.  Then the lower circles are moved near them by a generic small
sum of motions, at once for all discs of all subfamilies of the circles: a disc with a constant
strand is a disc of fewer circles.

## Main results

* `FloerAnalysis.GenericCurves.exists_pushforward_isRegularDisc`: the diffeomorphism.
-/

open FarFloer FarFloer.Based.TR FloerAnalysis.TR HeegaardFloer Filter Metric Set
open Complex.HadamardThreeLines (verticalStrip)
open SymmetricProductSpace
open Topology
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A chart of an open part of a space is one of the space. -/
private theorem exists_chart_of_mem_nhdsWithin {X : Type*} [TopologicalSpace X] {M N : Set X}
    (hMN : M ⊆ N) (h : ∀ v ∈ M, M ∈ 𝓝[N] v) {u : M} {n : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hu : u ∈ e.source) :
    ∃ f : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), inclusion hMN u ∈ f.source := by
  have : Nonempty M := ⟨u⟩
  have hi : IsOpenEmbedding (inclusion hMN) := by
    refine ⟨.inclusion hMN, isOpen_iff_mem_nhds.2 fun v hv => ?_⟩
    rw [range_inclusion] at hv ⊢
    exact mem_nhds_subtype_iff_nhdsWithin.2 (mem_of_superset
      (inter_mem self_mem_nhdsWithin (h _ hv)) fun w hw => ⟨⟨w, hw.1⟩, hw.2, rfl⟩)
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  change (hi.toOpenPartialHomeomorph _).symm (inclusion hMN u) ∈ e.source
  rwa [hi.toOpenPartialHomeomorph_left_inv]

/-- The discs of the circles `a`, `b` for the complex structure that are not constant are regular
and have positive index, which is the dimension of the space of discs; those of index one without
constant strands have clean curves at the points `z`, and the other discs without constant strands
are limits of discs with clean curves. -/
private def HasGoodDiscs (p : ℝ≥0∞) [Fact (1 ≤ p)] {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m k : ℕ} (a b : Fin m → Circle → S)
    (z : Fin k → S) : Prop :=
  ∀ (x y : SymmetricProductSpace S m) (u : holomorphicDiscs a b x y),
    ((∃ z z', u.1 z ≠ u.1 z') →
      IsRegularDisc (d := m) p (complexStructurePath (SymmetricProductSpace S m))
        (torus (range ∘ a)) (torus (range ∘ b)) x y u ∧
      ∀ μ, HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) x y u.1 μ → 0 < μ ∧
        ∃ n : ℕ, n = μ ∧ ∃ f : OpenPartialHomeomorph (holomorphicDiscs a b x y)
          (EuclideanSpace ℝ (Fin n)), u ∈ f.source) ∧
    ((∀ e ∈ points x, ∃ q ∈ strip, e ∉ points (stripForm u.1 q)) → ∀ j,
      (HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) x y u.1 1 →
        ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (z j) (fun ζ => stripForm u.1 (ζ.re, ζ.im)) ζ) ∧
      u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
        IsCleanAt (z j) (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ})

/-- **Discs of a subfamily.**  For generic small motions the discs of some of the moved circles
are good. -/
private theorem exists_nhds_eventually_hasGoodDiscs {E : PointedDiagram} (hk : E.k = 1)
    {φ : OpenPartialHomeomorph E.Surface ℂ} (hφ : IsFlat E.lower E.upper φ)
    {w : crossings E.lower E.upper × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters E.lower E.upper →L[ℝ] ℂ}
    (hΛ : IsMotionSum E.lower E.upper φ w Λ) (hw : ∀ j, E.w j ∉ φ.source) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {m : ℕ} (hm : 0 < m) (ι κ : Fin m ↪ Fin E.d) :
    ∃ V ∈ 𝓝 (0 : Parameters E.lower E.upper), ∀ᶠ c in residual (Parameters E.lower E.upper),
      c ∈ V → ∀ h : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface, IsOrientationPreservingOn h univ →
        (⇑h = shift φ fun z => Λ z c) → (∀ q ∈ Manifold3.circleSet E.upper, h q = q) →
        HasGoodDiscs p ((fun i => h ∘ E.lower i) ∘ ι) ((fun i => h ∘ E.upper i) ∘ κ) E.w := by
  have ha := E.isCurveFamily_lower
  have hb := E.isCurveFamily_upper
  let B := subdiagram E hk hm ι κ
  obtain ⟨A⟩ := Based.nonempty_analyticData B
  have hDa : ∀ i, B.lower i ∈ range E.lower := fun i => mem_range_self (ι i)
  have hDb : ∀ i, B.upper i ∈ range E.upper := fun i => mem_range_self (κ i)
  obtain ⟨U, Θ, G, H⟩ := exists_isMovingFamily A hφ ha hb hDb hΛ
  refine ⟨U, H.isOpen.mem_nhds H.zero_mem, ?_⟩
  filter_upwards [H.eventually_isRegularDisc hΛ hφ ha hb hDa hDb hp hp',
    eventually_all.2 fun j => H.eventually_isCleanAt hΛ hφ ha hb hDa hDb (E.w j),
    eventually_all.2 fun j => H.eventually_mem_closure hΛ hφ ha hb hDa hDb (hw j) fun h =>
      E.w_notMem j (h.imp (iUnion_subset (fun i => subset_iUnion_of_subset (ι i) subset_rfl) ·)
        (iUnion_subset (fun i => subset_iUnion_of_subset (κ i) subset_rfl) ·))]
    with c hreg hclean hdense hc h hh hshift hfix x y ⟨u, hu, hhol⟩
  obtain ⟨A'⟩ := Based.nonempty_analyticData (B.pushforward h hh)
  have hindex' := A'.hasDiscIndex hp hp'
  let J' : A'.PathsOf := ⟨complexStructurePath _, A'.isPath_complexStructurePath⟩
  have hdisc := fun (x y : (B.pushforward h hh).Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace E.Surface m))
      (hu : Based.TR.IsDisc A' J' x y u) =>
    H.exists_isDisc_of_pushforward hc hshift
      (fun i t => hfix _ (mem_iUnion.2 ⟨κ i, mem_range_self t⟩)) (Based.GLUA.hasDiscCharts A p)
      (A.hasDiscIndex hp hp') hindex' hu
  have hreg' : ∀ (x y : (B.pushforward h hh).Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace E.Surface m)),
      Based.TR.IsDisc A' J' x y u → (∃ z z', u z ≠ u z') →
      IsRegularDisc p J'.1 (Based.TR.lowerTorus (B.pushforward h hh))
        (Based.TR.upperTorus (B.pushforward h hh)) x.1 y.1 u := fun x y u hu hne => by
    obtain ⟨x', y', v, hv, -, -, hval, hr, -⟩ := hdisc x y u hu
    refine hr (hreg hc x' y' v hv ?_)
    obtain ⟨z, z', h⟩ := hne
    exact ⟨z, z', fun h' => h (by rw [← hval, ← hval, h'])⟩
  obtain ⟨hx, hy⟩ := mem_inter_of_isWhitneyDisk hu
  have hud : Based.TR.IsDisc A' J' ⟨x, hx⟩ ⟨y, hy⟩ u := ⟨hu, hhol⟩
  refine ⟨fun hne => ⟨hreg' _ _ u hud hne, fun μ hμ => ?_⟩, fun hstrand j => ?_⟩
  · have h0 := Based.TR.regular_moduli (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (φ := Quot.mk _ ⟨u, hu⟩)
      (J := J') hp hp' hindex' (Based.TR.hasSmoothDiscs A' _ _) (fun v hv => hreg' _ _ v
        (Based.TR.mem_moduliSpace_iff_isDisc.1 hv.1).1 hv.2) ⟨u, hu, rfl, hμ⟩
    have h1 : u ∈ Based.TR.nonconstantDiscs J' ⟨x, hx⟩ ⟨y, hy⟩ (Quot.mk _ ⟨u, hu⟩) :=
      ⟨Based.TR.mem_moduliSpace_iff_isDisc.2 ⟨hud, rfl⟩, hne⟩
    have h2 : 0 < μ := not_le.1 fun h => eq_empty_iff_forall_notMem.1 (h0.1 h) u h1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h2.le
    obtain ⟨e, he⟩ := h0.2 n rfl ⟨u, h1⟩
    exact ⟨h2, n, rfl, exists_chart_of_mem_nhdsWithin
      (fun v hv => (Based.TR.mem_moduliSpace_iff_isDisc.1 hv.1).1) (fun v hv =>
        mem_nhdsWithin_iff_eventually.2 (Based.TR.eventually_mem_nonconstantDiscs hv)) he⟩
  · obtain ⟨x', y', v, hv, hx', hy', hval, -, hind⟩ := hdisc _ _ u hud
    replace hx' : x'.1 = x := hx'
    have hext : ∀ v q, Θ c (stripForm v q) = stripForm (((Θ c).toHomeomorph : C(_, _)).comp v) q :=
      fun v q => by
        symm
        exact MaslovTransport.diskExtension_comp _ v _
    have hvu : ((Θ c).toHomeomorph : C(_, _)).comp v = u := ContinuousMap.ext hval
    have hs : ∀ e ∈ points x'.1, ∃ q ∈ strip, e ∉ points (stripForm v q) := fun e he => by
      obtain ⟨q, hq, hqe⟩ := hstrand e (hx' ▸ he)
      refine ⟨q, hq, fun h' => hqe ?_⟩
      obtain ⟨i, t, hi⟩ := BP.mem_iUnion_of_mem_points x'.2.2 he
      have heb : e ∈ Manifold3.circleSet E.upper := mem_iUnion.2 ⟨κ i, t, hi⟩
      obtain ⟨s, -, hs⟩ := H.exists_eq_map c hc (stripForm v q)
      change e ∈ points (stripForm u q)
      rw [← hvu, ← hext, hs, points_map, Multiset.mem_map]
      refine ⟨e, h', ?_⟩
      by_cases hes : e ∈ φ.source
      · rw [shift, if_pos hes, hΛ.apply_eq_zero_of_mem hφ heb hes, zero_apply, mul_zero,
          add_zero, φ.left_inv hes]
      · exact if_neg hes
    refine ⟨fun hμ ζ₀ hζ₀ => ?_, closure_subtype.2 ?_⟩
    · have h1 := hclean j hc x' y' v hv (hind 1 hμ) hs ζ₀ hζ₀
      simpa only [hext, hvu] using h1
    · change u ∈ _
      rw [← hvu]
      refine map_mem_closure (ContinuousMap.continuous_postcomp _) (hdense j hc x' y' v hv hs)
        fun v' hv' => ⟨⟨_, H.isDisc_comp (A' := A') (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hc hshift
          (fun i t => hfix _ (mem_iUnion.2 ⟨κ i, mem_range_self t⟩)) hx' hy' hv'.1⟩,
            fun ζ hζ => ?_, rfl⟩
      simpa only [hext] using hv'.2 ζ hζ

/-- An orientation preserving diffeomorphism after another one preserves the orientation. -/
private theorem isOrientationPreservingOn_trans {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {f g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hf : IsOrientationPreservingOn f univ)
    (hg : IsOrientationPreservingOn g univ) : IsOrientationPreservingOn (f.trans g) univ :=
  fun q _ => by
  have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) q : ℂ →L[ℝ] ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f q) : ℂ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q : ℂ →L[ℝ] ℂ) :=
    mfderiv_comp q (g.mdifferentiable (by simp) (f q)) (f.mdifferentiable (by simp) q)
  have hdet : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
    LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)
  rw [h]
  exact lt_of_lt_of_eq (mul_pos (hg (f q) (mem_univ _)) (hf q (mem_univ q))) (hdet _ _).symm

/-- **Diagrams with regular discs.**  A pointed diagram with one basepoint is carried by a
diffeomorphism of the surface that fixes the crossings and the basepoint to a diagram such that
all discs for the complex structure that are not constant are regular, those of index one have
clean curves, and the others are limits of discs with clean curves. -/
theorem exists_pushforward_isRegularDisc (D : PointedDiagram) (hk : D.k = 1) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hf : IsOrientationPreservingOn f univ),
      (∀ q ∈ crossings D.lower D.upper, f q = q) ∧ (∀ m, f (D.w m) = D.w m) ∧
      ∀ (x y : SymmetricProductSpace D.Surface D.d)
        (u : holomorphicDiscs (fun i => f ∘ D.lower i) (fun i => f ∘ D.upper i) x y),
        ((∃ z z', u.1 z ≠ u.1 z') →
          IsRegularDisc (d := D.d) p (complexStructurePath (SymmetricProductSpace D.Surface D.d))
            (lowerTorus (D.pushforward f hf)) (upperTorus (D.pushforward f hf)) x y u) ∧
        ∀ m, (HasMaslovIndex SymmetricProductSpace.mk (fun i => range (f ∘ D.lower i))
            (fun i => range (f ∘ D.upper i)) x y u.1 1 →
          ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (D.w m) (fun ζ => stripForm u.1 (ζ.re, ζ.im)) ζ) ∧
          u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
            IsCleanAt (D.w m) (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ} := by
  obtain ⟨h₀, φ, hor₀, hcr₀, hw₀, hwφ, hφ⟩ := exists_isFlat_pushforward D
  let E := D.pushforward h₀ hor₀
  have ha : CurveFamily.IsCurveFamily E.lower := E.isCurveFamily_lower
  have hb : CurveFamily.IsCurveFamily E.upper := E.isCurveFamily_upper
  obtain ⟨w, Λ, hΛ⟩ := exists_isMotionSum
    (D := subdiagram E hk E.d_pos (.refl _) (.refl _)) hφ ha hb
  have hw : ∀ j, E.w j = D.w j := hw₀
  have hsub := fun t : Σ m : Fin D.d, (Fin (m + 1) ↪ Fin D.d) × (Fin (m + 1) ↪ Fin D.d) =>
    exists_nhds_eventually_hasGoodDiscs (E := E) hk hφ hΛ (fun j => (hw j).symm ▸ hwφ j) hp hp'
      t.1.1.succ_pos t.2.1 t.2.2
  choose V hV hdisc using hsub
  obtain ⟨c, ⟨hc, hcV⟩, hgood⟩ : ∃ c, (‖c‖ < 1 ∧ ∀ t, c ∈ V t) ∧ _ :=
    ((dense_of_mem_residual (eventually_all.2 hdisc)).inter_nhds_nonempty
      (((eventually_norm_sub_lt 0 one_pos).mono fun c hc => by rwa [sub_zero] at hc).and
        (eventually_all.2 hV))).imp fun _ h => ⟨h.2, h.1⟩
  obtain ⟨h₁, hshift, hor₁, hfix⟩ := hΛ.exists_diffeomorph hφ ha hb hc
  have hall : ∀ {m : ℕ} (_ : 0 < m) (ι κ : Fin m ↪ Fin D.d),
      HasGoodDiscs p ((fun i => h₁ ∘ E.lower i) ∘ ι) ((fun i => h₁ ∘ E.upper i) ∘ κ) E.w :=
    fun {m} hm ι κ => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    have hmd : m < D.d := by simpa using Fintype.card_le_of_embedding ι
    exact hgood ⟨⟨m, hmd⟩, ι, κ⟩ (hcV _) h₁ hor₁ hshift hfix
  let E' := E.pushforward h₁ hor₁
  have hw' : ∀ j, E'.w j = D.w j := fun j => (congrArg h₁ (hw₀ j)).trans (by
    rw [hshift]
    exact if_neg (hwφ j))
  refine ⟨h₀.trans h₁, isOrientationPreservingOn_trans hor₀ hor₁, fun q hq => ?_, hw',
    fun x y u => ⟨fun hne => ?_, fun j => ⟨fun hμ => ?_, ?_⟩⟩⟩
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq.2
    exact (congrArg h₁ (hcr₀ q hq)).trans (hfix q (mem_iUnion.2 ⟨i, t,
      (congrArg h₀ ht).trans (hcr₀ q hq)⟩))
  · exact ((hall D.d_pos (.refl _) (.refl _) x y u).1 hne).1
  · refine isCleanAt_of_subfamilies E'.isCurveFamily_lower E'.isCurveFamily_upper E'.crosses
      (hw' j ▸ E'.w_notMem j) (fun m ι κ x y u hu hhol hne μ hμ => ?_)
      (fun m ι κ x y u hu hhol hμ hs ζ hζ => ?_) u.2.1 u.2.2 hμ
    · obtain rfl | hm := m.eq_zero_or_pos
      · have : Subsingleton (SymmetricProductSpace D.Surface 0) := mk_surjective.subsingleton
        exact absurd hne fun ⟨z, z', h⟩ => h (Subsingleton.elim _ _)
      · exact (((hall hm ι κ x y ⟨u, hu, hhol⟩).1 hne).2 μ hμ).1
    · obtain rfl | hm := m.eq_zero_or_pos
      · intro q hq
        obtain ⟨r, hr⟩ := mk_surjective (stripForm u (ζ.re, ζ.im))
        change q ∈ points (stripForm u (ζ.re, ζ.im)) at hq
        rw [← hr] at hq
        exact (mem_points_mk.1 hq).elim fun k _ => k.elim0
      · exact hw j ▸ ((hall hm ι κ x y ⟨u, hu, hhol⟩).2 hs j).1 hμ ζ hζ
  · exact mem_closure_isCleanAt E'.isCurveFamily_lower E'.isCurveFamily_upper E'.crosses
      (hw' j ▸ E'.w_notMem j)
      (fun m hm ι κ x y u hne μ hμ => (((hall hm ι κ x y u).1 hne).2 μ hμ).2)
      (fun m hm ι κ x y u hs => hw j ▸ ((hall hm ι κ x y u).2 hs j).2) u

end FloerAnalysis.GenericCurves
