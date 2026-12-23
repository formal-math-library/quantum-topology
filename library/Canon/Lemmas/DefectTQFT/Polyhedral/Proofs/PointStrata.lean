/-
Compact spaces that are books away from finitely many cone points have triangulations.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BookGerm
import Canon.Lemmas.DefectTQFT.Polyhedral.BookSides
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.AllBooks
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Coning
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts

/-!
# Triangulating spaces with cone points

A compact space that is a book away from finitely many points, near which it is a cone on a
stratified sphere, is triangulated in such a way that the open stars of these points are balls with
affine radii.

## Main definition

* `TriangulationB.IsRadial T g`: near `g 0` the triangulation is a cone.

## Main result

* `CutOpen.exists_triangulation_of_cones`
-/

open Set Function Topology Filter Metric OrientedStratified OrientedStratified.Stratification
open AbstractSimplicialComplex

noncomputable section

namespace CutOpen

/-- Books without ends are triangulated. -/
theorem exists_triangulation_of_books_without_ends {n : ℕ} (hn : n ≤ 3) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {F : ℕ → Set X} (hF : Monotone F)
    (hFc : ∀ i, IsClosed (F i)) (h : ∀ x, IsBookAt ∅ F n x) :
    ∃ T : TriangulationB X, T.InStrata (disjointed F) := by
  have hempty : IsEmpty ↥(⋃ s ∈ (∅ : Set (Finset (Fin 0))), closedFace s) := by simp
  obtain ⟨T, -, hT⟩ := Canon.exists_triangulation_of_all_books hn hF hFc isClosed_empty h
    ⟨0, ∅, fun _ => False.elim, fun _ => False.elim, fun v => v.elim0, .empty⟩ fun _ => False.elim
  exact ⟨T, hT⟩

/-- A unit vector lies in the cone on a set of directions when it is one of them. -/
theorem coe_mem_coneSkeleton_succ {n : ℕ} {S : ℕ → Set (UnitSphere n)} {j : ℕ} {θ : UnitSphere n} :
    (θ : Euc (n + 1)) ∈ coneSkeleton S (j + 1) ↔ θ ∈ S j := by
  have h0 : (θ : Euc (n + 1)) ≠ 0 := ne_zero_of_mem_unit_sphere θ
  have h1 (h : (θ : Euc (n + 1)) ≠ 0) : direction (θ : Euc (n + 1)) h = θ := by
    ext1
    simp [direction]
  exact ⟨fun h => h1 h0 ▸ h h0, fun h _ => (h1 h0).symm ▸ h⟩

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X}
  {g : Fin m → Euc (n + 1) → X} {S : Fin m → ℕ → Set (UnitSphere n)}

/-- The ends of the complement `Y` of the balls: those of the space and the boundary spheres. -/
def endsOff (E : Set X) (g : Fin m → Euc (n + 1) → X) (Y : Set X) : Set Y :=
  {y | (y : X) ∈ E ∨ ∃ i, (y : X) ∈ g i '' sphere 0 1}

/-- Near the boundary sphere of a ball its complement is the product of the sphere and a half line,
hence a book if the sphere is one. -/
theorem isBookAt_sphere (hg : ∀ i, IsOpenEmbedding (g i)) (hgE : ∀ i y, g i y ∉ E)
    (hd : Pairwise fun i j => Disjoint (g i '' ball 0 3) (g j '' ball 0 3))
    (hgS : ∀ i j y, g i y ∈ F j ↔ y ∈ coneSkeleton (S i) j) {Y : Set X}
    (hY : Yᶜ = ⋃ i, g i '' ball 0 1) (i : Fin m) {θ : UnitSphere n} (hθ : IsBookAt ∅ (S i) n θ)
    (hy : g i θ ∈ Y) : IsBookAt (endsOff E g Y) (fun j => (↑) ⁻¹' F j) (n + 1) ⟨g i θ, hy⟩ := by
  let W : Set (UnitSphere n × (Ici 0 : Set ℝ)) := {p | p.2.1 < 1}
  have hW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let ψ (p : UnitSphere n × (Ici 0 : Set ℝ)) : Euc (n + 1) := Real.exp p.2.1 • (p.1 : Euc (n + 1))
  have hψ : IsEmbedding ψ := DefectTQFT.isOpenEmbedding_exp_smul.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion (subset_univ _)))
  have hnorm (p) : ‖ψ p‖ = Real.exp p.2.1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_eq_of_mem_sphere, mul_one]
  have h3 (p : W) : ψ p ∈ ball (0 : Euc (n + 1)) 3 := by
    rw [mem_ball_zero_iff, hnorm]
    exact (Real.exp_lt_exp.2 p.2).trans Real.exp_one_lt_three
  have hof {j : Fin m} {v : Euc (n + 1)} {p : W} (hv : v ∈ ball (0 : Euc (n + 1)) 3)
      (h : g j v = g i (ψ p)) : j = i ∧ v = ψ p := by
    rcases eq_or_ne j i with rfl | hji
    · exact ⟨rfl, (hg j).injective h⟩
    · exact absurd (mem_image_of_mem _ (h3 p))
        (disjoint_left.1 (hd hji) (h ▸ mem_image_of_mem _ hv))
  have hmem (p : W) : g i (ψ p) ∈ Y := by
    by_contra hn
    obtain ⟨j, v, hv, hvp⟩ := mem_iUnion.1 (hY.subset hn)
    obtain ⟨rfl, rfl⟩ := hof (ball_subset_ball (by norm_num) hv) hvp
    rw [mem_ball_zero_iff, hnorm] at hv
    exact hv.not_ge (Real.one_le_exp p.1.2.2)
  let κ (p : W) : Y := ⟨g i (ψ p), hmem p⟩
  have hκ : IsOpenEmbedding κ := by
    refine ⟨.of_comp (g := Subtype.val) (((hg i).continuous.comp (hψ.continuous.comp
      continuous_subtype_val)).subtype_mk _) continuous_subtype_val
        ((hg i).isEmbedding.comp (hψ.comp .subtypeVal)), ?_⟩
    have : range κ = (↑) ⁻¹' (g i '' ball 0 (Real.exp 1)) := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, mem_ball_zero_iff.2 ((hnorm _).trans_lt (Real.exp_lt_exp.2 p.2)), rfl⟩
      · rintro ⟨v, hv, hvy⟩
        have hv1 : 1 ≤ ‖v‖ := not_lt.1 fun h =>
          hY.superset (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 h, hvy⟩) y.2
        have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans_le hv1).ne'
        refine ⟨⟨(direction v hv0, ⟨Real.log ‖v‖, Real.log_nonneg hv1⟩), ?_⟩, Subtype.ext ?_⟩
        · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hv0)).2 (mem_ball_zero_iff.1 hv)
        · rw [← hvy]
          refine congrArg (g i) ?_
          simp [ψ, direction, smul_smul, Real.exp_log (norm_pos_iff.2 hv0), hv0]
    rw [this]
    exact ((hg i).isOpenMap _ isOpen_ball).preimage continuous_subtype_val
  have h0 : (θ, ⟨0, self_mem_Ici⟩) ∈ W := zero_lt_one (α := ℝ)
  have h1 : κ ⟨_, h0⟩ = ⟨g i θ, hy⟩ := Subtype.ext (congrArg (g i) (by simp [ψ]))
  rw [← h1]
  refine (hθ.prodHalf.comap (y := ⟨_, h0⟩) hW.isOpenEmbedding_subtypeVal).map hκ (fun p => ?_)
    fun j p => ?_
  · constructor
    · rintro (h | ⟨j, v, hv, hvp⟩)
      · exact (hgE _ _ h).elim
      · obtain ⟨rfl, rfl⟩ := hof (sphere_subset_ball (by norm_num) hv) hvp
        rw [mem_sphere_zero_iff_norm, hnorm, Real.exp_eq_one_iff] at hv
        exact hv
    · intro h
      exact Or.inr ⟨i, ψ p, mem_sphere_zero_iff_norm.2
        ((hnorm _).trans ((Real.exp_eq_one_iff _).2 h)), rfl⟩
  · refine (hgS i j _).trans ((smul_mem_coneSkeleton_iff (Real.exp_pos _) _ _).trans ?_)
    cases j with
    | zero => exact iff_of_false (ne_zero_of_mem_unit_sphere p.1.1) id
    | succ j => exact coe_mem_coneSkeleton_succ

/-- A triangulation is carried along a homeomorphism with its strata. -/
theorem _root_.TriangulationB.InStrata.trans_homeomorph {X Y σ : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : TriangulationB X} {S : σ → Set Y} (e : X ≃ₜ Y)
    (h : T.InStrata fun i => e ⁻¹' S i) :
    (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).InStrata S := fun s hs =>
  (h s hs).imp fun _ hi x hx => mem_of_eq_of_mem (e.apply_symm_apply x).symm (hi (e.symm x) hx)

/-- The boundary spheres of the balls are triangulated together with the ends. -/
theorem exists_triangulation_spheres [CompactSpace X] [T2Space X] (hn : n ≤ 3)
    (hE : IsClosed E) (hF : Monotone F) (hFc : ∀ i, IsClosed (F i))
    (hg : ∀ i, IsOpenEmbedding (g i)) (hgE : ∀ i y, g i y ∉ E)
    (hd : Pairwise fun i j => Disjoint (g i '' ball 0 3) (g j '' ball 0 3))
    (hgS : ∀ i j y, g i y ∈ F j ↔ y ∈ coneSkeleton (S i) j) (hS : ∀ i θ, IsBookAt ∅ (S i) n θ)
    {Y : Set X} (hY : Yᶜ = ⋃ i, g i '' ball 0 1) (TE : TriangulationB E)
    (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB (endsOff E g Y), (T.InStrata fun j => {y | (y.1 : X) ∈ disjointed F j}) ∧
      ∃ k : E → endsOff E g Y, (∀ x, (k x).1.1 = x) ∧ TriangulationB.Refines k T TE := by
  let q (p : Σ _ : Fin m, UnitSphere n) : X := g p.1 p.2
  have hq : Continuous q := continuous_sigma fun _ =>
    (hg _).continuous.comp continuous_subtype_val
  have hq0 (p) : q p ∉ F 0 := fun h => ne_zero_of_mem_unit_sphere p.2 ((hgS _ _ _).1 h)
  have hqS (j i θ) : q ⟨i, θ⟩ ∈ F (j + 1) ↔ θ ∈ S i j := (hgS _ _ _).trans coe_mem_coneSkeleton_succ
  have hmono : Monotone fun j => q ⁻¹' F (j + 1) := fun a b hab => preimage_mono (hF (by omega))
  have hqF (j) : disjointed (fun j => q ⁻¹' F (j + 1)) j ⊆ q ⁻¹' disjointed F (j + 1) :=
    fun p hp => (hF.disjointed_succ (not_isMax j)).ge <| by
      cases j with
      | zero => exact ⟨disjointed_subset (fun j => q ⁻¹' F (j + 1)) _ hp, hq0 p⟩
      | succ j => exact (hmono.disjointed_succ (not_isMax j)).le hp
  obtain ⟨TZ, hTZ⟩ := exists_triangulation_of_books_without_ends hn (X := Σ _ : Fin m, UnitSphere n)
    (F := fun j => q ⁻¹' F (j + 1)) hmono (fun j => (hFc _).preimage hq) (by
      rintro ⟨i, θ⟩
      exact (hS i θ).map (f := fun θ => (⟨i, θ⟩ : Σ _ : Fin m, UnitSphere n)) .sigmaMk
        (fun _ => Iff.rfl) fun j θ => hqS j i θ)
  -- the ends and the spheres are disjoint
  have hoff {i j : Fin m} {x y : Euc (n + 1)} (hx : x ∈ ball (0 : Euc (n + 1)) 3)
      (hy : y ∈ ball (0 : Euc (n + 1)) 3) (h : g i x = g j y) : i = j := by
    by_contra hij
    exact disjoint_left.1 (hd hij) (mem_image_of_mem _ hx) (h ▸ mem_image_of_mem _ hy)
  have hs3 (θ : UnitSphere n) : (θ : Euc (n + 1)) ∈ ball (0 : Euc (n + 1)) 3 :=
    sphere_subset_ball (by norm_num) θ.2
  have hqY (p) : q p ∈ Y := by
    by_contra hp
    obtain ⟨i, v, hv, hvp⟩ := mem_iUnion.1 (hY.subset hp)
    obtain rfl := hoff (ball_subset_ball (by norm_num) hv) (hs3 _) hvp
    rw [(hg p.1).injective hvp, mem_ball_zero_iff, norm_eq_of_mem_sphere] at hv
    exact lt_irrefl _ hv
  have hEY {x : X} (hx : x ∈ E) : x ∈ Y := by
    by_contra hxY
    obtain ⟨i, v, -, rfl⟩ := mem_iUnion.1 (hY.subset hxY)
    exact hgE _ _ hx
  let Φ : E ⊕ (Σ _ : Fin m, UnitSphere n) → endsOff E g Y :=
    Sum.elim (fun x => ⟨⟨x, hEY x.2⟩, Or.inl x.2⟩)
      fun p => ⟨⟨q p, hqY p⟩, Or.inr ⟨p.1, p.2, p.2.2, rfl⟩⟩
  have hΦ : Continuous Φ := continuous_sum_dom.2
    ⟨(continuous_subtype_val.subtype_mk _).subtype_mk _, (hq.subtype_mk _).subtype_mk _⟩
  have hΦb : Bijective Φ := by
    constructor
    · rintro (x | ⟨i, θ⟩) (y | ⟨j, φ⟩) h <;> have h := congrArg (fun z => (z.1 : X)) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hgE _ _ (h ▸ x.2)).elim
      · exact (hgE _ _ (h ▸ y.2)).elim
      · obtain rfl := hoff (hs3 θ) (hs3 φ) h
        obtain rfl : θ = φ := Subtype.ext ((hg i).injective h)
        rfl
    · rintro ⟨y, hy | ⟨i, v, hv, hvy⟩⟩
      exacts [⟨Sum.inl ⟨y, hy⟩, rfl⟩, ⟨Sum.inr ⟨i, v, hv⟩, Subtype.ext (Subtype.ext hvy)⟩]
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE.isCompact
  let e : E ⊕ (Σ _ : Fin m, UnitSphere n) ≃ₜ endsOff E g Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦ
  refine ⟨_, .trans_homeomorph e (.sum hTE fun s hs => ?_), fun x => Φ (Sum.inl x), fun x => rfl,
    (TriangulationB.refines_inl (T₂ := TZ)).trans_homeomorph (e' := .refl _) e⟩
  obtain ⟨j, hj⟩ := hTZ s hs
  exact ⟨j + 1, fun p hp => hqF j (hj p hp)⟩

/-- Away from the balls nothing changes. -/
theorem isBookAt_of_notMem [T2Space X] (hg : ∀ i, IsOpenEmbedding (g i)) {Y : Set X}
    (hY : Yᶜ = ⋃ i, g i '' ball 0 1) {y : Y} (hy : ∀ i, (y : X) ∉ g i '' sphere 0 1)
    (h : IsBookAt E F (n + 1) (y : X)) :
    IsBookAt (endsOff E g Y) (fun j => (↑) ⁻¹' F j) (n + 1) y := by
  let U : Set X := (⋃ i, g i '' closedBall 0 1)ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (hg i).continuous).isClosed).isOpen_compl
  have hUY : U ⊆ Y := compl_subset_comm.1 (hY.trans_subset
    (iUnion_mono fun i => image_mono ball_subset_closedBall))
  have hyU : (y : X) ∈ U := fun hn => by
    obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 hn
    rcases (mem_closedBall_zero_iff.1 hv).eq_or_lt with hv | hv
    · exact hy i ⟨v, mem_sphere_zero_iff_norm.2 hv, hvy⟩
    · exact hY.superset (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 hv, hvy⟩) y.2
  refine (h.comap (g := ((↑) : U → X)) (y := ⟨y, hyU⟩) hU.isOpenEmbedding_subtypeVal).map
    (f := inclusion hUY) ⟨.inclusion hUY, ?_⟩ (fun x => ?_) fun j x => Iff.rfl
  · rw [range_inclusion]
    exact hU.preimage continuous_subtype_val
  · exact or_iff_left fun ⟨i, v, hv, hvx⟩ =>
      x.2 (mem_iUnion.2 ⟨i, v, sphere_subset_closedBall hv, hvx⟩)

omit [TopologicalSpace X] in
/-- Strata of a part of the space. -/
theorem disjointed_preimage {Y : Type*} (hF : Monotone F) (q : Y → X) (j : ℕ) :
    disjointed (fun j => q ⁻¹' F j) j = q ⁻¹' disjointed F j := by
  cases j with
  | zero => rw [disjointed_zero, disjointed_zero]
  | succ j =>
    exact (Monotone.disjointed_succ (fun a b hab => preimage_mono (hF hab)) (not_isMax j)).trans
      (congrArg (q ⁻¹' ·) (hF.disjointed_succ (not_isMax j))).symm

/-- The chart `g` shows that `T` is a cone near `g 0`: the unit ball is the open star of a vertex,
and the coordinates are affine along its radii. -/
def _root_.TriangulationB.IsRadial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : TriangulationB X) (g : V → X) : Prop :=
  ∃ c, (∀ x, (T.toHomeomorph.symm x).1 c ≠ 0 ↔ x ∈ g '' ball 0 1) ∧
    ∀ v, ‖v‖ ≤ 1 → (T.toHomeomorph.symm (g v)).1 =
      ‖v‖ • (T.toHomeomorph.symm (g (‖v‖⁻¹ • v))).1 + (1 - ‖v‖) • Pi.single c 1

/-- Spaces with cone points have triangulations that are cones on the boundaries of given disjoint
balls around them. -/
theorem exists_triangulation_of_balls [CompactSpace X] [T2Space X] (hn : n ≤ 2)
    (hE : IsClosed E) (hF : Monotone F) (hFc : ∀ i, IsClosed (F i))
    (hg : ∀ i, IsOpenEmbedding (g i)) (hgE : ∀ i y, g i y ∉ E)
    (hd : Pairwise fun i j => Disjoint (g i '' ball 0 3) (g j '' ball 0 3))
    (hgS : ∀ i j y, g i y ∈ F j ↔ y ∈ coneSkeleton (S i) j) (hS : ∀ i θ, IsBookAt ∅ (S i) n θ)
    (hx : ∀ x, (∀ i, x ≠ g i 0) → IsBookAt E F (n + 1) x) (TE : TriangulationB E)
    (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB X, TriangulationB.Refines Subtype.val T TE ∧ T.InStrata (disjointed F) ∧
      ∀ i, T.IsRadial (g i) := by
  set Y : Set X := (⋃ i, g i '' ball 0 1)ᶜ with hYdef
  have hY : Yᶜ = ⋃ i, g i '' ball 0 1 := compl_compl _
  have hYc : IsClosed Y := (isOpen_iUnion fun i => (hg i).isOpenMap _ isOpen_ball).isClosed_compl
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  obtain ⟨TE', hTE', k, hk, hTk⟩ :=
    exists_triangulation_spheres (hn.trans (Nat.le_succ 2)) hE hF hFc hg hgE hd hgS hS hY TE hTE
  have hsphere (i) : IsClosed (g i '' sphere 0 1) :=
    ((isCompact_sphere _ _).image (hg i).continuous).isClosed
  have hends : IsClosed (endsOff E g Y) := by
    have : endsOff E g Y = (↑) ⁻¹' (E ∪ ⋃ i, g i '' sphere 0 1) := by
      ext y
      simp [endsOff]
    exact this ▸ (hE.union (isClosed_iUnion_of_finite hsphere)).preimage continuous_subtype_val
  have hd1 : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1) :=
    fun i j hij => (hd hij).mono (image_mono (closedBall_subset_ball (by norm_num)))
      (image_mono (closedBall_subset_ball (by norm_num)))
  have hSY (i) (x : Euc (n + 1)) (hx : ‖x‖ = 1) : g i x ∈ Y := by
    by_contra hxY
    obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 (hY.subset hxY)
    rcases eq_or_ne j i with rfl | hji
    · rw [(hg j).injective hvx, mem_ball_zero_iff, hx] at hv
      exact lt_irrefl _ hv
    · exact disjoint_left.1 (hd1 hji) (mem_image_of_mem _ (ball_subset_closedBall hv))
        (hvx ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx.le))
  obtain ⟨T₀, hT₀, hT₀S⟩ := Canon.exists_triangulation_of_all_books (X := Y) (Nat.succ_le_succ hn)
    (F := fun j => (↑) ⁻¹' F j) (fun a b hab => preimage_mono (hF hab))
    (fun j => (hFc j).preimage continuous_subtype_val) hends
    (fun y => by
      by_cases hy : ∃ i, (y : X) ∈ g i '' sphere 0 1
      · obtain ⟨i, v, hv, hvy⟩ := hy
        have := isBookAt_sphere hg hgE hd hgS hY i (hS i ⟨v, hv⟩) (hvy ▸ y.2)
        rwa [show (⟨g i v, hvy ▸ y.2⟩ : Y) = y from Subtype.ext hvy] at this
      · push Not at hy
        refine isBookAt_of_notMem hg hY hy (hx _ fun i hi => ?_)
        exact hY.superset (mem_iUnion.2 ⟨i, 0, mem_ball_self zero_lt_one, hi.symm⟩) y.2) TE'
    fun s hs => (hTE' s hs).imp fun j hj x hx => (disjointed_preimage hF _ j).ge (hj x hx)
  have hsub (i) (x y : Y) (hxy : ∀ v, (T₀.toHomeomorph.symm x).1 v = 0 →
      (T₀.toHomeomorph.symm y).1 v = 0) (hx : x.1 ∈ g i '' sphere 0 1) :
      y.1 ∈ g i '' sphere 0 1 := by
    refine T₀.mem_of_isClosed ((hsphere i).preimage continuous_subtype_val)
      (fun s hs x hx hxs y hys => ?_) hxy hx
    let B : Set X := E ∪ ⋃ j : {j // j ≠ i}, g j '' sphere 0 1
    have hB : IsClosed B := hE.union (isClosed_iUnion_of_finite fun j => hsphere j)
    have hdis : Disjoint (g i '' sphere 0 1) B := by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ (h | h)
      · exact hgE _ _ h
      · obtain ⟨⟨j, hj⟩, h⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hd1 hj) (image_mono sphere_subset_closedBall h)
          (mem_image_of_mem _ (sphere_subset_closedBall hv))
    have hO : {x | (T₀.toHomeomorph.symm x).1 ∈ openSimplex s} ⊆
        (↑) ⁻¹' (g i '' sphere 0 1) ∪ (↑) ⁻¹' B := by
      obtain ⟨w, hw⟩ := hT₀
      rcases hw s hs with h | ⟨s', -, h⟩
      · exact (h x hxs ⟨⟨x, Or.inr ⟨i, hx⟩⟩, rfl⟩).elim
      · intro z hz
        obtain ⟨⟨z, h | ⟨j, h⟩⟩, rfl, -⟩ := h z hz
        · exact Or.inr (Or.inl h)
        · by_cases hji : j = i
          exacts [Or.inl (hji ▸ h), Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, h⟩))]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (T₀.isPreconnected_openSimplex hs) _ _
      ((hsphere i).preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hO (by
        rw [← preimage_inter, hdis.inter_eq, preimage_empty, inter_empty]) with h | h
    · exact h hys
    · exact (disjoint_left.1 hdis hx (h hxs)).elim
  obtain ⟨T, e, c, hT⟩ := TriangulationB.exists_isConing hg hd1 hY T₀ hsub
  have hcone (i) (x : Euc (n + 1)) {a : ℝ} (ha : 0 < a) (j) (h : g i (a • x) ∈ disjointed F j) :
      g i x ∈ disjointed F j := by
    have hF' (j) : g i (a • x) ∈ F j ↔ g i x ∈ F j :=
      (hgS i j _).trans ((smul_mem_coneSkeleton_iff ha j x).trans (hgS i j x).symm)
    cases j with
    | zero => exact (disjointed_zero F).ge ((hF' 0).1 ((disjointed_zero F).le h))
    | succ j =>
      obtain ⟨h1, h2⟩ := (hF.disjointed_succ (not_isMax j)).le h
      exact (hF.disjointed_succ (not_isMax j)).ge ⟨(hF' _).1 h1, fun h => h2 ((hF' _).2 h)⟩
  refine ⟨T, ?_, hT.inStrata hSY hY (fun s hs => (hT₀S s hs).imp fun j hj x hx =>
      (disjointed_preimage hF _ j).le (hj x hx))
    (fun i => ⟨0, (disjointed_zero F).ge ((hgS i 0 0).2 rfl)⟩)
    fun i j v hv0 _ h => hcone i v (inv_pos.2 (norm_pos_iff.2 hv0)) j h, fun i => ⟨c i, fun x => ?_,
    fun v hv => hT.symm_ball i hv⟩⟩
  · have := ((hT.refines hSY hY).trans hT₀ Subtype.val_injective).trans hTk
      (Subtype.val_injective.comp Subtype.val_injective)
    rwa [show ((Subtype.val ∘ Subtype.val) ∘ k : E → X) = Subtype.val from funext hk] at this
  · constructor
    · intro h
      have hxY : x ∉ Y := fun hxY => h ((hT.mem_iff hSY hY x).1 hxY i)
      obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 (hY.subset hxY)
      rw [hT.symm_ball_centre hSY j i (mem_ball_zero_iff.1 hv).le] at h
      obtain rfl : i = j := by_contra fun hij => h (Pi.single_eq_of_ne hij _)
      exact mem_image_of_mem _ hv
    · rintro ⟨v, hv, rfl⟩
      have hv := mem_ball_zero_iff.1 hv
      rw [hT.symm_ball_centre hSY i i hv.le, Pi.single_eq_same]
      exact (sub_pos.2 hv).ne'

/-- **Triangulating spaces with cone points.**  A compact space that is a book away from finitely
many points, near which it is a cone on a stratified sphere, is triangulated by cones near them. -/
theorem exists_triangulation_of_cones [CompactSpace X] [T2Space X] (hn : n ≤ 2)
    (hE : IsClosed E) (hF : Monotone F) (hFc : ∀ i, IsClosed (F i))
    {f : Fin m → Euc (n + 1) → X} (hf : ∀ i, IsOpenEmbedding (f i)) (hfE : ∀ i y, f i y ∉ E)
    (h0 : Injective fun i => f i 0) (hfS : ∀ i j y, f i y ∈ F j ↔ y ∈ coneSkeleton (S i) j)
    (hS : ∀ i θ, IsBookAt ∅ (S i) n θ) (hx : ∀ x, (∀ i, x ≠ f i 0) → IsBookAt E F (n + 1) x)
    (TE : TriangulationB E) (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB X, TriangulationB.Refines Subtype.val T TE ∧ T.InStrata (disjointed F) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ T.IsRadial fun v => f i (r • v) := by
  obtain ⟨U, hU, hUd⟩ := (finite_range fun i => f i 0).t2_separation
  have hev : ∀ᶠ v in 𝓝 (0 : Euc (n + 1)), ∀ i, f i v ∈ U (f i 0) := eventually_all.2 fun i =>
    (hf i).continuous.continuousAt.eventually_mem ((hU _).2.mem_nhds (hU _).1)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hr : 0 < ε / 3 := by positivity
  have hsub (i) : (fun v => f i ((ε / 3) • v)) '' ball 0 3 ⊆ U (f i 0) := by
    rintro _ ⟨v, hv, rfl⟩
    refine hball _ (mem_ball_zero_iff.2 ?_) i
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    linarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hr]
  obtain ⟨T, hT, hTF, hTg⟩ := exists_triangulation_of_balls (g := fun i v => f i ((ε / 3) • v))
    hn hE hF hFc (fun i => (hf i).comp (Homeomorph.smulOfNeZero _ hr.ne').isOpenEmbedding)
    (fun i y => hfE i _) (fun i j hij => (hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (h0.ne hij)).mono (hsub i) (hsub j))
    (fun i j y => (hfS i j _).trans (smul_mem_coneSkeleton_iff hr j y)) hS
    (fun x h => hx x fun i hi => h i (by rw [hi, smul_zero])) TE hTE
  exact ⟨T, hT, hTF, fun i => ⟨_, hr, hTg i⟩⟩

end CutOpen
