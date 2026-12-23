/-
Sets covered by surfaces, and maps made of smooth pieces.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Sets covered by surfaces

A set is covered by surfaces if it lies in countably many images of smooth maps of open sets of the
plane.  A map has smooth pieces on a set if each of its values there is the value of one of
countably many smooth maps of open sets; this is kept by composition and by taking maxima and
minima, and such a map takes a parametrised surface to a covered set.

## Main definitions

* `DiscEmbedding.IsSurfaceCovered`: covered by countably many smooth surfaces.
* `DiscEmbedding.HasSmoothPieces`: a map selected from countably many smooth ones.

## Main results

* `DiscEmbedding.IsSurfaceCovered.of_image`: along a local diffeomorphism.
* `DiscEmbedding.HasSmoothPieces.comp`: composition.
* `DiscEmbedding.HasSmoothPieces.isSurfaceCovered_image`: surfaces go to covered sets.
-/

open Set Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {T : Set M}

variable (J) in
/-- A set is covered by surfaces if it lies in countably many smooth images of open sets of the
plane. -/
def IsSurfaceCovered (T : Set M) : Prop :=
  ∃ S : Set ((ℂ → M) × Set ℂ), S.Countable ∧
    (∀ p ∈ S, IsOpen p.2 ∧ ContMDiffOn 𝓘(ℝ, ℂ) J ∞ p.1 p.2) ∧ T ⊆ ⋃ p ∈ S, p.1 '' p.2

/-- The surfaces of a covered set, as a countable family. -/
theorem IsSurfaceCovered.exists_family (h : IsSurfaceCovered J T) :
    ∃ S : Set ((ℂ → M) × Set ℂ), Countable S ∧ (∀ p : S, IsOpen p.1.2) ∧
      (∀ p : S, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ p.1.1 p.1.2) ∧ T ⊆ ⋃ p : S, p.1.1 '' p.1.2 := by
  obtain ⟨S, hS, hp, hT⟩ := h
  exact ⟨S, hS.to_subtype, fun p => (hp p p.2).1, fun p => (hp p p.2).2,
    hT.trans_eq (biUnion_eq_iUnion _ _)⟩

theorem IsSurfaceCovered.mono {T' : Set M} (h : IsSurfaceCovered J T) (hT : T' ⊆ T) :
    IsSurfaceCovered J T' := by
  obtain ⟨S, hS, hp, hsub⟩ := h
  exact ⟨S, hS, hp, hT.trans hsub⟩

theorem IsSurfaceCovered.iUnion {ι : Sort*} [Countable ι] {T : ι → Set M}
    (h : ∀ i, IsSurfaceCovered J (T i)) : IsSurfaceCovered J (⋃ i, T i) := by
  choose S hS hp hsub using h
  refine ⟨⋃ i, S i, countable_iUnion hS, fun p hpS => ?_, iUnion_subset fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hpS
    exact hp i p hi
  · exact (hsub i).trans (biUnion_subset_biUnion_left (subset_iUnion S i))

theorem IsSurfaceCovered.union {T' : Set M} (h : IsSurfaceCovered J T)
    (h' : IsSurfaceCovered J T') : IsSurfaceCovered J (T ∪ T') := by
  rw [union_eq_iUnion]
  exact .iUnion fun b => by cases b; exacts [h', h]

/-- A compact set is covered by surfaces if its image under a local diffeomorphism is. -/
theorem IsSurfaceCovered.of_image {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ EN H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : N → M}
    (hf : IsLocalDiffeomorph J' J ∞ f) {K : Set N} (hK : IsCompact K)
    (h : IsSurfaceCovered J (f '' K)) : IsSurfaceCovered J' K := by
  obtain ⟨S, hS, hp, hsub⟩ := h
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => (hf x).localInverse.target)
    (fun x => (hf x).localInverse.open_target)
    fun x _ => mem_iUnion.2 ⟨x, (hf x).localInverse_mem_target⟩
  refine ⟨(fun q : N × (ℂ → M) × Set ℂ => ((hf q.1).localInverse ∘ q.2.1,
    q.2.2 ∩ q.2.1 ⁻¹' (hf q.1).localInverse.source)) '' ((t : Set N) ×ˢ S),
    (t.countable_toSet.prod hS).image _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨⟨x, p⟩, ⟨-, hpS⟩, rfl⟩
    exact ⟨(hp p hpS).2.continuousOn.isOpen_inter_preimage (hp p hpS).1
      (hf x).localInverse_open_source, (hf x).localInverse.contMDiffOn.comp
        ((hp p hpS).2.mono inter_subset_left) fun z hz => hz.2⟩
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    obtain ⟨p, hpS, z, hz, hzy⟩ := mem_iUnion₂.1 (hsub (mem_image_of_mem f hy))
    obtain ⟨w, hw, hwy⟩ : ∃ w ∈ (hf x).localInverse.source, (hf x).localInverse w = y :=
      ⟨_, (hf x).localInverse.symm.map_source hyx,
        (hf x).localInverse.right_inv hyx⟩
    have hfy : f y = w := by rw [← hwy]; exact (hf x).localInverse_right_inv hw
    refine mem_iUnion₂.2 ⟨_, mem_image_of_mem _ (show (x, p) ∈ (t : Set N) ×ˢ S from ⟨hxt, hpS⟩),
      z, ⟨hz, ?_⟩, ?_⟩
    · show p.1 z ∈ (hf x).localInverse.source
      rwa [hzy, hfy]
    · show (hf x).localInverse (p.1 z) = y
      rw [hzy, hfy, hwy]

/-! ### Smooth pieces -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → M} {D D' : Set V}

variable (J) in
/-- A map has smooth pieces on `D` if each value there is that of one of countably many smooth
maps of open sets. -/
def HasSmoothPieces (f : V → M) (D : Set V) : Prop :=
  ∃ S : Set ((V → M) × Set V), S.Countable ∧
    (∀ p ∈ S, IsOpen p.2 ∧ ContMDiffOn 𝓘(ℝ, V) J ∞ p.1 p.2) ∧
      ∀ x ∈ D, ∃ p ∈ S, x ∈ p.2 ∧ p.1 x = f x

theorem HasSmoothPieces.of_contMDiffOn {O : Set V} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, V) J ∞ f O) (hD : D ⊆ O) : HasSmoothPieces J f D :=
  ⟨{(f, O)}, countable_singleton _, by rintro _ rfl; exact ⟨hO, hf⟩,
    fun _ hx => ⟨_, rfl, hD hx, rfl⟩⟩

/-- A map whose values are values of two maps with smooth pieces has smooth pieces. -/
theorem HasSmoothPieces.of_or {g' : V → M} (hg : HasSmoothPieces J g D)
    (hg' : HasSmoothPieces J g' D) (h : ∀ x ∈ D, f x = g x ∨ f x = g' x) :
    HasSmoothPieces J f D := by
  obtain ⟨S, hS, hp, hx⟩ := hg
  obtain ⟨S', hS', hp', hx'⟩ := hg'
  refine ⟨S ∪ S', hS.union hS', fun p hpS => hpS.elim (hp p) (hp' p), fun x hxD => ?_⟩
  rcases h x hxD with he | he
  · obtain ⟨p, hpS, hxp, hpx⟩ := hx x hxD
    exact ⟨p, Or.inl hpS, hxp, hpx.trans he.symm⟩
  · obtain ⟨p, hpS, hxp, hpx⟩ := hx' x hxD
    exact ⟨p, Or.inr hpS, hxp, hpx.trans he.symm⟩

/-- **Composition** keeps smooth pieces. -/
theorem HasSmoothPieces.comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : W → M}
    {E : Set W} (hφ : HasSmoothPieces J φ E) {a : V → W}
    (ha : HasSmoothPieces 𝓘(ℝ, W) a D) (hm : MapsTo a D E) :
    HasSmoothPieces J (fun x => φ (a x)) D := by
  obtain ⟨S, hS, hp, hx⟩ := hφ
  obtain ⟨S', hS', hp', hx'⟩ := ha
  refine ⟨(fun q : ((V → W) × Set V) × (W → M) × Set W =>
    (q.2.1 ∘ q.1.1, q.1.2 ∩ q.1.1 ⁻¹' q.2.2)) '' (S' ×ˢ S), (hS'.prod hS).image _, ?_,
    fun x hxD => ?_⟩
  · rintro _ ⟨⟨p', p⟩, ⟨hp'S, hpS⟩, rfl⟩
    exact ⟨(hp' p' hp'S).2.continuousOn.isOpen_inter_preimage (hp' p' hp'S).1 (hp p hpS).1,
      (hp p hpS).2.comp ((hp' p' hp'S).2.mono inter_subset_left) fun y hy => hy.2⟩
  · obtain ⟨p', hp'S, hxp', hpx'⟩ := hx' x hxD
    obtain ⟨p, hpS, hxp, hpx⟩ := hx (a x) (hm hxD)
    refine ⟨_, mem_image_of_mem _ (show (p', p) ∈ S' ×ˢ S from ⟨hp'S, hpS⟩), ⟨hxp', ?_⟩, ?_⟩
    · show p'.1 x ∈ p.2
      rwa [hpx']
    · show p.1 (p'.1 x) = φ (a x)
      rw [hpx', hpx]

section Algebra

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem HasSmoothPieces.of_contDiff {a : V → X} (ha : ContDiff ℝ ∞ a) (D : Set V) :
    HasSmoothPieces 𝓘(ℝ, X) a D :=
  .of_contMDiffOn isOpen_univ ha.contMDiff.contMDiffOn (subset_univ _)

theorem HasSmoothPieces.of_contDiffOn {a : V → X} {O : Set V} (hO : IsOpen O)
    (ha : ContDiffOn ℝ ∞ a O) (hD : D ⊆ O) : HasSmoothPieces 𝓘(ℝ, X) a D :=
  .of_contMDiffOn hO ha.contMDiffOn hD

theorem HasSmoothPieces.prodMk {a : V → X} {b : V → Y} (ha : HasSmoothPieces 𝓘(ℝ, X) a D)
    (hb : HasSmoothPieces 𝓘(ℝ, Y) b D) :
    HasSmoothPieces 𝓘(ℝ, X × Y) (fun x => (a x, b x)) D := by
  obtain ⟨S, hS, hp, hx⟩ := ha
  obtain ⟨S', hS', hp', hx'⟩ := hb
  refine ⟨(fun q : ((V → X) × Set V) × (V → Y) × Set V =>
    (fun x => (q.1.1 x, q.2.1 x), q.1.2 ∩ q.2.2)) '' (S ×ˢ S'), (hS.prod hS').image _, ?_,
    fun x hxD => ?_⟩
  · rintro _ ⟨⟨p, p'⟩, ⟨hpS, hp'S⟩, rfl⟩
    exact ⟨(hp p hpS).1.inter (hp' p' hp'S).1,
      (((hp p hpS).2.contDiffOn).mono inter_subset_left).prodMk
        (((hp' p' hp'S).2.contDiffOn).mono inter_subset_right) |>.contMDiffOn⟩
  · obtain ⟨p, hpS, hxp, hpx⟩ := hx x hxD
    obtain ⟨p', hp'S, hxp', hpx'⟩ := hx' x hxD
    exact ⟨_, mem_image_of_mem _ (show (p, p') ∈ S ×ˢ S' from ⟨hpS, hp'S⟩), ⟨hxp, hxp'⟩,
      Prod.ext hpx hpx'⟩

/-- Smooth maps after maps with smooth pieces. -/
theorem HasSmoothPieces.contDiff_comp {a : V → X} (ha : HasSmoothPieces 𝓘(ℝ, X) a D) {φ : X → Y}
    (hφ : ContDiff ℝ ∞ φ) : HasSmoothPieces 𝓘(ℝ, Y) (fun x => φ (a x)) D :=
  (HasSmoothPieces.of_contDiff hφ univ).comp ha (mapsTo_univ _ _)

theorem HasSmoothPieces.sum {κ : Type*} (s : Finset κ) {a : κ → V → X}
    (ha : ∀ i ∈ s, HasSmoothPieces 𝓘(ℝ, X) (a i) D) :
    HasSmoothPieces 𝓘(ℝ, X) (fun x => ∑ i ∈ s, a i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSmoothPieces.of_contDiff (contDiff_const (c := (0 : X))) D
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((ha i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))).contDiff_comp
        (contDiff_fst.add contDiff_snd)

theorem HasSmoothPieces.max {a b : V → ℝ} (ha : HasSmoothPieces 𝓘(ℝ, ℝ) a D)
    (hb : HasSmoothPieces 𝓘(ℝ, ℝ) b D) :
    HasSmoothPieces 𝓘(ℝ, ℝ) (fun x => max (a x) (b x)) D :=
  .of_or ha hb fun _ _ => max_choice _ _

theorem HasSmoothPieces.min {a b : V → ℝ} (ha : HasSmoothPieces 𝓘(ℝ, ℝ) a D)
    (hb : HasSmoothPieces 𝓘(ℝ, ℝ) b D) :
    HasSmoothPieces 𝓘(ℝ, ℝ) (fun x => min (a x) (b x)) D :=
  .of_or ha hb fun _ _ => min_choice _ _

/-- The norm of an inner product space has smooth pieces. -/
theorem hasSmoothPieces_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    HasSmoothPieces 𝓘(ℝ, ℝ) (fun x : F => ‖x‖) univ := by
  refine ⟨{(fun x => ‖x‖, {0}ᶜ), (fun _ => 0, univ)}, (countable_singleton _).insert _, ?_,
    fun x _ => ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨isOpen_compl_singleton,
        ContDiffOn.contMDiffOn fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt⟩
    · exact ⟨isOpen_univ, contMDiffOn_const⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨_, Or.inr rfl, mem_univ _, norm_zero.symm⟩
    · exact ⟨_, Or.inl rfl, hx, rfl⟩

theorem HasSmoothPieces.norm {a : V → ℂ} (ha : HasSmoothPieces 𝓘(ℝ, ℂ) a D) :
    HasSmoothPieces 𝓘(ℝ, ℝ) (fun x => ‖a x‖) D :=
  hasSmoothPieces_norm.comp ha (mapsTo_univ _ _)

end Algebra

/-- **A map with smooth pieces takes a surface to a covered set.** -/
theorem HasSmoothPieces.isSurfaceCovered_image (hf : HasSmoothPieces J f D) {γ : ℂ → V}
    (hγ : ContDiff ℝ ∞ γ) : IsSurfaceCovered J (f '' (range γ ∩ D)) := by
  obtain ⟨S, hS, hp, hx⟩ := hf
  refine ⟨(fun p => (p.1 ∘ γ, γ ⁻¹' p.2)) '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨p, hpS, rfl⟩
    exact ⟨(hp p hpS).1.preimage hγ.continuous,
      (hp p hpS).2.comp hγ.contMDiff.contMDiffOn fun _ h => h⟩
  · rintro _ ⟨_, ⟨⟨z, rfl⟩, hzD⟩, rfl⟩
    obtain ⟨p, hpS, hzp, hpz⟩ := hx _ hzD
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hpS, z, hzp, hpz⟩

/-- The four sides of a square. -/
def squareSide (r : ℝ) (b : Bool × Bool) (t : ℝ) : ℂ :=
  torusPoint b.1 t (if b.2 then r else -r)

theorem contDiff_squareSide (r : ℝ) : ∀ b, ContDiff ℝ ∞ (squareSide r b) := by
  rintro ⟨b, c⟩
  cases b
  · exact equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  · exact equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem exists_squareSide_eq {r : ℝ} {w : ℂ} (hw : squareNorm w = r) :
    ∃ b t, squareSide r b t = w := by
  change max |w.re| |w.im| = r at hw
  rcases max_choice |w.re| |w.im| with h | h <;> rw [h] at hw
  · refine ⟨(true, decide (0 ≤ w.re)), w.im, Complex.ext ?_ rfl⟩
    by_cases h0 : 0 ≤ w.re
    · simp [squareSide, torusPoint, h0, ← hw, abs_of_nonneg h0]
    · simp [squareSide, torusPoint, h0, ← hw, abs_of_neg (not_le.1 h0)]
  · refine ⟨(false, decide (0 ≤ w.im)), w.re, Complex.ext rfl ?_⟩
    by_cases h0 : 0 ≤ w.im
    · simp [squareSide, torusPoint, h0, ← hw, abs_of_nonneg h0]
    · simp [squareSide, torusPoint, h0, ← hw, abs_of_neg (not_le.1 h0)]

/-- **A curve times a square goes to a covered set.** -/
theorem HasSmoothPieces.isSurfaceCovered_image_curve_square {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {φ : W × ℂ → M} {E : Set (W × ℂ)} (hφ : HasSmoothPieces J φ E)
    {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ) (r : ℝ) :
    IsSurfaceCovered J (φ '' ((range γ ×ˢ {w | squareNorm w = r}) ∩ E)) := by
  refine (IsSurfaceCovered.iUnion fun b => hφ.isSurfaceCovered_image
    (γ := fun z => (γ z.re, squareSide r b z.im))
    ((hγ.comp reCLM.contDiff).prodMk ((contDiff_squareSide r b).comp imCLM.contDiff))).mono ?_
  rintro _ ⟨⟨x, w⟩, ⟨⟨⟨t, ht⟩, hw⟩, hxE⟩, rfl⟩
  obtain ⟨b, s, hs⟩ := exists_squareSide_eq hw
  exact mem_iUnion.2 ⟨b, mem_image_of_mem φ ⟨⟨⟨t, s⟩, Prod.ext ht hs⟩, hxE⟩⟩

/-- A segment lies on a smooth curve. -/
theorem exists_contDiff_segment (x y : ℂ) :
    ∃ γ : ℝ → ℂ, ContDiff ℝ ∞ γ ∧ segment ℝ x y ⊆ range γ :=
  ⟨fun t => x + t • (y - x), by fun_prop, by
    rw [segment_eq_image']
    exact image_subset_range _ _⟩

end DiscEmbedding

end
