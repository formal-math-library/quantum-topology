/-
Tangles in a slab read in a link through a chart of space: congruence modulo heavy box moves is
C_k-equivalence.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Kernel
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Reinsert
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox

/-!
# Tangles read through a ball of a link

Let a chart `e` of space carry the segments over the points `(i + 1, 0)` of the closed slab onto
what a link `L` in a three-manifold has in the image of the slab.  Every tangle `X` in the slab
then gives a link: that of `L` with `X` in the place of the segments.  Congruence of tangles
modulo box moves of weight `2 * k` makes these links `C_k`-equivalent, which is how the
commutator calculus in the slab reaches links in a manifold in the proof of Habiro's theorem on
pure braid commutators.

## Main definitions and results

* `Canon.IsSlabChart`: a link crosses the slab of a chart in straight segments.
* `Canon.IsSlabChart.linkOf`: the link with a tangle in the place of the segments.
* `Canon.IsSlabChart.isCkEquivalent_of_isCongruent`: the reading of a congruence.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

open BraidWord (strand geometricBraid box relink SeesBraidIn)
open SlabTangle (slotBox slot slotLine IsInsertion IsInserted IsSlotArcs IsCongruent)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The closed slab. -/
private abbrev slab : Set V := {p | p 2 ∈ Icc (0 : ℝ) 1}

namespace SlabTangle

variable {n h : ℕ}

/-- Beyond the slab a tangle is vertical. -/
lemma toFun_eq_strand_nil (X : SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    X.toFun i t = strand ([] : BraidWord n) i t := by
  obtain ⟨δ, hδ, hv⟩ := X.vertical
  rw [BraidWord.strand_nil, hv i t ?_]
  rcases not_and_or.1 ht with h0 | h1
  · exact Or.inl (by linarith [not_lt.1 h0])
  · exact Or.inr (by linarith [not_lt.1 h1])

/-- A tangle stays in the closed slab. -/
lemma toFun_mem_slab (X : SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    X.toFun i t 2 ∈ Icc (0 : ℝ) 1 := by
  by_cases h' : t ∈ Ioo (0 : ℝ) 1
  · exact Ioo_subset_Icc_self (X.mem_slab i t h')
  · rw [X.toFun_eq_strand_nil i h', BraidWord.strand_two]
    exact ht

end SlabTangle

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}

/-- The link `L` crosses the image of the closed slab under the chart `e` in the straight
segments over the points `(i + 1, 0)`. -/
structure IsSlabChart (o : ManifoldOrientation J M) (n : ℕ) (e : EuclideanSpace ℝ (Fin 3) → M)
    (L : ProperLink J M c a) : Prop where
  isPositiveEmbedding : Skein.IsPositiveEmbedding o e
  inter_slab : L.image ∩ e '' {p | p 2 ∈ Icc (0 : ℝ) 1} =
    e '' geometricBraid ([] : BraidWord n)

namespace IsSlabChart

variable {o : ManifoldOrientation J M} {e : EuclideanSpace ℝ (Fin 3) → M}
  {L : ProperLink J M c a}

lemma strand_nil_mem_slab (p : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    strand ([] : BraidWord n) p z ∈ slab := by
  simpa [BraidWord.strand_two] using hz

lemma box_subset_slab : box n ⊆ slab := fun _ hx => hx.2.2

theorem seesBraidIn (h : IsSlabChart o n e L) :
    SeesBraidIn e ([] : BraidWord n) L where
  isOpenEmbedding := h.isPositiveEmbedding.1
  contMDiff := h.isPositiveEmbedding.2.1
  bijective := h.isPositiveEmbedding.bijective_mfderiv
  isPure := by simp [BraidGroup.ofWord]
  inter_box := Subset.antisymm
    (fun x hx => h.inter_slab.subset ⟨hx.1, image_mono box_subset_slab hx.2⟩)
    fun x hx => ⟨(h.inter_slab.symm.subset hx).1,
      image_mono (BraidWord.geometricBraid_subset_box _) hx⟩

/-- A point of the link is on a segment or outside the slab of the chart. -/
lemma inside_or_outside (h : IsSlabChart o n e L) {x : M} (hx : x ∈ L.image) :
    (∃ p z, z ∈ Icc (0 : ℝ) 1 ∧ x = e (strand ([] : BraidWord n) p z)) ∨ x ∉ e '' slab := by
  by_cases hb : x ∈ e '' slab
  · obtain ⟨y, hy, rfl⟩ := h.inter_slab.subset ⟨hx, hb⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl ⟨p, z, hz, rfl⟩
  · exact Or.inr hb

/-- The point that replaces a point of the link when `X` takes the place of the segments. -/
def place (e : EuclideanSpace ℝ (Fin 3) → M) (X : SlabTangle n 0) : M → M :=
  relink e (strand ([] : BraidWord n)) X.toFun

omit [TopologicalSpace M] [T2Space M] in
lemma place_of_notMem (X : SlabTangle n 0) {x : M} (hx : x ∉ e '' slab) : place e X x = x :=
  dif_neg fun ⟨p, _, hz, e'⟩ => hx ⟨_, strand_nil_mem_slab p hz, e'⟩

omit [TopologicalSpace M] [T2Space M] in
lemma place_congr {X Y : SlabTangle n 0}
    (hXY : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, X.toFun i t = Y.toFun i t) (x : M) :
    place e X x = place e Y x := by
  unfold place relink
  split
  · next hx => rw [hXY _ _ hx.choose_spec.choose_spec.1]
  · rfl

variable (h : IsSlabChart o n e L)
include h

lemma place_strand (X : SlabTangle n 0) (p : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    place e X (e (strand ([] : BraidWord n) p z)) = e (X.toFun p z) :=
  h.seesBraidIn.relink_strand X.toFun p hz

lemma place_of_isBoundaryPoint (X : SlabTangle n 0) {x : M} (hx : J.IsBoundaryPoint x) :
    place e X x = x :=
  h.seesBraidIn.relink_of_isBoundaryPoint X.toFun hx

/-- Near a point of the link off the open segments the placing moves nothing. -/
lemma eventually_place_eq (X : SlabTangle n 0) {x₀ : M}
    (hx₀ : ∀ p, ∀ z ∈ Ioo (0 : ℝ) 1, x₀ ≠ e (strand ([] : BraidWord n) p z)) :
    ∀ᶠ x in 𝓝 x₀, x ∈ L.image → place e X x = x := by
  obtain ⟨δ, hδ, hv⟩ := X.vertical
  by_cases hs : x₀ ∈ e '' geometricBraid ([] : BraidWord n)
  · obtain ⟨_, hy, rfl⟩ := hs
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    have hU : IsOpen {y : V | y 2 < δ ∨ 1 - δ < y 2} := by
      have hc : Continuous fun y : V => y 2 := by fun_prop
      exact (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)
    have hmem : strand ([] : BraidWord n) p z ∈ {y : V | y 2 < δ ∨ 1 - δ < y 2} := by
      show strand ([] : BraidWord n) p z 2 < δ ∨ _
      rw [BraidWord.strand_two]
      by_contra! hc
      exact hx₀ p z ⟨lt_of_lt_of_le hδ hc.1, by linarith [hc.2]⟩ rfl
    filter_upwards [(h.isPositiveEmbedding.1.isOpenMap _ hU).mem_nhds (mem_image_of_mem e hmem)]
      with x ⟨y, hy', hyx⟩ hxL
    rcases h.inside_or_outside hxL with ⟨q, u, hu, rfl⟩ | hout
    · obtain rfl := h.isPositiveEmbedding.1.injective hyx
      rw [h.place_strand X q hu, hv q u (by simpa [BraidWord.strand_two] using hy'),
        BraidWord.strand_nil]
    · exact place_of_notMem X hout
  · have hcl : IsClosed (e '' geometricBraid ([] : BraidWord n)) :=
      ((isCompact_iUnion fun p => isCompact_Icc.image
        (BraidWord.contDiff_strand _ p).continuous).image
          h.isPositiveEmbedding.2.1.continuous).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds hs] with x hx hxL
    rcases h.inside_or_outside hxL with ⟨q, u, hu, rfl⟩ | hout
    · exact absurd ⟨_, mem_iUnion.2 ⟨q, u, hu, rfl⟩, rfl⟩ hx
    · exact place_of_notMem X hout

/-- Placing a tangle keeps a velocity from vanishing. -/
theorem mfderivWithin_place_ne_zero (X : SlabTangle n 0) {γ : ℝ → M} {S : Set ℝ} {t₀ : ℝ}
    (hu : UniqueMDiffWithinAt 𝓘(ℝ) S t₀) (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S t₀)
    (hmem : MapsTo γ S L.image) (ht₀ : t₀ ∈ S)
    (hne : mfderivWithin 𝓘(ℝ) J γ S t₀ (1 : ℝ) ≠ 0) :
    mfderivWithin 𝓘(ℝ) J (fun t => place e X (γ t)) S t₀ (1 : ℝ) ≠ 0 := by
  by_cases hs : ∀ p, ∀ z ∈ Ioo (0 : ℝ) 1, γ t₀ ≠ e (strand ([] : BraidWord n) p z)
  · have hev : (fun t => place e X (γ t)) =ᶠ[𝓝[S] t₀] γ :=
      ((hγ.continuousWithinAt.eventually (h.eventually_place_eq X hs)).and
        self_mem_nhdsWithin).mono fun t ht => ht.1 (hmem ht.2)
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin ht₀)]
    exact hne
  push Not at hs
  obtain ⟨p, z₀, hz₀, hγ₀⟩ := hs
  have he := h.isPositiveEmbedding
  -- the height along the curve
  set ζ : ℝ → ℝ := fun t => invFun e (γ t) 2
  have hinv : ∀ y, invFun e (e y) = y := leftInverse_invFun he.1.injective
  have hζ₀ : ζ t₀ = z₀ := by simp [ζ, hγ₀, hinv, BraidWord.strand_two]
  have hζ : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) ζ S t₀ := by
    have hi : MDifferentiableAt J (𝓡 3) (invFun e) (γ t₀) := by
      rw [hγ₀]
      exact (h.seesBraidIn.contMDiffAt_invFun _).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y : V => y 2) (invFun e (γ t₀)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).mdifferentiableAt
    exact (hp.comp (γ t₀) hi).comp_mdifferentiableWithinAt t₀ hγ
  -- near the point the curve runs along the segment
  have hev : ∀ᶠ t in 𝓝[S] t₀, γ t = e (strand ([] : BraidWord n) p (ζ t)) ∧
      place e X (γ t) = e (X.toFun p (ζ t)) := by
    have hc : ∀ j : Fin 3, Continuous fun y : V => y j := fun j => by fun_prop
    have hU : IsOpen {y : V | y 2 ∈ Ioo (0 : ℝ) 1 ∧ |y 0 - ((p : ℝ) + 1)| < 1 / 2} :=
      (isOpen_Ioo.preimage (hc 2)).inter
        (isOpen_lt ((hc 0).sub continuous_const).abs continuous_const)
    have hmem' : γ t₀ ∈ e '' {y : V | y 2 ∈ Ioo (0 : ℝ) 1 ∧ |y 0 - ((p : ℝ) + 1)| < 1 / 2} :=
      ⟨_, ⟨by rw [BraidWord.strand_two]; exact hz₀, by simp [BraidWord.strand_nil]⟩, hγ₀.symm⟩
    filter_upwards [hγ.continuousWithinAt.eventually ((he.1.isOpenMap _ hU).mem_nhds hmem'),
      self_mem_nhdsWithin] with t ⟨y, ⟨hy2, hy0⟩, hyt⟩ htS
    rcases h.inside_or_outside (hmem htS) with ⟨q, u, hu', hq⟩ | hout
    · have hyq : y = strand ([] : BraidWord n) q u := he.1.injective (hyt.trans hq)
      obtain rfl : q = p := by
        rw [hyq, BraidWord.strand_nil] at hy0
        simp only [Matrix.cons_val_zero] at hy0
        rw [abs_lt] at hy0
        refine Fin.ext ?_
        have h1 : ((q : ℕ) : ℝ) < ((p : ℕ) : ℝ) + 1 := by linarith [hy0.2]
        have h2 : ((p : ℕ) : ℝ) < ((q : ℕ) : ℝ) + 1 := by linarith [hy0.1]
        have h1' : (q : ℕ) < p + 1 := by exact_mod_cast h1
        have h2' : (p : ℕ) < q + 1 := by exact_mod_cast h2
        omega
      have hu2 : ζ t = u := by simp [ζ, hq, hinv, BraidWord.strand_two]
      rw [hu2]
      exact ⟨hq, by rw [hq, h.place_strand X q hu']⟩
    · exact absurd ⟨y, Ioo_subset_Icc_self hy2, hyt⟩ hout
  have hcurve : ∀ g : ℝ → V, ContDiff ℝ ∞ g →
      MDifferentiableAt 𝓘(ℝ) J (e ∘ g) z₀ ∧ ∀ r : ℝ,
        mfderiv 𝓘(ℝ) J (e ∘ g) z₀ r = mfderiv (𝓡 3) J e (g z₀) (r • deriv g z₀) := fun g hg => by
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) g z₀ :=
      (hg.differentiable (by simp) z₀).mdifferentiableAt
    have he' : MDifferentiableAt (𝓡 3) J e (g z₀) := (he.2.1 _).mdifferentiableAt (by simp)
    refine ⟨he'.comp z₀ hd, fun r => ?_⟩
    rw [mfderiv_comp z₀ he' hd]
    refine congrArg (mfderiv (𝓡 3) J e (g z₀)) ?_
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ g z₀ r = r • deriv g z₀
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨hdX, hX'⟩ := hcurve _ (X.smooth p)
  obtain ⟨hd0, h0'⟩ := hcurve _ (BraidWord.contDiff_strand ([] : BraidWord n) p)
  have hev0 : γ =ᶠ[𝓝[S] t₀] (e ∘ strand ([] : BraidWord n) p) ∘ ζ := hev.mono fun t ht => ht.1
  have hev1 : (fun t => place e X (γ t)) =ᶠ[𝓝[S] t₀] (e ∘ X.toFun p) ∘ ζ :=
    hev.mono fun t ht => ht.2
  rw [← hζ₀] at hdX hd0
  rw [hev1.mfderivWithin_eq (hev1.self_of_nhdsWithin ht₀),
    mfderiv_comp_mfderivWithin t₀ hdX hζ hu]
  rw [hev0.mfderivWithin_eq (hev0.self_of_nhdsWithin ht₀),
    mfderiv_comp_mfderivWithin t₀ hd0 hζ hu] at hne
  change mfderiv 𝓘(ℝ) J (e ∘ X.toFun p) (ζ t₀) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ζ S t₀ (1 : ℝ)) ≠ 0
  change mfderiv 𝓘(ℝ) J (e ∘ strand ([] : BraidWord n) p) (ζ t₀)
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ζ S t₀ (1 : ℝ)) ≠ 0 at hne
  obtain ⟨r, hr'⟩ : ∃ r : ℝ, mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ζ S t₀ (1 : ℝ) = r := ⟨_, rfl⟩
  rw [hr', hζ₀] at hne ⊢
  intro hzero
  replace hzero := (hX' r).symm.trans hzero
  replace hne : mfderiv (𝓡 3) J e (strand ([] : BraidWord n) p z₀)
      (r • deriv (strand ([] : BraidWord n) p) z₀) ≠ 0 := fun e0 => hne ((h0' r).trans e0)
  have hr := (h.seesBraidIn.bijective _).injective (hzero.trans (map_zero _).symm)
  rcases smul_eq_zero.1 hr with hr | hr
  · exact hne (by rw [hr, zero_smul]; exact map_zero _)
  · exact X.deriv_ne_zero p z₀ (Ioo_subset_Icc_self hz₀) hr

/-- The link with the tangle in the place of the segments is a link. -/
theorem isProperLinkFamily_place (X : SlabTangle n 0) :
    IsProperLinkFamily J (fun i t => place e X (L.circle i t))
      (fun i t => place e X (L.arc i t)) := by
  have hL := L.isProperLinkFamily
  have hs := h.seesBraidIn
  have hsm : ∀ (γ : ℝ → M) (S : Set ℝ), ContMDiffOn 𝓘(ℝ) J ∞ γ S → MapsTo γ S L.image →
      ContMDiffOn 𝓘(ℝ) J ∞ (fun t => place e X (γ t)) S := fun γ S hγ hmem =>
    (hs.contMDiffOn_relink (P := fun _ => X.toFun) (fun p => (X.smooth p).comp contDiff_snd)
      (fun _ p _ hz => X.toFun_eq_strand_nil p hz) hγ hmem).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  have hinj : ∀ {x y : M}, x ∈ L.image → y ∈ L.image → place e X x = place e X y → x = y := by
    intro x y hx hy hxy
    rcases h.inside_or_outside hx with ⟨p, u, hu, rfl⟩ | hx' <;>
      rcases h.inside_or_outside hy with ⟨q, z, hz, rfl⟩ | hy'
    · rw [h.place_strand X p hu, h.place_strand X q hz] at hxy
      obtain ⟨rfl, rfl⟩ := X.injective p q u hu z hz (hs.isOpenEmbedding.injective hxy)
      rfl
    · rw [h.place_strand X p hu, place_of_notMem X hy'] at hxy
      exact absurd ⟨_, X.toFun_mem_slab p hu, hxy⟩ hy'
    · rw [h.place_strand X q hz, place_of_notMem X hx'] at hxy
      exact absurd ⟨_, X.toFun_mem_slab q hz, hxy.symm⟩ hx'
    · rwa [place_of_notMem X hx', place_of_notMem X hy'] at hxy
  refine ⟨⟨fun i => contMDiffOn_univ.1 (hsm _ _ (hL.circle_smooth i).contMDiffOn
      fun t _ => BraidWord.circle_mem_image L i t),
    fun i t => congrArg (place e X) (hL.circle_periodic i t), fun i t => ?_,
    fun i t => ?_, fun i => hsm _ _ (hL.arc_smooth i) fun t ht => BraidWord.arc_mem_image L i ht,
    fun i t ht => h.mfderivWithin_place_ne_zero X
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
      (((hL.arc_smooth i) t ht).mdifferentiableWithinAt (by simp))
      (fun s hs => BraidWord.arc_mem_image L i hs) ht (hL.arc_velocity i t ht), fun i t ht => ?_,
    fun i t ht => ?_⟩, fun i j s t e' => ?_, fun i j s hs t ht e' => ?_, fun i j s t ht e' => ?_⟩
  · have := h.mfderivWithin_place_ne_zero X (uniqueMDiffWithinAt_univ _)
      (((hL.circle_smooth i) t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (fun s _ => BraidWord.circle_mem_image L i s) (mem_univ t)
      (by rw [mfderivWithin_univ]; exact hL.circle_velocity i t)
    rwa [mfderivWithin_univ] at this
  · rw [J.isInteriorPoint_iff_not_isBoundaryPoint, place,
      hs.isBoundaryPoint_relink_iff _ (BraidWord.circle_mem_image L i t),
      ← J.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hL.circle_interior i t
  · rw [place, hs.isBoundaryPoint_relink_iff _ (BraidWord.arc_mem_image L i ht)]
    exact hL.arc_boundary i t ht
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hb := (hL.arc_boundary i t hI).2 (by rcases ht with rfl | rfl <;> simp)
    have hoff : ∀ p, ∀ z ∈ Ioo (0 : ℝ) 1, L.arc i t ≠ e (strand ([] : BraidWord n) p z) :=
      fun p z _ e' => (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (e' ▸ hs.isInteriorPoint _)
    have hev : (fun s => place e X (L.arc i s)) =ᶠ[𝓝[Icc 0 1] t] L.arc i :=
      ((((hL.arc_smooth i).continuousOn t hI).eventually (h.eventually_place_eq X hoff)).and
        self_mem_nhdsWithin).mono fun s hs' => hs'.1 (BraidWord.arc_mem_image L i hs'.2)
    show ¬IsTangentToBoundary J (place e X (L.arc i t))
      (mfderivWithin 𝓘(ℝ) J (fun s => place e X (L.arc i s)) (Icc 0 1) t (1 : ℝ))
    rw [hev.mfderivWithin_eq (h.place_of_isBoundaryPoint X hb), h.place_of_isBoundaryPoint X hb]
    exact hL.arc_transverse i t ht
  · exact hL.circle_injective i j s t
      (hinj (BraidWord.circle_mem_image L i s) (BraidWord.circle_mem_image L j t) e')
  · exact hL.arc_injective i j s hs t ht
      (hinj (BraidWord.arc_mem_image L i hs) (BraidWord.arc_mem_image L j ht) e')
  · exact hL.disjoint i j s t ht
      (hinj (BraidWord.circle_mem_image L i s) (BraidWord.arc_mem_image L j ht) e')

/-- The link with the tangle `X` in the place of the segments. -/
def linkOf (X : SlabTangle n 0) : ProperLink J M c a :=
  ⟨_, _, h.isProperLinkFamily_place X⟩

lemma linkOf_image (X : SlabTangle n 0) : (h.linkOf X).image = place e X '' L.image := by
  simp only [ProperLink.image, linkOf, image_union, image_iUnion, ← range_comp', image_image]

/-- In the slab of the chart the link with `X` in it has what `X` has. -/
theorem linkOf_inter_slab (X : SlabTangle n 0) :
    (h.linkOf X).image ∩ e '' {p | p 2 ∈ Icc (0 : ℝ) 1} = e '' X.image := by
  rw [h.linkOf_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hout
    · rw [h.place_strand X p hz]
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨p, mem_image_of_mem _ hz⟩)
    · rw [place_of_notMem X hout] at hb
      exact absurd hb hout
  · rintro _ ⟨_, hy, rfl⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact ⟨⟨_, (h.inter_slab.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1,
      h.place_strand X p hz⟩, mem_image_of_mem _ (X.toFun_mem_slab p hz)⟩

/-- Isotopic tangles give isotopic links. -/
theorem isIsotopic_linkOf {X Y : SlabTangle n 0} (hXY : X.IsIsotopic Y) :
    (h.linkOf X).IsIsotopic (h.linkOf Y) := by
  induction hXY with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel X Y hj =>
    obtain ⟨Ψ, hΨ, -, hends⟩ := hj
    have hL := L.isProperLinkFamily
    have hs := h.seesBraidIn
    have h0 : ∀ x, place e (Ψ 0) x = place e X x :=
      place_congr fun i t ht => (hends i t ht).1
    have h1 : ∀ x, place e (Ψ 1) x = place e Y x :=
      place_congr fun i t ht => (hends i t ht).2
    refine .rel _ _ ⟨fun i q => place e (Ψ q.1) (L.circle i q.2),
      fun i q => place e (Ψ q.1) (L.arc i q.2), fun i => ?_,
      fun i => hs.contMDiffOn_relink (P := fun u => (Ψ u).toFun) hΨ
        (fun u p _ hz => (Ψ u).toFun_eq_strand_nil p hz) (hL.arc_smooth i)
        fun t ht => BraidWord.arc_mem_image L i ht,
      fun u => h.isProperLinkFamily_place (Ψ u), fun i u => ⟨?_, ?_⟩,
      fun i t => ⟨h0 _, h1 _⟩, fun i t _ => ⟨h0 _, h1 _⟩⟩
    · rw [← contMDiffOn_univ, ← univ_prod_univ]
      exact hs.contMDiffOn_relink (P := fun u => (Ψ u).toFun) hΨ
        (fun u p _ hz => (Ψ u).toFun_eq_strand_nil p hz) (hL.circle_smooth i).contMDiffOn
        fun t _ => BraidWord.circle_mem_image L i t
    · have hb := (hL.arc_boundary i 0 (by simp)).2 (Or.inl rfl)
      exact (h.place_of_isBoundaryPoint _ hb).trans (h.place_of_isBoundaryPoint X hb).symm
    · have hb := (hL.arc_boundary i 1 (by simp)).2 (Or.inr rfl)
      exact (h.place_of_isBoundaryPoint _ hb).trans (h.place_of_isBoundaryPoint X hb).symm

/-- A tangle that crosses a box in the strands of a word gives a link that sees the word. -/
lemma linkOf_inter_box {m : ℕ} {e' : V → V} (hinj : Injective e')
    (hbox : ∀ x ∈ slotBox m, e' x 2 ∈ Ioo (0 : ℝ) 1) {X : SlabTangle n 0} {u : BraidWord m}
    (hX : X.image ∩ e' '' slotBox m = e' '' ⋃ p, strand u p '' Icc (-1) 2) :
    (h.linkOf X).image ∩ (e ∘ e') '' box m = (e ∘ e') '' geometricBraid u := by
  have hei := h.isPositiveEmbedding.1.injective
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, y, hy, rfl⟩
    obtain ⟨v, hv, hve⟩ := (h.linkOf_inter_slab X).subset
      ⟨hx, e' y, Ioo_subset_Icc_self (hbox y (SlabTangle.box_subset_slotBox hy)), rfl⟩
    obtain ⟨w, hw, hwe⟩ := hX.subset
      ⟨hei hve ▸ hv, mem_image_of_mem _ (SlabTangle.box_subset_slotBox hy)⟩
    obtain rfl := hinj hwe
    obtain ⟨p, z, -, rfl⟩ := mem_iUnion.1 hw
    exact ⟨_, mem_iUnion.2 ⟨p, z, by simpa [BraidWord.strand_two] using hy.2.2, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    have hm : strand u p z ∈ box m := BraidWord.geometricBraid_subset_box u hy
    have hz' : z ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨((h.linkOf_inter_slab X).symm.subset ⟨e' (strand u p z), ?_, rfl⟩).1,
      mem_image_of_mem _ hm⟩
    exact (hX.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz', rfl⟩, rfl⟩).1

/-- An insertion of the strands of a pure word is, up to isotopy, a replacement of the word. -/
theorem exists_replacesBraid {m : ℕ} {t : BraidWord m}
    (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) {e' : V → V} {X Y : SlabTangle n 0}
    (hI : IsInserted e' ∅ (fun p => strand t p '' Icc (-1) 2) X Y) :
    ∃ Z : SlabTangle n 0, Z.IsIsotopic Y ∧
      (h.linkOf Z).ReplacesBraid o t (h.linkOf X) := by
  have hc := hI.crosses
  have hins : IsInsertion (∅ : Finset (Fin m)) (BraidGroup.ofWord t)
      (fun p => strand t p '' Icc (-1) 2) :=
    ⟨t, Diffeomorph.refl (𝓡 3) V ∞, rfl, fun _ _ => rfl, fun p => by simp, by simp⟩
  have hA : IsSlotArcs (∅ : Finset (Fin m)) (strand t) :=
    SlabTangle.isSlotArcs_map_strand (Φ := Diffeomorph.refl (𝓡 3) V ∞) (fun _ _ => rfl) ht
      (by simp)
  refine ⟨hc.insertArcs hA, (hc.isInserted_insertArcs hA).isIsotopic ht hins hI, e ∘ e', ?_, ?_,
    ?_, ?_⟩
  · have he := h.isPositiveEmbedding
    exact Skein.isPositiveEmbedding_of_isOrientationPreserving
      (he.2.1.comp hc.isPositiveEmbedding.2.1) (he.1.injective.comp hc.injective)
      (he.isOrientationPreserving.comp hc.isPositiveEmbedding.isOrientationPreserving
        (he.2.1.mdifferentiable (by simp))
        (hc.isPositiveEmbedding.2.1.mdifferentiable (by simp)))
  · refine h.linkOf_inter_box hc.injective hc.height ?_
    simpa using (hc.isInserted_insertArcs hA).2.2.2.2.1
  · exact h.linkOf_inter_box hc.injective hc.height (u := [])
      (by simpa [slot] using hc.straight)
  have hB : IsClosed ((e ∘ e') '' box m) :=
    ((BraidWord.isCompact_box m).image (h.isPositiveEmbedding.2.1.continuous.comp
      hc.contDiff.continuous)).isClosed
  have key : ∀ x ∈ L.image,
      place e (hc.insertArcs hA) x ∉ (e ∘ e') '' box m ∨ place e X x ∉ (e ∘ e') '' box m →
        place e (hc.insertArcs hA) x = place e X x := fun x hx hor => by
    rcases h.inside_or_outside hx with ⟨i, z, hz, rfl⟩ | hout
    · rw [h.place_strand _ i hz, h.place_strand X i hz, hc.insertArcs_toFun] at hor ⊢
      by_cases hb : X.toFun i z ∈ e' '' slotBox m
      · obtain ⟨q, -, u, hu, hq⟩ := hc.exists_slot hz hb
        rw [hq, hc.replaceSlots_slot _ q hu] at hor ⊢
        by_cases hu' : u ∈ Ioo (0 : ℝ) 1
        · exfalso
          rcases hor with hor | hor
          · exact hor ⟨_, BraidWord.geometricBraid_subset_box t
              (mem_iUnion.2 ⟨q, u, Ioo_subset_Icc_self hu', rfl⟩), rfl⟩
          · exact hor ⟨_, BraidWord.geometricBraid_subset_box ([] : BraidWord m)
              (mem_iUnion.2 ⟨q, u, Ioo_subset_Icc_self hu', rfl⟩), rfl⟩
        · rw [BraidWord.strand_eq_nil t ht q hu']
      · rw [SlabTangle.replaceSlots_of_notMem _ hb]
    · rw [place_of_notMem _ hout, place_of_notMem _ hout]
  have hend : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ),
      place e (hc.insertArcs hA) (L.arc i s) = place e X (L.arc i s) := fun i s hs => by
    have hb : J.IsBoundaryPoint (L.arc i s) :=
      (L.isProperLinkFamily.arc_boundary i s (by rcases hs with rfl | rfl <;> simp)).2 hs
    rw [h.place_of_isBoundaryPoint _ hb, h.place_of_isBoundaryPoint _ hb]
  exact BraidWord.agreeOutside_of_eq hB (fun i s => key _ (BraidWord.circle_mem_image L i s))
    (fun i s hs => key _ (BraidWord.arc_mem_image L i hs))
    fun i => ⟨hend i 0 (by simp), hend i 1 (by simp)⟩

/-- Congruence modulo box moves of weight `2 * k`, read through the chart, is `C_k`-equivalence
of links. -/
theorem isCkEquivalent_of_isCongruent {k w : ℕ} (hw : 2 * k ≤ w) {X Y : SlabTangle n 0}
    (hXY : IsCongruent w X Y) : (h.linkOf X).IsCkEquivalent o k (h.linkOf Y) := by
  have hiso : ∀ {X Y : SlabTangle n 0}, X.IsIsotopic Y →
      (h.linkOf X).IsCkEquivalent o k (h.linkOf Y) := fun hi =>
    .rel _ _ (Or.inr (h.isIsotopic_linkOf hi))
  induction hXY with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel X Y hXY =>
    rcases hXY with ⟨N, t, obst, A, e', ht, -, hwN, hA, hI⟩ | hj
    swap
    · exact hiso (.rel _ _ hj)
    obtain rfl : obst = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      have hmem : e' (slotLine p 0) ∈ fixedLines n 0 := (hI.2.2.1.symm.subset
        (mem_image_of_mem e' (mem_iUnion₂.2 ⟨p, hp, 0, by norm_num, rfl⟩))).1
      obtain ⟨j, -⟩ := hmem
      exact j.elim0
    have hp := SlabTangle.toPerm_treeWord ht
    have hins : IsInsertion (∅ : Finset (Fin (N + 2))) (BraidGroup.ofWord t)
        (fun p => strand t p '' Icc (-1) 2) :=
      ⟨t, Diffeomorph.refl (𝓡 3) V ∞, rfl, fun _ _ => rfl, fun p => by simp, by simp⟩
    obtain ⟨e₁, X₁, Y₁, hX₁, hY₁, hI₁, -, -⟩ := hI.exists_reinserted hp hA hins
    obtain ⟨Z, hZ, hr⟩ := h.exists_replacesBraid hp hI₁
    have hN : (h.linkOf Z).IsCkEquivalent o (N + 1) (h.linkOf X₁) := by
      rcases ht with ht | ht
      · exact BraidWord.isCkEquivalent_of_replacesBraid ht hr
      · exact BraidWord.isCkEquivalent_of_replacesBraid_invWord ht.isPure ht.ne_nil
          (fun _ _ hg => BraidWord.isCkEquivalent_of_replacesBraid ht hg)
          (by simpa [BraidWord.invWord, Function.comp_def] using hr)
    have hle : k ≤ N + 1 := by simp at hwN; omega
    have hk : (h.linkOf Z).IsCkEquivalent o k (h.linkOf X₁) :=
      Nat.decreasingInduction' (P := fun j => (h.linkOf Z).IsCkEquivalent o j (h.linkOf X₁))
        (fun j _ _ hj => BraidWord.isCkEquivalent_of_succ hj) hle hN
    exact .trans _ _ _ (.symm _ _ (hiso hX₁))
      (.trans _ _ _ (.symm _ _ hk) (hiso (hZ.trans _ _ _ hY₁)))

end IsSlabChart

end Canon
