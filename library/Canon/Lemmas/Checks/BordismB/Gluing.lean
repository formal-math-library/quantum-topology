/-
Gluing bordisms with parametrised boundary and no collars.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Bordism.OutEndOrientation
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Checks.BordismB.SeamFunction
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Collared gluings are the gluings of the source

Carqueville and Runkel compose bordisms without collars.  The composite of `V₁` from `M` to `N`
and of `V₂` from `N` to `P` is the pushout of spaces `V₁ ⊔_N V₂` with a smooth structure for which
the two pieces are smoothly embedded; such a structure exists and is unique up to diffeomorphism
(Remark 2.2, second way).  The predicate `BordismB.IsGluing` follows the first way: it asks the
collars of the common end to fit together.  This file proves that the two ways give the same
composites, in every dimension.

For the uniqueness, a gluing `X` without collars has a smooth function which is at most `1 / 2` on
the first piece, at least `1 / 2` on the second and regular at this height.  Cutting `X` there
gives two collared bordisms with a collared gluing `X`, and they are diffeomorphic to the pieces.

## Main definitions

* `Checks.UncollaredBordism.IsGluing V₁ V₂ X j₁ j₂`: the bordism `X` without collars is `V₁` and
  `V₂` glued along their common end.

## Main results

* `Checks.UncollaredBordism.exists_isGluing_iff`: a collared bordism is a gluing of two others in
  the sense of the source exactly when it is one in the sense of `BordismB.IsGluing`.
* `Checks.UncollaredBordism.exists_isGluing`: two composable bordisms have a gluing.
* `Checks.UncollaredBordism.IsGluing.equivalent`: it is unique up to equivalence.
-/

open scoped Manifold ContDiff
open CategoryTheory Filter Function Manifold Set Topology

noncomputable section

namespace Checks

/-- **Pushouts of spaces along injective maps, pointwise.** -/
theorem isPushout_topCat_iff {A B C X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace X] {f : C(A, B)} {g : C(A, C)} {j₁ : C(B, X)}
    {j₂ : C(C, X)} (hf : Injective f) (hg : Injective g)
    (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom g) (TopCat.ofHom j₁) (TopCat.ofHom j₂)) :
    Injective j₁ ∧ Injective j₂ ∧ range j₁ ∪ range j₂ = univ ∧
      ∀ b c, j₁ b = j₂ c ↔ ∃ a, f a = b ∧ g a = c := by
  have h' := h.map (forget TopCat.{0})
  refine ⟨?_, ?_, ?_, fun b c => ?_⟩
  · exact Limits.Types.pushoutCocone_inr_injective_of_isColimit h'.flip.isColimit hg
  · exact Limits.Types.pushoutCocone_inr_injective_of_isColimit h'.isColimit hf
  · refine eq_univ_of_forall fun x => ?_
    rcases Limits.Types.eq_or_eq_of_isPushout h' x with ⟨b, hb⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr ⟨c, hc⟩
  · exact Limits.Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h'.isColimit hf b c

/-- **A compact space glued from two**: two embeddings which cover a Hausdorff space and meet in
the image of a third space are a pushout. -/
theorem isPushout_topCat {A B C X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace X] [CompactSpace B] [CompactSpace C] [T2Space X]
    {f : C(A, B)} {g : C(A, C)} {j₁ : C(B, X)} {j₂ : C(C, X)} (h₁ : Injective j₁)
    (h₂ : Injective j₂) (hu : range j₁ ∪ range j₂ = univ)
    (he : ∀ b c, j₁ b = j₂ c ↔ ∃ a, f a = b ∧ g a = c) :
    IsPushout (TopCat.ofHom f) (TopCat.ofHom g) (TopCat.ofHom j₁) (TopCat.ofHom j₂) := by
  let q : C(B ⊕ C, X) := ⟨Sum.elim j₁ j₂, j₁.continuous.sumElim j₂.continuous⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous fun x => by
    rcases (hu ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨b, rfl⟩ | ⟨c, rfl⟩
    exacts [⟨Sum.inl b, rfl⟩, ⟨Sum.inr c, rfl⟩]
  have hw : TopCat.ofHom f ≫ TopCat.ofHom j₁ = TopCat.ofHom g ≫ TopCat.ofHom j₂ := by
    ext a
    exact (he _ _).2 ⟨a, rfl, rfl⟩
  have hs : ∀ s : Limits.PushoutCocone (TopCat.ofHom f) (TopCat.ofHom g), FactorsThrough
      (⟨Sum.elim s.inl s.inr, s.inl.hom.continuous.sumElim s.inr.hom.continuous⟩ :
        C(B ⊕ C, s.pt)) q := by
    intro s
    have hs : ∀ a, s.inl (f a) = s.inr (g a) := fun a => ConcreteCategory.congr_hom s.condition a
    rintro (b | c) (b' | c') h
    · exact congrArg s.inl (h₁ h)
    · obtain ⟨a, rfl, rfl⟩ := (he b c').1 h
      exact hs a
    · obtain ⟨a, rfl, rfl⟩ := (he b' c).1 h.symm
      exact (hs a).symm
    · exact congrArg s.inr (h₂ h)
  refine ⟨⟨hw⟩, ⟨Limits.PushoutCocone.IsColimit.mk hw (fun s => TopCat.ofHom (hq.lift _ (hs s)))
    (fun s => ?_) (fun s => ?_) fun s k hk₁ hk₂ => ?_⟩⟩
  · ext b
    exact ContinuousMap.congr_fun (hq.lift_comp _ (hs s)) (Sum.inl b)
  · ext c
    exact ContinuousMap.congr_fun (hq.lift_comp _ (hs s)) (Sum.inr c)
  · ext x
    obtain ⟨b | c, rfl⟩ := hq.surjective x
    · exact (ConcreteCategory.congr_hom hk₁ b).trans
        (ContinuousMap.congr_fun (hq.lift_comp _ (hs s)) (Sum.inl b)).symm
    · exact (ConcreteCategory.congr_hom hk₂ c).trans
        (ContinuousMap.congr_fun (hq.lift_comp _ (hs s)) (Sum.inr c)).symm

/-- The differentials of an orientation-preserving map are bijective. -/
theorem bijective_mfderiv_of_preserves {n : ℕ} [NeZero n] {A X : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace n) A] [IsManifold (𝓡∂ n) ∞ A] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    {o : Manifold.Orientation (𝓡∂ n) A} {o' : Manifold.Orientation (𝓡∂ n) X} {j : A → X}
    (h : o.Preserves o' j) (x : A) : Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) j x) := by
  obtain ⟨T, hT, -⟩ := h x
  exact (funext hT : ⇑T = _) ▸ T.bijective

namespace UncollaredBordism

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}

/-- The incoming end of a bordism without collars, as a continuous map. -/
def inMap (V : UncollaredBordism M N) : C(M.carrier, V.carrier) :=
  ⟨V.inEnd, V.isOrientedCobordism.1.continuous.comp continuous_inl⟩

/-- The outgoing end of a bordism without collars, as a continuous map. -/
def outMap (V : UncollaredBordism M N) : C(N.carrier, V.carrier) :=
  ⟨V.outEnd, V.isOrientedCobordism.1.continuous.comp continuous_inr⟩

/-- The bordism `X`, with the maps `j₁ : V₁ → X` and `j₂ : V₂ → X`, is `V₁` and `V₂` **glued along
`N`**: its space is the pushout of `V₁ ← N → V₂` in the category of topological spaces, the two
maps are smooth with invertible differentials and carry the orientations of the pieces to that of
`X`, and the ends of `X` are the incoming end of `V₁` and the outgoing end of `V₂`.  Nothing is
asked about the smooth structure across `N`. -/
structure IsGluing (V₁ : UncollaredBordism M N) (V₂ : UncollaredBordism N P)
    (X : UncollaredBordism M P) (j₁ : C(V₁.carrier, X.carrier)) (j₂ : C(V₂.carrier, X.carrier)) :
    Prop where
  isPushout : IsPushout (TopCat.ofHom V₁.outMap) (TopCat.ofHom V₂.inMap) (TopCat.ofHom j₁)
    (TopCat.ofHom j₂)
  contMDiff_left : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁
  contMDiff_right : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂
  preserves_left : V₁.orientation.Preserves X.orientation j₁
  preserves_right : V₂.orientation.Preserves X.orientation j₂
  left_inEnd : ∀ x, j₁ (V₁.inEnd x) = X.inEnd x
  right_outEnd : ∀ z, j₂ (V₂.outEnd z) = X.outEnd z

/-- A gluing of collared bordisms is a gluing without the collars. -/
theorem isGluing_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    (ofBordism W₁).IsGluing (ofBordism W₂) (ofBordism X) ⟨j₁, h.continuous_left⟩
      ⟨j₂, h.continuous_right⟩ where
  isPushout := isPushout_topCat (X := X.carrier) h.injective_left h.injective_right h.range_union
    fun w₁ w₂ => (h.eq_iff w₁ w₂).trans ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, h₁.symm, h₂.symm⟩,
      fun ⟨y, h₁, h₂⟩ => ⟨y, h₁.symm, h₂.symm⟩⟩
  contMDiff_left := h.contMDiff_left
  contMDiff_right := h.contMDiff_right
  preserves_left := BordismB.preserves_of_interior h.contMDiff_left h.injective_mfderiv_left
    fun x hx => h.preservesAt_left x fun hxs => by
      refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ?_
      exact W₁.boundary_eq.ge (Or.inr hxs)
  preserves_right := BordismB.preserves_of_interior h.contMDiff_right h.injective_mfderiv_right
    fun x hx => h.preservesAt_right x fun hxs => by
      refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ?_
      exact W₂.boundary_eq.ge (Or.inl hxs)
  left_inEnd x := by
    obtain ⟨ε, hε, h'⟩ := h.exists_inCollar
    exact h' (halfLineMk 0, x) (by simpa [halfLineMk] using hε)
  right_outEnd z := by
    obtain ⟨ε, hε, h'⟩ := h.exists_outCollar
    exact h' (halfLineMk 0, z) (by simpa [halfLineMk] using hε)

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : C(W₁.carrier, X.carrier)} {j₂ : C(W₂.carrier, X.carrier)}

/-- The two maps of a gluing are injective, cover it and meet exactly along the common end. -/
theorem injective_and_cover (h : (ofBordism W₁).IsGluing (ofBordism W₂) (ofBordism X) j₁ j₂) :
    Injective j₁ ∧ Injective j₂ ∧ range j₁ ∪ range j₂ = univ ∧
      ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y, W₁.outEnd y = w₁ ∧ W₂.inEnd y = w₂ :=
  isPushout_topCat_iff (W₁.isClosedEmbedding_outCollar_zero.injective)
    (W₂.isClosedEmbedding_inCollar_zero.injective) h.isPushout

/-- **The height of a gluing**: a smooth function which is zero on the incoming and one on the
outgoing end, at most `1 / 2` on the first piece and at least `1 / 2` on the second, with no
critical point at the height `1 / 2`. -/
theorem exists_height (h : (ofBordism W₁).IsGluing (ofBordism W₂) (ofBordism X) j₁ j₂) :
    ∃ f : X.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f (X.inEnd x) = 0) ∧
      (∀ z, f (X.outEnd z) = 1) ∧ (∀ x, f x = 1 / 2 → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) ∧
      range j₁ = {x | f x ≤ 1 / 2} ∧ range j₂ = {x | 1 / 2 ≤ f x} := by
  obtain ⟨hi₁, hi₂, hu, he⟩ := h.injective_and_cover
  have hin : ∀ x, j₁ (W₁.inEnd x) = X.inEnd x := h.left_inEnd
  have hout : ∀ z, j₂ (W₂.outEnd z) = X.outEnd z := h.right_outEnd
  have hs₂ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ := h.contMDiff_right
  have hp₂ : W₂.orientation.Preserves X.orientation j₂ := h.preserves_right
  set B : Set W₂.carrier := range W₂.inEnd with hBdef
  have hB : IsClosed B := W₂.isClosedEmbedding_inCollar_zero.isClosed_range
  have hBb : B ⊆ (𝓡∂ (m + 1)).boundary W₂.carrier := by
    rw [← W₂.range_sumElim_ends, Sum.elim_range]
    exact subset_union_left
  have hint : ∀ b ∈ B, (𝓡∂ (m + 1)).IsInteriorPoint (j₂ b) := by
    rintro _ ⟨y, rfl⟩
    refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hb' : j₂ (W₂.inEnd y) ∈ (𝓡∂ (m + 1)).boundary X.carrier := hb
    rw [← X.range_sumElim_ends, Sum.elim_range] at hb'
    rcases hb' with ⟨x, hx⟩ | ⟨z, hz⟩
    · rw [← hin] at hx
      obtain ⟨y', hy', -⟩ := (he _ _).1 hx
      exact W₁.inCollar_ne_outCollar _ _ hy'.symm
    · rw [← hout] at hz
      exact W₂.inCollar_ne_outCollar _ _ (hi₂ hz).symm
  obtain ⟨g, W, hg, hW, hBW, hWg, hW0, hgB⟩ := EmbeddedPiece.exists_definingFunction (e := j₂) hs₂
    hi₂ (bijective_mfderiv_of_preserves hp₂) hB hBb hint
  -- the seam and a cut-off function around it
  set S : Set X.carrier := j₂ '' B with hS
  have hSc : IsClosed S := (hB.isCompact.image j₂.continuous).isClosed
  have hSr : ∀ x, x ∈ S ↔ x ∈ range j₁ ∧ x ∈ range j₂ := fun x => by
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨W₁.outEnd y, (he _ _).2 ⟨y, rfl, rfl⟩⟩, mem_range_self _⟩
    · rintro ⟨⟨w₁, rfl⟩, w₂, hw⟩
      obtain ⟨y, -, rfl⟩ := (he _ _).1 hw.symm
      exact ⟨_, mem_range_self y, hw⟩
  have hW' : IsOpen (W ∩ (𝓡∂ (m + 1)).interior X.carrier) :=
    hW.inter ((𝓡∂ (m + 1)).isOpen_interior (M := X.carrier) (n := ∞) (by simp))
  obtain ⟨O, hO, hSO, hOW⟩ := normal_exists_closure_subset hSc hW' fun x hx =>
    ⟨hBW hx, by obtain ⟨b, hb, rfl⟩ := hx; exact hint b hb⟩
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ (m + 1))
    (n := (⊤ : ℕ∞)) hW'.isClosed_compl isClosed_closure
    (disjoint_left.2 fun y hy hyO => hy (hOW hyO))
  classical
  set σ : X.carrier → ℝ := fun x => if x ∈ range j₂ then 1 / 2 else -(1 / 2) with hσ
  set f : X.carrier → ℝ := fun x => 1 / 2 + χ x * g x + (1 - χ x) * σ x with hf
  have hfO : ∀ x ∈ O, f x = 1 / 2 + g x := fun x hx => by
    simp only [hf, hχ1 (subset_closure hx), Pi.one_apply, one_mul, sub_self, zero_mul, add_zero]
  have hfW : ∀ x ∉ W ∩ (𝓡∂ (m + 1)).interior X.carrier, f x = 1 / 2 + σ x := fun x hx => by
    simp only [hf, hχ0 hx, Pi.zero_apply, zero_mul, sub_zero, one_mul, add_zero]
  -- the sign of the height
  have hpos : ∀ x ∈ range j₂, x ∉ S → 1 / 2 < f x := by
    rintro _ ⟨w, rfl⟩ hwS
    have h1 : σ (j₂ w) = 1 / 2 := if_pos (mem_range_self w)
    by_cases hw : j₂ w ∈ W ∩ (𝓡∂ (m + 1)).interior X.carrier
    · have hg0 : 0 < g (j₂ w) := by
        refine lt_of_le_of_ne ((hWg _ hw.1).1 (mem_range_self w)) fun h0 => hwS ?_
        have hb := hW0 w hw.1 h0.symm
        rw [← W₂.range_sumElim_ends, Sum.elim_range] at hb
        rcases hb with hb | ⟨z, rfl⟩
        · exact mem_image_of_mem j₂ hb
        · refine absurd hw.2 (((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).not.2
            (not_not.2 ?_))
          rw [hout]
          exact X.range_sumElim_ends.le ⟨Sum.inr z, rfl⟩
      have h2 := hχ (j₂ w)
      simp only [hf, h1]
      rcases h2.1.eq_or_lt with h3 | h3
      · rw [← h3]
        norm_num
      · nlinarith [mul_pos h3 hg0, h2.2]
    · rw [hfW _ hw, h1]
      norm_num
  have hneg : ∀ x ∉ range j₂, f x < 1 / 2 := by
    intro x hx
    have h1 : σ x = -(1 / 2) := if_neg hx
    by_cases hw : x ∈ W ∩ (𝓡∂ (m + 1)).interior X.carrier
    · have hg0 : g x < 0 := not_le.1 fun h0 => hx ((hWg _ hw.1).2 h0)
      have h2 := hχ x
      simp only [hf, h1]
      rcases h2.1.eq_or_lt with h3 | h3
      · rw [← h3]
        norm_num
      · nlinarith [mul_neg_of_pos_of_neg h3 hg0, h2.2]
    · rw [hfW _ hw, h1]
      norm_num
  have hzero : ∀ x ∈ S, f x = 1 / 2 := by
    intro x hx
    rw [hfO x (hSO hx)]
    obtain ⟨b, hb, rfl⟩ := hx
    rw [(hgB b hb).1, add_zero]
  have hmem : ∀ x, f x = 1 / 2 → x ∈ S := fun x hx => by
    by_contra hxS
    by_cases hr : x ∈ range j₂
    · exact (hpos x hr hxS).ne' hx
    · exact (hneg x hr).ne hx
  have hbd : ∀ x ∈ range (Sum.elim X.inEnd X.outEnd), x ∉ W ∩ (𝓡∂ (m + 1)).interior X.carrier :=
    fun x hx hw => ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hw.2
      (X.range_sumElim_ends.le hx)
  refine ⟨f, fun x => ?_, fun x => ?_, fun z => ?_, fun x hx hcrit => ?_, ?_, ?_⟩
  · by_cases hxS : x ∈ S
    · have h1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun y => 1 / 2 + g y := contMDiff_const.add hg
      refine (h1 x).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds (hSO hxS)] with y hy using hfO y hy
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, σ =ᶠ[𝓝 x] fun _ => c := by
        by_cases hr : x ∈ range j₂
        · refine ⟨1 / 2, ?_⟩
          filter_upwards [(isCompact_range j₁.continuous).isClosed.isOpen_compl.mem_nhds
            fun h1 => hxS ((hSr x).2 ⟨h1, hr⟩)] with y hy
          exact if_pos ((hu ▸ mem_univ y : y ∈ range j₁ ∪ range j₂).resolve_left hy)
        · refine ⟨-(1 / 2), ?_⟩
          filter_upwards [(isCompact_range j₂.continuous).isClosed.isOpen_compl.mem_nhds hr]
            with y hy using if_neg hy
      have h1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞
          fun y => 1 / 2 + χ y * g y + (1 - χ y) * c :=
        (contMDiff_const.add (χ.contMDiff.mul hg)).add
          ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const)
      refine (h1 x).congr_of_eventuallyEq ?_
      filter_upwards [hc] with y hy
      simp only [hf, hy]
  · rw [hfW (X.inEnd x) (hbd _ ⟨Sum.inl x, rfl⟩), ← hin x]
    have h1 : σ (j₁ (W₁.inEnd x)) = -(1 / 2) := if_neg fun ⟨w, hw⟩ => by
      obtain ⟨y, hy, -⟩ := (he _ _).1 hw.symm
      exact W₁.inCollar_ne_outCollar _ _ hy.symm
    rw [h1]
    norm_num
  · rw [hfW (X.outEnd z) (hbd _ ⟨Sum.inr z, rfl⟩), ← hout z]
    have h1 : σ (j₂ (W₂.outEnd z)) = 1 / 2 := if_pos (mem_range_self _)
    rw [h1]
    norm_num
  · obtain ⟨b, hb, rfl⟩ := hmem x hx
    have h1 : f =ᶠ[𝓝 (j₂ b)] fun y => 1 / 2 + g y := by
      filter_upwards [hO.mem_nhds (hSO (mem_image_of_mem j₂ hb))] with y hy using hfO y hy
    refine (hgB b hb).2 ?_
    have h2 := h1.mfderiv_eq (I := 𝓡∂ (m + 1)) (I' := 𝓘(ℝ, ℝ))
    have h3 := ((hg (j₂ b)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (hasMFDerivAt_const (1 / 2 : ℝ) (j₂ b)).add h3
    exact (zero_add _).symm.trans (h4.mfderiv.symm.trans (h2.symm.trans hcrit.2))
  · ext x
    refine ⟨fun h1 => ?_, fun h1 => by_contra fun h2 => ?_⟩
    · by_cases hr : x ∈ range j₂
      · exact (hzero x ((hSr x).2 ⟨h1, hr⟩)).le
      · exact (hneg x hr).le
    · exact (hpos x ((hu ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).resolve_left h2)
        fun h3 => h2 ((hSr x).1 h3).1).not_ge h1
  · ext x
    refine ⟨fun h1 => ?_, fun h1 => by_contra fun h2 => (hneg x h2).not_ge h1⟩
    by_cases hxS : x ∈ S
    · exact (hzero x hxS).ge
    · exact (hpos x h1 hxS).le

/-- **Gluings are unique**: a gluing without collars is the gluing with collars. -/
theorem equiv_glue (h : (ofBordism W₁).IsGluing (ofBordism W₂) (ofBordism X) j₁ j₂) :
    X.Equiv (BordismB.glue W₁ W₂) := by
  obtain ⟨f, hf, h0, h1, hreg, hr₁, hr₂⟩ := h.exists_height
  obtain ⟨hi₁, hi₂, hu, he⟩ := h.injective_and_cover
  obtain ⟨L, A, B, a, b, hab, ⟨ha, had⟩, ⟨hb, hbd⟩, ⟨hao, hbo⟩, ⟨har, hbr⟩, ⟨hain, hbout, hseam⟩,
    hval⟩ := BordismB.exists_cut_of_regular_level f hf h0 h1 (by norm_num) (by norm_num) hreg
  have hs₁ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ := h.contMDiff_left
  have hs₂ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ := h.contMDiff_right
  have hp₁ : W₁.orientation.Preserves X.orientation j₁ := h.preserves_left
  have hp₂ : W₂.orientation.Preserves X.orientation j₂ := h.preserves_right
  obtain ⟨θ₁, hθ₁⟩ := EmbeddedPiece.exists_diffeomorph_of_range_eq hs₁ hi₁
    (bijective_mfderiv_of_preserves hp₁) ha hab.injective_left (bijective_mfderiv_of_preserves hao)
    (hr₁.trans har.symm)
  obtain ⟨θ₂, hθ₂⟩ := EmbeddedPiece.exists_diffeomorph_of_range_eq hs₂ hi₂
    (bijective_mfderiv_of_preserves hp₂) hb hab.injective_right (bijective_mfderiv_of_preserves hbo)
    (hr₂.trans hbr.symm)
  have hθo₁ : W₁.orientation.Preserves A.orientation θ₁ :=
    Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      Orientation.PreservesAt.of_comp_left (Orientation.preserves_iff_forall_preservesAt.1 hao _)
        ((funext hθ₁ : a ∘ θ₁ = j₁) ▸ Orientation.preserves_iff_forall_preservesAt.1 hp₁ x)
        (ha.mdifferentiable (by simp) _) (θ₁.mdifferentiable (by simp) x)
  have hθo₂ : W₂.orientation.Preserves B.orientation θ₂ :=
    Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      Orientation.PreservesAt.of_comp_left (Orientation.preserves_iff_forall_preservesAt.1 hbo _)
        ((funext hθ₂ : b ∘ θ₂ = j₂) ▸ Orientation.preserves_iff_forall_preservesAt.1 hp₂ x)
        (hb.mdifferentiable (by simp) _) (θ₂.mdifferentiable (by simp) x)
  -- the two middle ends
  have hrange : range (θ₁ ∘ W₁.outEnd) = range A.outEnd := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      have h2 : a (θ₁ (W₁.outEnd y)) = b (θ₂ (W₂.inEnd y)) := by
        rw [hθ₁, hθ₂]
        exact (he _ _).2 ⟨y, rfl, rfl⟩
      obtain ⟨l, hl, -⟩ := (hab.eq_iff _ _).1 h2
      exact ⟨l, hl.symm⟩
    · rintro ⟨l, rfl⟩
      have h2 : j₁ (θ₁.symm (A.outEnd l)) = j₂ (θ₂.symm (B.inEnd l)) := by
        rw [← hθ₁, ← hθ₂, θ₁.apply_symm_apply, θ₂.apply_symm_apply]
        exact hseam l
      obtain ⟨y, hy, -⟩ := (he _ _).1 h2
      exact ⟨y, by rw [comp_apply, hy, θ₁.apply_symm_apply]⟩
  obtain ⟨e, he'⟩ := Manifold.exists_diffeomorph_of_range_eq (I := 𝓡∂ (m + 1))
    (ι := θ₁ ∘ W₁.outEnd) (ι' := A.outEnd) (θ₁.contMDiff.comp W₁.contMDiff_outEnd)
    A.contMDiff_outEnd
    (θ₁.toHomeomorph.isEmbedding.comp W₁.isClosedEmbedding_outCollar_zero.isEmbedding)
    A.isClosedEmbedding_outCollar_zero.isEmbedding (fun z => by
      rw [mfderiv_comp z (θ₁.mdifferentiable (by simp) _)
        (W₁.contMDiff_outEnd.mdifferentiable (by simp) z)]
      exact (bijective_mfderiv_of_preserves hθo₁ _).1.comp (W₁.injective_mfderiv_outEnd z))
    A.injective_mfderiv_outEnd hrange
  have heo : N.orientation.Preserves L.orientation e :=
    BordismB.preserves_of_outEnd_comp_eq θ₁ hθo₁ e fun y => (he' y).symm
  have heo' : L.orientation.Preserves N.orientation e.symm :=
    Orientation.Preserves.of_inverse heo e.apply_symm_apply (e.mdifferentiable (by simp))
      (e.symm.mdifferentiable (by simp))
  have hW₁ : W₁.Equiv (A.relabelOut e.symm heo') := by
    refine BordismB.equiv_of_boundary θ₁ hθo₁ (fun x => hab.injective_left ?_) fun y => ?_
    · exact (hθ₁ _).trans ((h.left_inEnd x).trans (hain x).symm)
    · exact (he' y).symm
  have hW₂ : W₂.Equiv (B.relabelIn e heo) := by
    refine BordismB.equiv_of_boundary θ₂ hθo₂ (fun y => hab.injective_right ?_) fun z =>
      hab.injective_right ?_
    · refine (hθ₂ _).trans (((he _ _).2 ⟨y, rfl, rfl⟩).symm.trans ((hθ₁ _).symm.trans ?_))
      exact (congrArg a (he' y).symm).trans (hseam (e y))
    · exact (hθ₂ _).trans ((h.right_outEnd z).trans (hbout z).symm)
  have hB : ∀ (B' : BordismB L P) (b' : B'.carrier → X.carrier), B' = B → HEq b' b →
      BordismB.IsGluing A B' X a b' := by
    rintro _ _ rfl h'
    rwa [eq_of_heq h']
  have hX : BordismB.IsGluing (A.relabelOut e.symm heo') (B.relabelIn e heo) X a b :=
    (BordismB.IsGluing.relabelOut_left_iff e.symm heo').2
      (hB ((B.relabelIn e heo).relabelIn e.symm heo') b
        (BordismB.relabelIn_relabelIn_symm B e heo heo') HEq.rfl)
  exact hX.equiv_of_equiv (BordismB.isGluing_glue W₁ W₂) hW₁.symm hW₂.symm

end IsGluing

/-- **Collared gluings are the gluings of the source**: a collared bordism is, without its collars,
glued from two others exactly when the collars can be made to fit. -/
theorem exists_isGluing_iff {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} :
    (∃ j₁ j₂, (ofBordism W₁).IsGluing (ofBordism W₂) (ofBordism X) j₁ j₂) ↔
      ∃ j₁ j₂, BordismB.IsGluing W₁ W₂ X j₁ j₂ :=
  ⟨fun ⟨_, _, h⟩ => (BordismB.isGluing_glue W₁ W₂).congr (BordismB.Equiv.refl W₁)
    (BordismB.Equiv.refl W₂) h.equiv_glue.symm, fun ⟨_, _, h⟩ => ⟨_, _, isGluing_of_isGluing h⟩⟩

/-- **Two composable bordisms can be glued.** -/
theorem exists_isGluing (V₁ : UncollaredBordism M N) (V₂ : UncollaredBordism N P) :
    ∃ (X : UncollaredBordism M P) (j₁ : C(V₁.carrier, X.carrier)) (j₂ : C(V₂.carrier, X.carrier)),
      V₁.IsGluing V₂ X j₁ j₂ := by
  obtain ⟨W₁, rfl⟩ := V₁.exists_ofBordism_eq
  obtain ⟨W₂, rfl⟩ := V₂.exists_ofBordism_eq
  exact ⟨_, _, _, isGluing_of_isGluing (BordismB.isGluing_glue W₁ W₂)⟩

/-- **The smooth structure of a gluing is unique up to diffeomorphism**: gluings of equivalent
bordisms are equivalent. -/
theorem IsGluing.equivalent {V₁ V₁' : UncollaredBordism M N} {V₂ V₂' : UncollaredBordism N P}
    {X X' : UncollaredBordism M P} {j₁ : C(V₁.carrier, X.carrier)} {j₂ : C(V₂.carrier, X.carrier)}
    {j₁' : C(V₁'.carrier, X'.carrier)} {j₂' : C(V₂'.carrier, X'.carrier)}
    (h : V₁.IsGluing V₂ X j₁ j₂) (h' : V₁'.IsGluing V₂' X' j₁' j₂') (h₁ : V₁.Equivalent V₁')
    (h₂ : V₂.Equivalent V₂') : X.Equivalent X' := by
  obtain ⟨W₁, rfl⟩ := V₁.exists_ofBordism_eq
  obtain ⟨W₂, rfl⟩ := V₂.exists_ofBordism_eq
  obtain ⟨W₁', rfl⟩ := V₁'.exists_ofBordism_eq
  obtain ⟨W₂', rfl⟩ := V₂'.exists_ofBordism_eq
  obtain ⟨Y, rfl⟩ := X.exists_ofBordism_eq
  obtain ⟨Y', rfl⟩ := X'.exists_ofBordism_eq
  exact ofBordism_equivalent_iff.2 (h.equiv_glue.trans
    (((BordismB.isGluing_glue W₁ W₂).equiv_of_equiv (BordismB.isGluing_glue W₁' W₂')
      (ofBordism_equivalent_iff.1 h₁) (ofBordism_equivalent_iff.1 h₂)).trans h'.equiv_glue.symm))

end UncollaredBordism

end Checks
