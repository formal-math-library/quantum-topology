/-
Putting back a properly embedded flat plane costs only one small square of it.
-/
import Canon.Lemmas.CassonGordon.SliceCover.DirectedHomology
import Canon.Lemmas.CassonGordon.SliceCover.PlaneTube
import Canon.Lemmas.SingularHomology.CoverSquareIso
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Putting back a flat plane

Let `f` be a closed embedding of the plane in a space `X` with flat charts along its image `Z`.
Then `Zᶜ ∪ f(R) → X` is bijective on homology, with any coefficients, for every open rectangle
`R`: over small rectangles the tubes are contractible, two overlapping rectangles are glued by
Mayer–Vietoris, and the plane is the union of its squares.  So `X` differs from the complement
of `Z` by one contractible tube, glued along a punctured tube.  This replaces the Thom
isomorphism and needs no tubular neighbourhood.

## Main results

* `CassonGordon.bijective_incl_planeAdjoin_rect`: nested rectangles.
* `CassonGordon.bijective_incl_planeAdjoin_univ`: a rectangle and the whole plane.
-/

open Set Metric TopManifold Topology SingularHomology

universe v

namespace CassonGordon

variable {R : Type v} [CommRing R] (M : ModuleCat.{0} R)

section Maps

variable {X : Type} [TopologicalSpace X] {A B C : Set X}

/-- Composites of inclusions bijective on homology. -/
theorem bijective_incl_trans (h₁ : A ⊆ B) (h₂ : B ⊆ C) (k : ℕ)
    (b₁ : Function.Bijective (subspaceHomologyIncl M h₁ k))
    (b₂ : Function.Bijective (subspaceHomologyIncl M h₂ k)) :
    Function.Bijective (subspaceHomologyIncl M (h₁.trans h₂) k) := by
  have e : ⇑(subspaceHomologyIncl M (h₁.trans h₂) k) =
      subspaceHomologyIncl M h₂ k ∘ subspaceHomologyIncl M h₁ k :=
    funext fun x => (subspaceHomologyIncl_incl M h₁ h₂ k x).symm
  exact e ▸ b₂.comp b₁

/-- The outer inclusion is bijective if the composite and the inner one are. -/
theorem bijective_incl_of_trans_left (h₁ : A ⊆ B) (h₂ : B ⊆ C) (k : ℕ)
    (b₁ : Function.Bijective (subspaceHomologyIncl M h₁ k))
    (b : Function.Bijective (subspaceHomologyIncl M (h₁.trans h₂) k)) :
    Function.Bijective (subspaceHomologyIncl M h₂ k) := by
  have e : ⇑(subspaceHomologyIncl M (h₁.trans h₂) k) =
      subspaceHomologyIncl M h₂ k ∘ subspaceHomologyIncl M h₁ k :=
    funext fun x => (subspaceHomologyIncl_incl M h₁ h₂ k x).symm
  exact (Function.Bijective.of_comp_iff _ b₁).1 (e ▸ b)

/-- The inner inclusion is bijective if the composite and the outer one are. -/
theorem bijective_incl_of_trans_right (h₁ : A ⊆ B) (h₂ : B ⊆ C) (k : ℕ)
    (b₂ : Function.Bijective (subspaceHomologyIncl M h₂ k))
    (b : Function.Bijective (subspaceHomologyIncl M (h₁.trans h₂) k)) :
    Function.Bijective (subspaceHomologyIncl M h₁ k) := by
  have e : ⇑(subspaceHomologyIncl M (h₁.trans h₂) k) =
      subspaceHomologyIncl M h₂ k ∘ subspaceHomologyIncl M h₁ k :=
    funext fun x => (subspaceHomologyIncl_incl M h₁ h₂ k x).symm
  exact (Function.Bijective.of_comp_iff' b₂ _).1 (e ▸ b)

/-- An inclusion of a set in itself is bijective on homology. -/
theorem bijective_incl_of_eq (h : A = B) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M h.subset k) := by
  subst h
  show Function.Bijective (subspaceHomologyMap M (ContinuousMap.id X) _ k)
  rw [subspaceHomologyMap_id]
  exact Function.bijective_id

end Maps

/-- Induction on intervals: a property of short intervals that passes to the union of two
overlapping ones holds of every interval. -/
theorem interval_induction {P : ℝ → ℝ → Prop} {a₀ b₀ δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ a b, a₀ ≤ a → a < b → b ≤ b₀ → b - a ≤ δ → P a b)
    (hglue : ∀ a y x b, a₀ ≤ a → a < y → y < x → x < b → b ≤ b₀ → P a x → P y b → P a b)
    {a b : ℝ} (ha : a₀ ≤ a) (hab : a < b) (hb : b ≤ b₀) : P a b := by
  suffices h : ∀ (n : ℕ) a b, a₀ ≤ a → a < b → b ≤ b₀ → b - a ≤ δ + n * (δ / 2) → P a b by
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (δ / 2))
    refine h n a b ha hab hb ?_
    rw [div_le_iff₀ (half_pos hδ)] at hn
    linarith
  intro n
  induction n with
  | zero => exact fun a b ha hab hb hl => hsmall a b ha hab hb (by simpa using hl)
  | succ n ih =>
    intro a b ha hab hb hl
    by_cases hl' : b - a ≤ δ
    · exact hsmall a b ha hab hb hl'
    · push_cast at hl
      exact hglue a (b - δ) (b - δ / 2) b ha (by linarith) (by linarith) (by linarith) hb
        (ih a _ ha (by linarith) (by linarith) (by linarith))
        (hsmall _ b (by linarith) (by linarith) hb (by linarith))

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X}

/-- An open rectangle of the plane. -/
def openRect (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

theorem isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) := isOpen_Ioo.prod isOpen_Ioo

theorem convex_openRect (a b c d : ℝ) : Convex ℝ (openRect a b c d) :=
  (convex_Ioo a b).prod (convex_Ioo c d)

theorem openRect_mono {a b c d a' b' c' d' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hc : c ≤ c')
    (hd : d' ≤ d) : openRect a' b' c' d' ⊆ openRect a b c d :=
  prod_mono (Ioo_subset_Ioo ha hb) (Ioo_subset_Ioo hc hd)

theorem openRect_nonempty {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (openRect a b c d).Nonempty :=
  (nonempty_Ioo.2 hab).prod (nonempty_Ioo.2 hcd)

/-- Putting back a rectangle does to homology what putting back any rectangle inside it does. -/
def IsRectStable (f : ℝ × ℝ → X) (a b c d : ℝ) : Prop :=
  ∀ a' b' c' d' (h : openRect a' b' c' d' ⊆ openRect a b c d), a' < b' → c' < d' → ∀ k,
    Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f) h) k)

/-- Two open pieces whose overlap is bijective on homology into each are bijective on homology
into their union. -/
theorem bijective_incl_planeAdjoin_union (hf : IsClosedEmbedding f) {W₁ W₂ S : Set (ℝ × ℝ)}
    (h₁ : IsOpen W₁) (h₂ : IsOpen W₂) (hS : W₁ ∪ W₂ = S)
    (b : ∀ k, Function.Bijective (subspaceHomologyIncl M
      (planeAdjoin_mono (f := f) (inter_subset_right : W₁ ∩ W₂ ⊆ W₂)) k)) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M
      (planeAdjoin_mono (f := f) (subset_union_left.trans hS.subset : W₁ ⊆ S)) k) := by
  have sq : IsCoverSquare (planeAdjoin f (W₁ ∩ W₂)) (planeAdjoin f W₁) (planeAdjoin f W₂)
      (planeAdjoin f S) :=
    ⟨isOpen_planeAdjoin hf h₁, isOpen_planeAdjoin hf h₂, planeAdjoin_inter hf.injective _ _,
      (planeAdjoin_union _ _).trans (congrArg _ hS)⟩
  exact sq.bijective_incl_left_subset M b k

/-- Near each point all rectangles are stable. -/
theorem exists_forall_isRectStable (hf : IsClosedEmbedding f) (q : ℝ × ℝ)
    (h : HasFlatChartAt 4 2 (range f) (f q)) :
    ∃ δ > 0, ∀ a b c d, openRect a b c d ⊆ ball q δ → IsRectStable M f a b c d := by
  obtain ⟨δ, hδ, hB⟩ := exists_isAcyclic_planeTube M hf q h
  refine ⟨δ, hδ, fun a b c d hS a' b' c' d' hT hab hcd k => ?_⟩
  set S := openRect a b c d
  set T := openRect a' b' c' d'
  have hTne : T.Nonempty := openRect_nonempty hab hcd
  obtain ⟨B, hBo, hBZ, hBa, hBW⟩ := hB S hS (isOpen_openRect _ _ _ _) (convex_openRect _ _ _ _)
    (hTne.mono hT)
  have sq : IsCoverSquare (B ∩ planeAdjoin f T) (planeAdjoin f T) B (planeAdjoin f S) := by
    refine ⟨isOpen_planeAdjoin hf (isOpen_openRect _ _ _ _), hBo, inter_comm _ _, ?_⟩
    ext x
    by_cases hx : x ∈ range f
    · constructor
      · rintro (h' | h')
        · exact planeAdjoin_mono hT h'
        · exact Or.inr (hBZ ▸ ⟨h', hx⟩)
      · rintro (h' | h')
        · exact absurd hx h'
        · exact Or.inr ((hBZ.symm ▸ h' : x ∈ B ∩ range f)).1
    · exact iff_of_true (Or.inl (Or.inl hx)) (Or.inl hx)
  exact sq.bijective_incl_left_subset M (fun j => bijective_incl_of_isAcyclic M sq.subset_right
    (hBW T hT (convex_openRect _ _ _ _) hTne) hBa j) k

/-- Overlapping stable rectangles side by side make a stable rectangle. -/
theorem IsRectStable.glue_fst (hf : IsClosedEmbedding f) {a y x b c d : ℝ} (hay : a < y)
    (hyx : y < x) (hxb : x < b) (h₁ : IsRectStable M f a x c d)
    (h₂ : IsRectStable M f y b c d) : IsRectStable M f a b c d := by
  intro a' b' c' d' hT hab hcd k
  have hTab : Ioo a' b' ⊆ Ioo a b ∧ Ioo c' d' ⊆ Ioo c d :=
    ((prod_subset_prod_iff).1 hT).resolve_right (by
      rw [Ioo_eq_empty_iff, Ioo_eq_empty_iff]
      push Not
      exact ⟨hab, hcd⟩)
  obtain ⟨ha', hb'⟩ := (Ioo_subset_Ioo_iff hab).1 hTab.1
  obtain ⟨hc', hd'⟩ := (Ioo_subset_Ioo_iff hcd).1 hTab.2
  have hcd₀ : c < d := lt_of_le_of_lt hc' (lt_of_lt_of_le hcd hd')
  -- the union of the two halves
  have hunion : ∀ {a₁ y₁ x₁ b₁ : ℝ} (c₁ d₁ : ℝ), a₁ ≤ y₁ → y₁ < x₁ → x₁ ≤ b₁ →
      openRect a₁ x₁ c₁ d₁ ∪ openRect y₁ b₁ c₁ d₁ = openRect a₁ b₁ c₁ d₁ := by
    intro a₁ y₁ x₁ b₁ c₁ d₁ h1 h2 h3
    rw [openRect, openRect, openRect, ← union_prod, Ioo_union_Ioo' h2 (by linarith),
      min_eq_left h1, max_eq_right h3]
  -- both halves of a rectangle are bijective on homology into it
  have hhalf : ∀ (a₁ b₁ c₁ d₁ : ℝ) (h1 : a₁ < y) (h3 : x < b₁),
      a ≤ a₁ → b₁ ≤ b → c ≤ c₁ → d₁ ≤ d → c₁ < d₁ → ∀ j,
      Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f)
        (openRect_mono le_rfl h3.le le_rfl le_rfl :
          openRect a₁ x c₁ d₁ ⊆ openRect a₁ b₁ c₁ d₁)) j) ∧
      Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f)
        (openRect_mono h1.le le_rfl le_rfl le_rfl :
          openRect y b₁ c₁ d₁ ⊆ openRect a₁ b₁ c₁ d₁)) j) := by
    intro a₁ b₁ c₁ d₁ h1 h3 haa hbb hcc hdd hcd₁ j
    have hC : openRect a₁ x c₁ d₁ ∩ openRect y b₁ c₁ d₁ = openRect y x c₁ d₁ := by
      rw [openRect, openRect, openRect, prod_inter_prod, Ioo_inter_Ioo, Ioo_inter_Ioo, sup_idem,
        inf_idem, max_eq_right h1.le, min_eq_left h3.le]
    have sub₁ : ∀ i, Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f)
        (openRect_mono h1.le le_rfl le_rfl le_rfl : openRect y x c₁ d₁ ⊆ openRect a₁ x c₁ d₁)) i) :=
      fun i => bijective_incl_of_trans_right M _
        (planeAdjoin_mono (openRect_mono haa le_rfl hcc hdd)) i
        (h₁ _ _ _ _ (openRect_mono haa le_rfl hcc hdd) (h1.trans hyx) hcd₁ i)
        (h₁ _ _ _ _ (openRect_mono hay.le le_rfl hcc hdd) hyx hcd₁ i)
    have sub₂ : ∀ i, Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f)
        (openRect_mono le_rfl h3.le le_rfl le_rfl : openRect y x c₁ d₁ ⊆ openRect y b₁ c₁ d₁)) i) :=
      fun i => bijective_incl_of_trans_right M _
        (planeAdjoin_mono (openRect_mono le_rfl hbb hcc hdd)) i
        (h₂ _ _ _ _ (openRect_mono le_rfl hbb hcc hdd) (hyx.trans h3) hcd₁ i)
        (h₂ _ _ _ _ (openRect_mono le_rfl hxb.le hcc hdd) hyx hcd₁ i)
    refine ⟨bijective_incl_planeAdjoin_union M hf (isOpen_openRect _ _ _ _)
      (isOpen_openRect _ _ _ _) (hunion c₁ d₁ h1.le hyx h3.le) (fun i => ?_) j,
      bijective_incl_planeAdjoin_union M hf (isOpen_openRect _ _ _ _)
      (isOpen_openRect _ _ _ _) ((union_comm _ _).trans (hunion c₁ d₁ h1.le hyx h3.le))
        (fun i => ?_) j⟩
    · exact bijective_incl_trans M (planeAdjoin_mono hC.subset) _ i
        (bijective_incl_of_eq M (congrArg _ hC) i) (sub₂ i)
    · exact bijective_incl_trans M (planeAdjoin_mono ((inter_comm _ _).trans hC).subset) _ i
        (bijective_incl_of_eq M (congrArg _ ((inter_comm _ _).trans hC)) i) (sub₁ i)
  by_cases hbx : b' ≤ x
  · exact bijective_incl_trans M (planeAdjoin_mono (openRect_mono ha' hbx hc' hd'))
      (planeAdjoin_mono (openRect_mono le_rfl hxb.le le_rfl le_rfl)) k
      (h₁ _ _ _ _ (openRect_mono ha' hbx hc' hd') hab hcd k)
      (hhalf a b c d hay hxb le_rfl le_rfl le_rfl le_rfl hcd₀ k).1
  push Not at hbx
  by_cases hay' : y ≤ a'
  · exact bijective_incl_trans M (planeAdjoin_mono (openRect_mono hay' hb' hc' hd'))
      (planeAdjoin_mono (openRect_mono hay.le le_rfl le_rfl le_rfl)) k
      (h₂ _ _ _ _ (openRect_mono hay' hb' hc' hd') hab hcd k)
      (hhalf a b c d hay hxb le_rfl le_rfl le_rfl le_rfl hcd₀ k).2
  push Not at hay'
  exact bijective_incl_of_trans_left M
    (planeAdjoin_mono (openRect_mono le_rfl hbx.le le_rfl le_rfl)) (planeAdjoin_mono hT) k
    (hhalf a' b' c' d' hay' hbx ha' hb' hc' hd' hcd k).1
    (bijective_incl_trans M (planeAdjoin_mono (openRect_mono ha' le_rfl hc' hd'))
      (planeAdjoin_mono (openRect_mono le_rfl hxb.le le_rfl le_rfl)) k
      (h₁ _ _ _ _ (openRect_mono ha' le_rfl hc' hd') (hay'.trans hyx) hcd k)
      (hhalf a b c d hay hxb le_rfl le_rfl le_rfl le_rfl hcd₀ k).1)

theorem preimage_swap_openRect (a b c d : ℝ) :
    Prod.swap '' openRect a b c d = openRect c d a b :=
  image_swap_prod _ _

omit [TopologicalSpace X] in
theorem planeAdjoin_comp_swap (W : Set (ℝ × ℝ)) :
    planeAdjoin (f ∘ Prod.swap) W = planeAdjoin f (Prod.swap '' W) := by
  rw [planeAdjoin, planeAdjoin, range_comp, Prod.swap_surjective.range_eq, image_univ, image_comp]

/-- Stability of rectangles is symmetric in the two coordinates. -/
theorem isRectStable_comp_swap {a b c d : ℝ} :
    IsRectStable M (f ∘ Prod.swap) a b c d ↔ IsRectStable M f c d a b := by
  have key : ∀ a b c d a' b' c' d' (h : openRect a' b' c' d' ⊆ openRect a b c d)
      (h' : openRect c' d' a' b' ⊆ openRect c d a b) (k : ℕ),
      Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f ∘ Prod.swap) h) k) ↔
      Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f) h') k) := by
    intro a b c d a' b' c' d' h h' k
    have e₁ : planeAdjoin (f ∘ Prod.swap) (openRect a' b' c' d') =
        planeAdjoin f (openRect c' d' a' b') := by
      rw [planeAdjoin_comp_swap, preimage_swap_openRect]
    have e₂ : planeAdjoin (f ∘ Prod.swap) (openRect a b c d) =
        planeAdjoin f (openRect c d a b) := by
      rw [planeAdjoin_comp_swap, preimage_swap_openRect]
    constructor
    · intro hb
      exact bijective_incl_of_trans_left M e₁.subset (planeAdjoin_mono h') k
        (bijective_incl_of_eq M e₁ k)
        (bijective_incl_trans M _ e₂.subset k hb (bijective_incl_of_eq M e₂ k))
    · intro hb
      exact bijective_incl_of_trans_right M (planeAdjoin_mono h) e₂.subset k
        (bijective_incl_of_eq M e₂ k)
        (bijective_incl_trans M e₁.subset _ k (bijective_incl_of_eq M e₁ k) hb)
  have flip : ∀ {a b c d a' b' c' d' : ℝ}, openRect a' b' c' d' ⊆ openRect a b c d →
      openRect c' d' a' b' ⊆ openRect c d a b := fun h =>
    (preimage_swap_openRect _ _ _ _).symm.subset.trans
      ((image_mono h).trans (preimage_swap_openRect _ _ _ _).subset)
  exact ⟨fun H c' d' a' b' h hcd hab k =>
      (key _ _ _ _ _ _ _ _ (flip h) h k).1 (H _ _ _ _ (flip h) hab hcd k),
    fun H a' b' c' d' h hab hcd k =>
      (key _ _ _ _ _ _ _ _ h (flip h) k).2 (H _ _ _ _ (flip h) hcd hab k)⟩

/-- Overlapping stable rectangles one above the other make a stable rectangle. -/
theorem IsRectStable.glue_snd (hf : IsClosedEmbedding f) {a b c y x d : ℝ} (hcy : c < y)
    (hyx : y < x) (hxd : x < d) (h₁ : IsRectStable M f a b c x)
    (h₂ : IsRectStable M f a b y d) : IsRectStable M f a b c d :=
  (isRectStable_comp_swap M).1 (IsRectStable.glue_fst M
    (hf.comp (Homeomorph.prodComm ℝ ℝ).isClosedEmbedding) hcy hyx hxd
    ((isRectStable_comp_swap M).2 h₁) ((isRectStable_comp_swap M).2 h₂))

variable (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))

include hf hflat in
/-- **All rectangles are stable.** -/
theorem isRectStable (a b c d : ℝ) : IsRectStable M f a b c d := by
  intro a' b' c' d' hT hab hcd k
  have hsub := ((prod_subset_prod_iff).1 hT).resolve_right (by
      rw [Ioo_eq_empty_iff, Ioo_eq_empty_iff]
      push Not
      exact ⟨hab, hcd⟩)
  have hab₀ : a < b := nonempty_Ioo.1 ((nonempty_Ioo.2 hab).mono hsub.1)
  have hcd₀ : c < d := nonempty_Ioo.1 ((nonempty_Ioo.2 hcd).mono hsub.2)
  choose δ hδ hst using fun q => exists_forall_isRectStable M hf q (hflat q)
  obtain ⟨ε, hε, hcov⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc c d))
    (c := fun q => ball q (δ q)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hδ x)⟩)
  refine interval_induction (P := fun u v => IsRectStable M f u v c d) (half_pos hε)
    (fun u v hu huv hv hl => ?_)
    (fun u y x v _ h1 h2 h3 _ hP hQ => IsRectStable.glue_fst M hf h1 h2 h3 hP hQ)
    le_rfl hab₀ le_rfl a' b' c' d' hT hab hcd k
  refine interval_induction (P := fun s t => IsRectStable M f u v s t) (half_pos hε)
    (fun s t hs hst' ht hl' => ?_)
    (fun s y x t _ h1 h2 h3 _ hP hQ => IsRectStable.glue_snd M hf h1 h2 h3 hP hQ)
    le_rfl hcd₀ le_rfl
  obtain ⟨q, hq⟩ := hcov (u, s) ⟨⟨hu, huv.le.trans hv⟩, hs, hst'.le.trans ht⟩
  refine hst q u v s t (subset_trans ?_ hq)
  rintro ⟨p₁, p₂⟩ ⟨⟨hp1, hp2⟩, hp3, hp4⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

include hf hflat in
/-- Nested rectangles: putting back the larger changes no homology. -/
theorem bijective_incl_planeAdjoin_rect {a b c d a' b' c' d' : ℝ}
    (h : openRect a' b' c' d' ⊆ openRect a b c d) (hab : a' < b') (hcd : c' < d') (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M (planeAdjoin_mono (f := f) h) k) :=
  isRectStable M hf hflat a b c d a' b' c' d' h hab hcd k

include hf hflat in
/-- **Putting back a flat plane.**  For an open rectangle `R` the inclusion of `Zᶜ ∪ f(R)` in the
whole space is bijective on homology. -/
theorem bijective_incl_planeAdjoin_univ {a b c d : ℝ} (hab : a < b) (hcd : c < d) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M
      (subset_univ (planeAdjoin f (openRect a b c d))) k) := by
  let W : ℕ → Set (ℝ × ℝ) := fun n => openRect (a - n) (b + n) (c - n) (d + n)
  have hW : Monotone W := fun m n h => by
    have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact openRect_mono (by linarith) (by linarith) (by linarith) (by linarith)
  have h0 : ∀ n, openRect a b c d ⊆ W n := fun n => by
    have h' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact openRect_mono (by linarith) (by linarith) (by linarith) (by linarith)
  let U : ℕ → Set X := fun n => planeAdjoin f (W n)
  have hdir : Directed (· ⊆ ·) U :=
    (monotone_nat_of_le_succ fun n => planeAdjoin_mono (hW (Nat.le_succ n))).directed_le
  have hU : ⋃ n, U n = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range f
    · obtain ⟨⟨p, q⟩, rfl⟩ := hx
      obtain ⟨n, hn⟩ := exists_nat_gt (|p - a| + |p - b| + |q - c| + |q - d|)
      have := le_abs_self (p - b)
      have := neg_abs_le (p - a)
      have := le_abs_self (q - d)
      have := neg_abs_le (q - c)
      have := abs_nonneg (p - a)
      have := abs_nonneg (p - b)
      have := abs_nonneg (q - c)
      have := abs_nonneg (q - d)
      exact mem_iUnion.2 ⟨n, Or.inr ⟨(p, q),
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩⟩
    · exact mem_iUnion.2 ⟨0, Or.inl hx⟩
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_planeAdjoin hf (isOpen_openRect _ _ _ _)
  have hbij : ∀ n, Function.Bijective (subspaceHomologyIncl M
      (planeAdjoin_mono (f := f) (h0 n)) k) :=
    fun n => bijective_incl_planeAdjoin_rect M hf hflat (h0 n) hab hcd k
  have hsub : planeAdjoin f (openRect a b c d) ⊆ ⋃ n, U n :=
    (planeAdjoin_mono (h0 0)).trans (subset_iUnion U 0)
  refine bijective_incl_trans M hsub hU.subset k ⟨?_, fun α => ?_⟩ (bijective_incl_of_eq M hU k)
  · refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
    obtain ⟨m, hm, hm0⟩ := exists_map_subspaceInclusion_eq_zero.{0, v, 0} M U hdir hUo
      (W := planeAdjoin f (openRect a b c d)) (m₀ := 0) (planeAdjoin_mono (h0 0)) k α
      (by rw [← subspaceHomologyIncl_eq]; exact hα)
    rw [← subspaceHomologyIncl_eq] at hm0
    exact (hbij m).1 (hm0.trans (map_zero _).symm)
  · obtain ⟨m, β, rfl⟩ := exists_subspaceHomologyIncl_eq M U hdir hUo k α
    obtain ⟨γ, rfl⟩ := (hbij m).2 β
    exact ⟨γ, (subspaceHomologyIncl_incl M _ _ k γ).symm⟩

end CassonGordon
