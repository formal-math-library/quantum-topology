/-
The stretches of triple points at which two moving links reverse one pair of branches.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.MirrorThirdMove
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.Resting
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptThirdSlides

/-!
# Triple points of two moving links

At a triple point of two moving links with one shadow that reverse one of the three pairs of
branches, this pair is that of two neighbours in height.  If it is the pair of the apex of the
third move, which is so for the lower pair in the first configuration and for the upper one in the
second, the crossing of the pair is the apex before and after, and the reversed pair of crossings
is carried by a pair stretch with the parity changed.

## Main definitions

* `CurveFamily.IsSettled`: what holds at the times near such a triple point;
* `LinkCobordism.HasPassage`.

## Main results

* `CurveFamily.IsSettled.mem_reversedCrossings_slide_iff`;
* `LinkCobordism.exists_hasPassage_of_apex`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open LinkHomology
open LinkDiagram (isUpper)
open Sum (inl)

namespace CurveFamily

variable {F F' : CurveFamily} {τ₀ τ : ℝ} {O : Set (ℝ × ℝ)}

/-- At the time `τ` near `τ₀` both moving links rest off `O`, the crossings over `O` are those of
three branches, and of them the crossing of the branches `p` and `q` alone is reversed. -/
structure IsSettled (F F' : CurveFamily) (e : Fin F.numComponents ≃ Fin F'.numComponents)
    (O : Set (ℝ × ℝ)) (b : Fin 3 → Fin F.numComponents × ℝ) (ρ : ℝ) (p q : Fin 3) (τ₀ τ : ℝ) :
    Prop where
  mem : τ ∈ Ioo (0 : ℝ) 1
  generic : τ ≠ τ₀ → ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric
  agrees : F.AgreesOff O τ τ₀
  agrees' : F'.AgreesOff O τ τ₀
  reversed : ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ)) d,
    V.crossingPoint d ∈ O → ∃ i j, IsNearParam ρ (V.strand (d, true)) (b i) ∧
      IsNearParam ρ (V.strand (d, false)) (b j) ∧
        (d ∈ V.reversedCrossings (F'.link hτ) e ↔ i = p ∧ j = q)
  branched : ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ)),
    IsBranched hτ V O b ρ
  out : ∀ i, ∃ u, F.plane i (τ, u) ∉ closure O

variable {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- The times near a triple point are settled. -/
theorem IsTripleAt.eventually_settled {a b c : Fin F.numComponents × ℝ}
    (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (he : F.IsShadowTwin F' e) {ρ r : ℝ}
    (hw : F.IsWindowed τ₀ ![a, b, c] (F.plane a.1 (τ₀, a.2)) ρ r)
    (hrest : F.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hrest' : F'.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hgen : ∀ᶠ τ in 𝓝[≠] τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric) {p q : Fin 3}
    (hkey : ∀ i j : Fin 3, i < j →
      (F'.height (e (![a, b, c] i).1) (τ₀, (![a, b, c] i).2) <
        F'.height (e (![a, b, c] j).1) (τ₀, (![a, b, c] j).2) ↔ i = p ∧ j = q)) :
    ∀ᶠ τ in 𝓝 τ₀, IsSettled F F' e (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) ![a, b, c] ρ p q
      τ₀ τ := by
  have hord : ∀ i j : Fin 3, i < j →
      F.height (![a, b, c] j).1 (τ₀, (![a, b, c] j).2) <
        F.height (![a, b, c] i).1 (τ₀, (![a, b, c] i).2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | exact h.middle_lt_top
        | exact h.bottom_lt_middle
        | exact h.bottom_lt_middle.trans h.middle_lt_top
  have hcross : ∀ i j : Fin 3, i ≠ j → F.cross τ₀ (![a, b, c] i) (![a, b, c] j) ≠ 0 :=
    fun i j hij => h.cross_ne _ _ ⟨(hw.point i).trans (hw.point j).symm, hw.not_sameParam hij⟩
  have hout : ∀ i, ∀ᶠ τ in 𝓝 τ₀,
      ∃ u, F.plane i (τ, u) ∉ closure (openRoundDisc (F.plane a.1 (τ₀, a.2)) r) := fun i => by
    obtain ⟨u, hu⟩ := hw.out i
    exact (((F.contDiff_plane i).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (show F.plane i (τ₀, u) ∈ (closure _)ᶜ from
          fun hc => hu (closure_openRoundDisc_subset _ _ hc)))).mono fun τ hτ => ⟨u, hτ⟩
  have hI₀ := Ioo_subset_Icc_self hτ₀
  filter_upwards [isOpen_Ioo.eventually_mem hτ₀, eventually_nhdsWithin_iff.1 hgen, hrest, hrest',
    hw.eventually_crossing h.immersed hI₀ he, hw.eventually_branched h.immersed hcross hI₀ hord,
    eventually_all.2 hout] with τ h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, h2, h3, h4, fun hτ D V d hd => ?_, h6, h7⟩
  obtain ⟨i, j, hi, hj, hlt, hiff⟩ := h5 hτ D V d
    (closure_openRoundDisc_subset _ _ (subset_closure hd))
  refine ⟨i, j, hi, hj, hiff.trans ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  exacts [hkey i j hij, absurd hlt (hij ▸ lt_irrefl _), absurd hlt (hord j i hij).not_gt]

/-- **The reversed pair at a slide.**  If two drawings at settled times agree off three crossings
and have sides over `O` on one level from the first to the second, and the third is the reversed
pair before, then of the three exactly the third is reversed on both sides. -/
theorem IsSettled.mem_reversedCrossings_slide_iff {b : Fin 3 → Fin F.numComponents × ℝ}
    {x₀ : ℝ × ℝ} {ρ r : ℝ} {p q : Fin 3} {s s' : ℝ} (hw : F.IsWindowed τ₀ b x₀ ρ r)
    (h : IsSettled F F' e O b ρ p q τ₀ s) (h' : IsSettled F F' e O b ρ p q τ₀ s')
    (he : F.IsShadowTwin F' e) {hs : s ∈ Icc (0 : ℝ) 1} {hs' : s' ∈ Icc (0 : ℝ) 1} (hne : s' ≠ τ₀)
    {D E : LinkDiagram} {V : D.Drawing (F.link hs)} {W : E.Drawing (F.link hs')}
    (φ : Fin D.numCrossings ≃ Fin E.numCrossings) {A B C : Fin D.numCrossings}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hin : V.crossingPoint A ∈ O ∧ V.crossingPoint B ∈ O ∧ V.crossingPoint C ∈ O)
    (hin' : W.crossingPoint (φ A) ∈ O ∧ W.crossingPoint (φ B) ∈ O ∧ W.crossingPoint (φ C) ∈ O)
    (hout : ∀ x, x ≠ A → x ≠ B → x ≠ C →
      V.crossingPoint x ∉ closure O ∧ W.crossingPoint (φ x) = V.crossingPoint x)
    (hp : IsNearParam ρ (V.strand (C, true)) (b p))
    (hq : IsNearParam ρ (V.strand (C, false)) (b q))
    {y : Fin D.numCrossings × Fin 4} {y' : Fin E.numCrossings × Fin 4}
    (hy : V.EdgeInside y O) (hy₁ : y.1 = A) (hy₂ : (D.edge y).1 = B)
    (hy' : W.EdgeInside y' O) (hy₁' : y'.1 = φ A) (hy₂' : (E.edge y').1 = φ B) {β : Bool}
    (hβ : LinkDiagram.isUpper y = β) (hβe : LinkDiagram.isUpper (D.edge y) = β)
    (hβ' : LinkDiagram.isUpper y' = β) (hβe' : LinkDiagram.isUpper (E.edge y') = β) :
    A ∉ V.reversedCrossings (F'.link hs) e ∧ B ∉ V.reversedCrossings (F'.link hs) e ∧
      C ∈ V.reversedCrossings (F'.link hs) e ∧
        ∀ x, φ x ∈ W.reversedCrossings (F'.link hs') e ↔
          x ∈ V.reversedCrossings (F'.link hs) e := by
  subst hy₁ hy₂
  obtain ⟨⟨hCp, hCq⟩, hAB'⟩ :=
    (h.branched hs D V).apex hy hin.1 hin.2.1 hin.2.2 hAB hAC.symm hBC.symm hβ hβe
  obtain rfl := hw.apart hp hCp
  obtain rfl := hw.apart hq hCq
  obtain ⟨⟨hCp', hCq'⟩, hAB''⟩ := (h'.branched hs' E W).apex hy' (hy₁' ▸ hin'.1)
    (hy₂' ▸ hin'.2.1) hin'.2.2 (by rw [hy₁', hy₂']; exact φ.injective.ne hAB)
    (by rw [hy₁']; exact φ.injective.ne hAC.symm) (by rw [hy₂']; exact φ.injective.ne hBC.symm)
    hβ' hβe'
  have hV : ∀ d, V.crossingPoint d ∈ O → (d ∈ V.reversedCrossings (F'.link hs) e ↔
      IsNearParam ρ (V.strand (d, true)) (b (cond β 1 0)) ∧
        IsNearParam ρ (V.strand (d, false)) (b (cond β 2 1))) := fun d hd => by
    obtain ⟨i, j, hi, hj, hiff⟩ := h.reversed hs D V d hd
    exact hiff.trans ⟨fun hij => ⟨hij.1 ▸ hi, hij.2 ▸ hj⟩,
      fun hn => ⟨hw.apart hi hn.1, hw.apart hj hn.2⟩⟩
  have hW : ∀ d, W.crossingPoint d ∈ O → (d ∈ W.reversedCrossings (F'.link hs') e ↔
      IsNearParam ρ (W.strand (d, true)) (b (cond β 1 0)) ∧
        IsNearParam ρ (W.strand (d, false)) (b (cond β 2 1))) := fun d hd => by
    obtain ⟨i, j, hi, hj, hiff⟩ := h'.reversed hs' E W d hd
    exact hiff.trans ⟨fun hij => ⟨hij.1 ▸ hi, hij.2 ▸ hj⟩,
      fun hn => ⟨hw.apart hi hn.1, hw.apart hj hn.2⟩⟩
  have hA := mt (hV _ hin.1).1 (hAB' _ (.inl rfl))
  have hB := mt (hV _ hin.2.1).1 (hAB' _ (.inr rfl))
  have hC := (hV _ hin.2.2).2 ⟨hCp, hCq⟩
  refine ⟨hA, hB, hC, fun x => ?_⟩
  by_cases hxA : x = y.1
  · subst hxA
    exact iff_of_false (mt (hW _ hin'.1).1 (hAB'' _ (.inl hy₁'.symm))) hA
  by_cases hxB : x = (D.edge y).1
  · subst hxB
    exact iff_of_false (mt (hW _ hin'.2.1).1 (hAB'' _ (.inr hy₂'.symm))) hB
  by_cases hxC : x = C
  · subst hxC
    exact iff_of_true ((hW _ hin'.2.2).2 ⟨hCp', hCq'⟩) hC
  obtain ⟨hxo, hxp⟩ := hout x hxA hxB hxC
  exact he.mem_reversedCrossings_iff_of_agreesOff (h.agrees.trans h'.agrees.symm)
    (h.agrees'.trans h'.agrees'.symm) (h'.generic hne hs') hxp fun hc => hxo (subset_closure hc)

end CurveFamily

namespace LinkCobordism

variable {A B A' B' : Link}

/-- Drawings at two times between which a pair stretch carries a reversed pair of crossings, the
parities of the two changing from equal to different or back. -/
def HasPassage (T : LinkCobordism A B) (T' : LinkCobordism A' B') {F F' : CurveFamily}
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) (t t' : ℝ) :
    Prop :=
  ∃ (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (D E : LinkDiagram)
    (V : D.Drawing (F.link ht)) (W : E.Drawing (F.link ht')),
    ∀ x y, x ≠ y → ∀ hV : V.reversedCrossings (F'.link ht) e = {x, y},
      ∀ odd : Fin D.numCrossings → Bool, ∃ x' y', x' ≠ y' ∧
        ∃ hW : W.reversedCrossings (F'.link ht') e = {x', y'}, ∃ odd' : Fin E.numCrossings → Bool,
          (odd' x' = odd' y' ↔ odd x ≠ odd y) ∧
          HasPairStretch T T' t t' (V.reversedSwitching (he.shadow_eq _) hV)
            (W.reversedSwitching (he.shadow_eq _) hW) odd odd'

variable {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {F F' : CurveFamily}

/-- A pair of which one changes its parity. -/
private theorem exists_flipped {m n : ℕ} (φ : Fin m ≃ Fin n) {U : Finset (Fin m)}
    {U' : Finset (Fin n)} (hU : ∀ z, φ z ∈ U' ↔ z ∈ U) {C x y : Fin m} (hC : C ∈ U) (hxy : x ≠ y)
    (hUxy : U = {x, y}) (odd : Fin m → Bool) :
    U' = {φ x, φ y} ∧ ∃ odd' : Fin n → Bool, (∀ z, odd' (φ z) = (odd z ^^ decide (z = C))) ∧
      (odd' (φ x) = odd' (φ y) ↔ odd x ≠ odd y) := by
  subst hUxy
  refine ⟨?_, fun z => odd (φ.symm z) ^^ decide (φ.symm z = C), fun z => by simp, ?_⟩
  · ext z
    obtain ⟨z, rfl⟩ := φ.surjective z
    simp [hU, φ.injective.eq_iff]
  · simp only [φ.symm_apply_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hc | hc <;> subst hc
    · rw [decide_eq_true rfl, decide_eq_false hxy.symm]
      cases odd C <;> cases odd y <;> decide
    · rw [decide_eq_true rfl, decide_eq_false hxy]
      cases odd x <;> cases odd C <;> decide

/-- **A triple point with the pair of the apex reversed is a passage.** -/
theorem exists_hasPassage_of_apex
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {a b c : Fin F.numComponents × ℝ} (h : F.IsTripleAt τ₀ a b c)
    {ρ r : ℝ} (hw : F.IsWindowed τ₀ ![a, b, c] (F.plane a.1 (τ₀, a.2)) ρ r)
    (hrest : F.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hrest' : F'.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hgen : ∀ᶠ τ in 𝓝[≠] τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric)
    (hca : F'.height (e c.1) (τ₀, c.2) < F'.height (e a.1) (τ₀, a.2))
    (hrev : F.tripleParity τ₀ a b c = false ∧
        F'.height (e b.1) (τ₀, b.2) < F'.height (e c.1) (τ₀, c.2) ∨
      F.tripleParity τ₀ a b c = true ∧
        F'.height (e a.1) (τ₀, a.2) < F'.height (e b.1) (τ₀, b.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t t', τ₀ - δ < t ∧ t < τ₀ ∧ τ₀ < t' ∧ t' < τ₀ + δ ∧ HasPassage T T' he t t' := by
  set O := openRoundDisc (F.plane a.1 (τ₀, a.2)) r
  -- the reversed pair
  obtain ⟨p, q, hkey, hfalse, htrue⟩ : ∃ p q : Fin 3,
      (∀ i j : Fin 3, i < j → (F'.height (e (![a, b, c] i).1) (τ₀, (![a, b, c] i).2) <
        F'.height (e (![a, b, c] j).1) (τ₀, (![a, b, c] j).2) ↔ i = p ∧ j = q)) ∧
      (F.tripleParity τ₀ a b c = false → p = 1 ∧ q = 2) ∧
      (F.tripleParity τ₀ a b c = true → p = 0 ∧ q = 1) := by
    rcases hrev with ⟨hpar, hbc⟩ | ⟨hpar, hab⟩
    · refine ⟨1, 2, fun i j hij => ?_, fun _ => ⟨rfl, rfl⟩, fun h' => by simp [hpar] at h'⟩
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | exact iff_of_true hbc ⟨rfl, rfl⟩
          | exact iff_of_false hca.not_gt (fun e' => absurd e'.1 (by decide))
          | exact iff_of_false (hbc.trans hca).not_gt (fun e' => absurd e'.1 (by decide))
    · refine ⟨0, 1, fun i j hij => ?_, fun h' => by simp [hpar] at h', fun _ => ⟨rfl, rfl⟩⟩
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | exact iff_of_true hab ⟨rfl, rfl⟩
          | exact iff_of_false hca.not_gt (fun e' => absurd e'.2 (by decide))
          | exact iff_of_false (hca.trans hab).not_gt (fun e' => absurd e'.1 (by decide))
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (h.eventually_settled hτ₀ he hw hrest hrest' hgen hkey)
  have hset : ∀ τ, τ₀ - min ε δ < τ → τ < τ₀ + min ε δ →
      CurveFamily.IsSettled F F' e O ![a, b, c] ρ p q τ₀ τ := fun τ h₁ h₂ => hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left ε δ])
  obtain ⟨s, s', hs, hs', D, E, V, W, h₁, h₂, h₃, h₄, hm⟩ :=
    h.exists_three hτ₀ hw.radius_pos hw.far
      (fun i => let ⟨u, hu⟩ := hw.out i
        ⟨u, fun hc => hu (closure_openRoundDisc_subset _ _ (subset_closure hc))⟩)
      hw.pos hw.le_quarter (by simpa [Fin.forall_fin_succ] using hw.ends)
      (by
        intro u hu v hv huv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        obtain ⟨i, rfl⟩ : ∃ i, ![a, b, c] i = u := by
          rcases hu with rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        obtain ⟨j, rfl⟩ : ∃ j, ![a, b, c] j = v := by
          rcases hv with rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        exact hw.sep i j fun e' => huv (e' ▸ ⟨rfl, 0, by simp⟩))
      (hrest.eventually_image_eq (Ioo_subset_Icc_self hτ₀)) (lt_min hε hδ)
  have hss : s ≤ s' := (h₂.trans h₃).le
  have hset_s := hset s h₁ (by linarith)
  have hset_s' := hset s' (by linarith) h₄
  have hgood : ∀ τ, τ₀ - min ε δ < τ → τ < τ₀ + min ε δ → τ ∈ Icc (0 : ℝ) 1 := fun τ a₁ a₂ =>
    Ioo_subset_Icc_self (hset τ a₁ a₂).mem
  -- the pieces on the two sides
  obtain ⟨l, hl, hls⟩ := exists_between h₁
  obtain ⟨u, hsu, hu⟩ := exists_between h₄
  obtain ⟨t, ht, V₀, hlt, hts, hV₀, hr₀, hr₀'⟩ := exists_flank_before hT hT' he hls
    (fun τ hτ => hgood τ (hl.trans_le hτ.1) (hτ.2.trans_lt (by linarith)))
    (fun τ hτ => (hset τ (hl.trans_le hτ.1) (hτ.2.trans_lt (by linarith))).generic
      (hτ.2.trans_lt h₂).ne _) V
  obtain ⟨t', ht', W₁, hst', htu', hW₁, hr₁, hr₁'⟩ := exists_flank_after hT hT' he hsu
    (fun τ hτ => hgood τ (lt_of_lt_of_le (by linarith) hτ.1) (hτ.2.trans_lt hu))
    (fun τ hτ => (hset τ (lt_of_lt_of_le (by linarith) hτ.1) (hτ.2.trans_lt hu)).generic
      (h₃.trans_le hτ.1).ne' _) W
  have hsubI : Icc s s' ⊆ Icc (0 : ℝ) 1 := fun τ hτ =>
    hgood τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)
  have hoff : ∀ τ ∈ Icc s s', F.AgreesOff O τ s ∧ F'.AgreesOff O τ s := fun τ hτ =>
    ⟨(hset τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)).agrees.trans hset_s.agrees.symm,
      (hset τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)).agrees'.trans hset_s.agrees'.symm⟩
  have houts' : ∀ i, ∃ u, F'.plane i (s, u) ∉ closure O := fun i => by
    obtain ⟨u, hu⟩ := hset_s.out (e.symm i)
    exact ⟨u, by rwa [← e.apply_symm_apply i, he]⟩
  have hp := isLocalIsotopyPiece_of_agreesOff hT hss hsubI (fun τ hτ => (hoff τ hτ).1) hset_s.out
  have hp' := isLocalIsotopyPiece_of_agreesOff hT' hss hsubI (fun τ hτ => (hoff τ hτ).2) houts'
  refine ⟨t, t', by linarith [min_le_right ε δ], hts.trans h₂, h₃.trans hst',
    by linarith [min_le_right ε δ], ht, ht', D, E, V₀, W₁, fun x y hxy hV odd => ?_⟩
  have hVs : V.reversedCrossings (F'.link hs) e = {x, y} := hV₀.symm.trans hV
  have hup : ∀ m n κ κ' : Fin 4, (n : ℕ) % 2 = (m : ℕ) % 2 → (κ : ℕ) % 2 = 1 →
      (κ' : ℕ) % 2 = 1 →
      let up : Fin 4 → Bool := ![false, true, false, true]
      up n = up m ∧ up (n + 2) = up m ∧ up (m + 2) = up m ∧
        up (n + κ) = up (m + κ') ∧ up (n + 2 + κ) = up (m + κ') ∧
          up (m + 2 + κ) = up (m + κ') := by decide
  rcases hm with ⟨hpar, M, hM, -, -, hCt, hCf⟩ | ⟨hpar, M, hM, -, -, hCt, hCf⟩
  · -- the first configuration
    obtain ⟨rfl, rfl⟩ := hfalse hpar
    obtain ⟨⟨hout_eq, hin, hin', -, -⟩, hside, hside', -, -⟩ := M.isDrawnOver_three_iff.1 hM
    obtain ⟨eA', -, -⟩ := M.edge_slid_sides
    have eA : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
    obtain ⟨u₁, u₂, u₃, -, -, -⟩ := hup M.s M.t 1 1 M.t_parity rfl rfl
    obtain ⟨hA, hB, hC, hiff⟩ := CurveFamily.IsSettled.mem_reversedCrossings_slide_iff hw hset_s
      hset_s' he h₃.ne' (V := V) (W := W) (finCongr M.numCrossings_eq) M.crossing_ne.1
      M.crossing_ne.2.1 M.crossing_ne.2.2
      ⟨hin _ (by simp), hin _ (by simp), hin _ (by simp)⟩
      ⟨hin' (M.samePlace M.crossingA) (by simp), hin' (M.samePlace M.crossingB) (by simp),
        hin' (M.samePlace M.crossingC) (by simp)⟩
      (fun z n₁ n₂ n₃ => (hout_eq z (by simp [n₁, n₂, n₃])).2) hCt hCf
      (y := (M.crossingA, M.s)) (y' := (M.samePlace M.crossingA, M.t + 2))
      (hside _ M.isSidePoint_sides.1) rfl (by rw [eA]) (hside' _ M.isSidePoint_sides.2.2.2.1) rfl
      (by rw [eA']; rfl) (β := isUpper (M.crossingA, M.s)) rfl (by rw [eA]; exact u₁) u₂
      (by rw [eA']; exact u₃)
    obtain ⟨hWs, odd', hodd, hflip⟩ := exists_flipped (finCongr M.numCrossings_eq)
      (U' := W.reversedCrossings (F'.link hs') e) hiff hC hxy hVs odd
    obtain ⟨himage, hpoint⟩ := he.agree_of_agreesOff (hset_s.agrees.trans hset_s'.agrees.symm)
      (hset_s.agrees'.trans hset_s'.agrees'.symm) hVs hWs
    exact ⟨_, _, (finCongr M.numCrossings_eq).injective.ne hxy, hW₁.trans hWs, odd', hflip,
      hasPairStretch_three hM hp hp' himage hpoint hts (h₂.trans h₃) hst' (hT s hs) (hT' s hs)
        (hT s' hs') (hT' s' hs') (hT t' ht') (hT' t' ht') hr₀ (hr₀' hVs hV _) hr₁
        (hr₁' hWs (hW₁.trans hWs) _) (hVs ▸ hC) (hVs ▸ hA) (hVs ▸ hB)
        (fun z => hWs ▸ hVs ▸ hiff z) fun z _ => hodd z⟩
  · -- the second configuration
    obtain ⟨rfl, rfl⟩ := htrue hpar
    obtain ⟨⟨hout_eq, hin, hin', -, -⟩, hside, hside', -, -⟩ :=
      (ReidemeisterThreeData.isDrawnOver_mirrorThree_iff M).1 hM
    obtain ⟨eA', -, -⟩ := M.edge_slid_sides
    let cA : Fin D.numCrossings := M.crossingA
    let cB : Fin D.numCrossings := M.crossingB
    let cC : Fin D.numCrossings := M.crossingC
    let φ : Fin D.numCrossings ≃ Fin E.numCrossings := finCongr M.numCrossings_eq
    let rot := D.rotateSlots (LinkDiagram.mirrorShift D)
    let rot' := E.rotateSlots (LinkDiagram.mirrorShift E)
    have eA : D.edge (rot (cA, M.s)) = rot (cB, M.t) :=
      (ReidemeisterThreeData.edge_rotateSlots_mirrorShift D _).trans (congrArg rot M.edge_ab)
    have eA'' : E.edge (rot' (φ cA, M.t + 2)) = rot' (φ cB, M.s + 2) :=
      (ReidemeisterThreeData.edge_rotateSlots_mirrorShift E _).trans (congrArg rot' eA')
    obtain ⟨-, -, -, u₁, -, -⟩ := hup M.s M.t _ _ M.t_parity (D.mirrorShift_mod cB)
      (D.mirrorShift_mod cA)
    obtain ⟨-, -, -, -, u₂, -⟩ := hup M.s M.t _ _ M.t_parity (E.mirrorShift_mod (φ cA))
      (D.mirrorShift_mod cA)
    obtain ⟨-, -, -, -, -, u₃⟩ := hup M.s M.t _ _ M.t_parity (E.mirrorShift_mod (φ cB))
      (D.mirrorShift_mod cA)
    obtain ⟨hA, hB, hC, hiff⟩ := CurveFamily.IsSettled.mem_reversedCrossings_slide_iff hw hset_s
      hset_s' he h₃.ne' (V := V) (W := W) φ (A := cA) (B := cB) (C := cC) M.crossing_ne.1
      M.crossing_ne.2.1 M.crossing_ne.2.2
      ⟨hin cA (Finset.mem_insert_self _ _),
        hin cB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        hin cC (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))⟩
      ⟨hin' (φ cA) (Finset.mem_insert_self _ _),
        hin' (φ cB) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        hin' (φ cC) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))⟩
      (fun z n₁ n₂ n₃ => (hout_eq z fun hz => (Finset.mem_insert.1 hz).elim n₁ fun hz =>
        (Finset.mem_insert.1 hz).elim n₂ fun hz => n₃ (Finset.mem_singleton.1 hz)).2) hCt hCf
      (y := rot (cA, M.s)) (y' := rot' (φ cA, M.t + 2))
      (hside (cA, M.s) M.isSidePoint_sides.1) rfl (by rw [eA]; rfl)
      (hside' (φ cA, M.t + 2) M.isSidePoint_sides.2.2.2.1) rfl (by rw [eA'']; rfl)
      (β := isUpper (rot (cA, M.s))) rfl (by rw [eA]; exact u₁) u₂ (by rw [eA'']; exact u₃)
    obtain ⟨hWs, odd', hodd, hflip⟩ := exists_flipped φ
      (U' := W.reversedCrossings (F'.link hs') e) hiff hC hxy hVs odd
    obtain ⟨himage, hpoint⟩ := he.agree_of_agreesOff (hset_s.agrees.trans hset_s'.agrees.symm)
      (hset_s.agrees'.trans hset_s'.agrees'.symm) hVs hWs
    exact ⟨_, _, φ.injective.ne hxy, hW₁.trans hWs, odd', hflip,
      hasPairStretch_mirrorThree hM hp hp' himage hpoint hts (h₂.trans h₃) hst' (hT s hs)
        (hT' s hs) (hT s' hs') (hT' s' hs') (hT t' ht') (hT' t' ht') hr₀ (hr₀' hVs hV _) hr₁
        (hr₁' hWs (hW₁.trans hWs) _) (hVs ▸ hC) (hVs ▸ hA) (hVs ▸ hB)
        (fun z => hWs ▸ hVs ▸ hiff z) fun z _ => hodd z⟩

end LinkCobordism

end Canon

end
