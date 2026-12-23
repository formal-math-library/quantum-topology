/-
Rectangles of a counted class whose heights tend to infinity.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckSubsequence

/-!
# Rectangles of growing height enter one counted end

Two maps with a common limit, followed from two sides by rectangles of growing height, are a pair
that the rectangles eventually come near.  For a family plumbed at large heights from two families
over triangles this happens in every counted class of index `μ ≤ 0`: the limit triangles have
index at least zero and each disc that breaks off adds at least one, so there is none, `μ` is zero
and both triangles are counted (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.eventually_isNearSplit_of_two_sided`: near the pair.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_neck_splice`: one class, of a pair.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_counted_neck_end`: the end.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

/-- Maps of growing modulus that are close to `f₁` up to a time `d` and to `f₂`, moved to the
modulus, after it are eventually near the pair, when `f₁` ends where `f₂` begins. -/
theorem eventually_isNearSplit_of_two_sided {σ X : Type*} [MetricSpace X] {f₁ f₂ : σ → ℝ → X}
    {p q r : X} (h₁ : GLUB.HasLimits f₁ p q) (h₂ : GLUB.HasLimits f₂ q r) {h d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (hd' : Tendsto (fun n => h n - d n) atTop atTop)
    {u : ℕ → σ → ℝ → X}
    (hlo : ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, t ≤ d n → dist (u n s t) (f₁ s t) ≤ δ)
    (hhi : ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, d n ≤ t → dist (u n s t) (f₂ s (t - h n)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, IsNearSplit f₁ f₂ ε (h n) (u n) := by
  obtain ⟨R₁, hR₁⟩ := h₁.atTop (ε / 6) (by positivity)
  obtain ⟨R₂, hR₂⟩ := h₂.atBot (ε / 6) (by positivity)
  filter_upwards [hlo (ε / 6) (by positivity), hhi (ε / 6) (by positivity),
    hd.eventually_ge_atTop (max |R₁| |R₂| + ε⁻¹ + 1),
    hd'.eventually_ge_atTop (max |R₁| |R₂| + ε⁻¹ + 1)] with n hn₁ hn₂ hd₁ hd₂
  have hR : R₁ ≤ max |R₁| |R₂| ∧ -R₂ ≤ max |R₁| |R₂| :=
    ⟨(le_abs_self _).trans (le_max_left _ _), (neg_le_abs _).trans (le_max_right _ _)⟩
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have h0 : 0 ≤ max |R₁| |R₂| := (abs_nonneg R₁).trans (le_max_left _ _)
  refine ⟨h n, ε / 2, half_lt_self hε, by linarith, by simpa using hε, fun s t => ?_⟩
  simp only [GLUB.splice, zero_add, sub_zero]
  split_ifs with ht
  · rcases le_total t (d n) with htd | htd
    · linarith [hn₁ s t htd]
    · linarith [dist_triangle4_right (u n s t) (f₁ s t) (f₂ s (t - h n)) q, hn₂ s t htd,
        hR₁ s t (by linarith), hR₂ s (t - h n) (by linarith)]
  · rcases le_total (d n) t with htd | htd
    · linarith [hn₂ s t htd]
    · linarith [dist_triangle4_right (u n s t) (f₂ s (t - h n)) (f₁ s t) q, hn₁ s t htd,
        hR₁ s t (by linarith), hR₂ s (t - h n) (by linarith)]

namespace MultiAnalyticData

open GLUB (stripPointIn)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Rectangles of growing height are near a splice of two triangles.**  Let the family be
plumbed at large heights from `K₁` and `K₂`, and let rectangles of heights that tend to infinity
have bounded energy and small squares.  Then a subsequence lies in one class, that of a pair of
classes of triangles: each is obtained from the class of a triangle of its family by non-constant
discs, so it inherits every bound that grows by one with each disc, and where no disc breaks off
the subsequence is near the two triangles. -/
theorem exists_subseq_rectangle_neck_splice (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    {K₁ K₂ : D.FamilyOn} {T TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hh : Tendsto (fun n => (q n).1) atTop atTop)
    (hge : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1)
    {E : ℝ≥0} (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E)
    (hsq : HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2)
    (P₁ : ℕ → ∀ (p : D.Generator i j) (r : D.Generator j l) (m : D.Generator i l),
      D.TriClass p r m → Prop)
    (hP₁ : ∀ p r m (c : D.TriClass p r m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty → P₁ 0 p r m c)
    (hfirst : ∀ b p p' r m (δ : D.DiscClass p p') (c : D.TriClass p' r m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 p'.1 δ, ∃ ζ, w ζ ≠ p'.1) →
      P₁ b p' r m c → P₁ (b + 1) p r m (spliceFirst δ c))
    (hsecond : ∀ b p r r' m (δ : D.DiscClass r r') (c : D.TriClass p r' m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) r.1 r'.1 δ, ∃ ζ, w ζ ≠ r'.1) →
      P₁ b p r' m c → P₁ (b + 1) p r m (spliceSecond δ c))
    (hthird : ∀ b p r m m' (δ : D.DiscClass m' m) (c : D.TriClass p r m'),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve l)) m'.1 m.1 δ, ∃ ζ, w ζ ≠ m'.1) →
      P₁ b p r m' c → P₁ (b + 1) p r m (spliceThird c δ))
    (P₂ : ℕ → ∀ (p : D.Generator i l) (r : D.Generator l o) (m : D.Generator i o),
      D.TriClass p r m → Prop)
    (hP₂ : ∀ p r m (c : D.TriClass p r m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty → P₂ 0 p r m c)
    (hsecond' : ∀ b p r r' m (δ : D.DiscClass r r') (c : D.TriClass p r' m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) r.1 r'.1 δ, ∃ ζ, w ζ ≠ r'.1) →
      P₂ b p r' m c → P₂ (b + 1) p r m (spliceSecond δ c))
    (hthird' : ∀ b p r m m' (δ : D.DiscClass m' m) (c : D.TriClass p r m'),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) m'.1 m.1 δ, ∃ ζ, w ζ ≠ m'.1) →
      P₂ b p r m' c → P₂ (b + 1) p r m (spliceThird c δ)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (t : D.Generator i l) (b₁ b₂ : ℕ) (c₁ : D.TriClass x y t)
      (c₂ : D.TriClass t z v), P₁ b₁ x y t c₁ ∧ P₂ b₂ t z v c₂ ∧
        (∀ n, R (s n) = spliceFirstPair c₁ c₂) ∧
        (b₁ = 0 → b₂ = 0 → ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c₁,
          ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c₂, ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearSplit (fun σ t => U (stripPointIn σ t)) (fun σ t => U' (stripPointIn σ t)) ε
              (q (s n)).1 fun σ t => (q (s n)).2 (stripPointIn σ t)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hpos hb hf hc using hq
  have hfam : ∀ n w, ((q n).1, w) ∈ rectangleDomain →
      Jr ((q n).1, w) = rectangleFamily ((q n).1 / 2) K₁ K₂ w := fun n w hw => by
    have h' := hJT ((q n).1 / 2) (by linarith [(max_le_iff.1 (hge n)).1]) w
    rw [show 2 * ((q n).1 / 2) = (q n).1 by ring] at h'
    exact h' hw
  obtain ⟨φ, U₁, U₂, x', y', w₁, w₂, z', v', A', a, C₁, C₂, C₃, C₄, C₅, d, hφ, ha, -, -, -, hw₂,
      -, -, ⟨hW₁, hU₁⟩, ⟨hW₂, hU₂⟩, hloc₁, hloc₂, hd, hd', hnear, h₁, h₂, h₃, h₄, h₅⟩ :=
    Δ.exists_subseq_rectangle_neck_chains G hij hjl hlo hio hil
      (P := ![J i j, J j l, J l o, J i o]) (fun m => by fin_cases m <;> exact hJ _ _)
      (hJ i l) hK₁ hK₂ hh (fun n => (max_le_iff.1 (hge n)).2) hfam (u := fun n => (q n).2) hf
      (val := ![x.1, y.1, z.1, v.1]) (fun n m => apply_rectangleVertex (hb n) m) he hE hsq
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseRectangles i j l o
  let R₁ : ℕ → ∀ p r m : SymmetricProductSpace D.Surface D.d,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p r m → Prop :=
    fun b p r m c => ∀ hp hr hm, P₁ b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩ c ∧
      (b = 0 → ∃ hW : IsWhitneyTriangle _ _ _ p r m U₁, c = Quot.mk _ ⟨U₁, hW⟩)
  let R₂ : ℕ → ∀ p r m : SymmetricProductSpace D.Surface D.d,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) p r m → Prop :=
    fun b p r m c => ∀ hp hr hm, P₂ b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩ c ∧
      (b = 0 → ∃ hW : IsWhitneyTriangle _ _ _ p r m U₂, c = Quot.mk _ ⟨U₂, hW⟩)
  obtain ⟨b₁, c₁, b₂, c₂, hc₁, hc₂, hcls, hlim₁, hlim₂⟩ :=
    exists_rectangle_class_of_neck (f := fun n => (q (φ n)).2) hN hNo hNd
      (fun n => hpos (φ n)) (fun n => hb (φ n)) hW₁ hW₂ hloc₁ hloc₂ ha h₁ h₂ h₃ h₄ hd hd' hnear h₅
      (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hjl))
      (fun _ h => h.exists_disc (he _ _ hlo)) (fun _ h => h.exists_disc (he _ _ hio))
      (fun _ h => h.exists_disc (he _ _ hil)) R₁
      (fun hp hr hm => ⟨hP₁ _ _ _ _ ⟨U₁, hU₁⟩, fun _ => ⟨hW₁, rfl⟩⟩)
      (fun b p p' r m u hu c hl hne hc hp hr hm => ⟨hfirst b ⟨p, hp⟩
        ⟨p', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨r, hr⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ i j).1 hu, hne⟩ (hc _ hr hm).1, by simp⟩)
      (fun b p r r' m u hu c hl hne hc hp hr hm => ⟨hsecond b ⟨p, hp⟩ ⟨r, hr⟩
        ⟨r', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ j l).1 hu, hne⟩ (hc hp _ hm).1, by simp⟩)
      (fun b p r m m' u hu c hl hne hc hp hr hm => ⟨hthird b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩
        ⟨m', (D.mem_of_isWhitneyDisk hu).1⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inl rfl) (hJ i l).1 hu, hne⟩ (hc hp hr _).1, by simp⟩)
      R₂ (fun hp hr hm => ⟨hP₂ _ _ _ _ ⟨U₂, hU₂⟩, fun _ => ⟨hW₂, rfl⟩⟩)
      (fun b p r r' m u hu c hl hne hc hp hr hm => ⟨hsecond' b ⟨p, hp⟩ ⟨r, hr⟩
        ⟨r', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ l o).1 hu, hne⟩ (hc hp _ hm).1, by simp⟩)
      (fun b p r m m' u hu c hl hne hc hp hr hm => ⟨hthird' b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩
        ⟨m', (D.mem_of_isWhitneyDisk hu).1⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inl rfl) (hJ i o).1 hu, hne⟩ (hc hp hr _).1, by simp⟩)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hcls
  obtain ⟨hB₁, hU₁'⟩ := hc₁ x.2 y.2 hw₂
  obtain ⟨hB₂, hU₂'⟩ := hc₂ hw₂ z.2 v.2
  refine ⟨fun n => φ (n + M), fun a b hab => hφ (Nat.add_lt_add_right hab M), ⟨w₂, hw₂⟩, b₁, b₂,
    c₁, c₂, hB₁, hB₂, fun n => (hc _).symm.trans (hM (n + M) (Nat.le_add_left _ _)),
    fun hb₁ hb₂ => ?_⟩
  obtain ⟨hW₁', hcU₁⟩ := hU₁' hb₁
  obtain ⟨hW₂', hcU₂⟩ := hU₂' hb₂
  refine ⟨U₁, ⟨hW₁', hcU₁.symm, hU₁.2.2⟩, U₂, ⟨hW₂', hcU₂.symm, hU₂.2.2⟩, fun ε hε => ?_⟩
  have e₁ := hW₁'.2.2.1 (vertexPoint 0) rfl
  have e₂ := hW₂'.1 (vertexPoint 2) rfl
  have hl₁ := hasLimits_stripPointIn U₁
  have hl₂ := hasLimits_stripPointIn U₂
  rw [e₁] at hl₁
  rw [e₂] at hl₂
  have hread : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (σ : ℝ) s t, f (endPoint 1 σ (s, t)) = f (stripPointIn s (σ * t)) := fun f σ s t =>
    endSlice_one_eq_stripPointIn σ f t s
  refine (tendsto_add_atTop_nat M).eventually (eventually_isNearSplit_of_two_sided hl₁ hl₂ hd hd'
    (u := fun n σ t => (q (φ n)).2 (stripPointIn σ t))
    (fun δ hδ => (hlim₁ hb₁ δ hδ).mono fun n hn s t ht => ?_)
    (fun δ hδ => (hlim₂ hb₂ δ hδ).mono fun n hn s t ht => ?_) hε)
  · simpa [hread] using hn s t ht
  · simpa [hread] using hn s ((q (φ n)).1 - t) (by linarith)

/-- **Rectangles of growing height enter one counted end.**  Let the family be plumbed at large
heights from `K₁` and `K₂`, non-constant `w`-free discs of the five paths have index at least one
and triangles of the two families without windings about the basepoints index at least zero.
Then rectangles of a counted class of index `μ ≤ 0` and bounded energy whose heights tend to
infinity have a subsequence in every neighbourhood of one pair of counted triangles, and `μ` is
zero. -/
theorem exists_subseq_rectangle_counted_neck_end {Z : Finset D.Surface}
    {A : ∀ e e', D.Generator e e' → ℚ} (hij : i < j) (hjl : j < l) (hlo : l < o)
    {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    {K₁ K₂ : D.FamilyOn} {T TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (hlow₁ : ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν → 0 ≤ ν)
    (hlow₂ : ∀ (p : D.Generator i l) (q : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) c ν → 0 ≤ ν)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {μ : ℤ} (hμ : μ ≤ 0) {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A μ k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k))
    (hh : Tendsto (fun n => (w n).1.1) atTop atTop)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    μ = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator i l) (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v),
        IsWFreeTriangle D.w ψ ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsWFreeTriangle D.w ψ' ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ' 0 ∧
        spliceFirstPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          w (s n) ∈ neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
            U U' ε := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have off : ∀ m a c, D.w m ∉ (range ∘ D.curve a) c := fun m a => D.w_notMem_circle' m a
  obtain ⟨hk0, hkμ, -⟩ := hk
  -- the tail of large heights
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hh.eventually_ge_atTop (max (2 * TJ + 1) (2 * |T| + 10)))
  have hge : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (w (n + n₀)).1.1 := fun n =>
    hn₀ (n + n₀) (Nat.le_add_left _ _)
  choose hpos' hb hf hc using fun n => (w (n + n₀)).2
  have hwind : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m)
      (diskExtension (w (n + n₀)).1.2) 0 := fun n m =>
    (hasRectangleWinding_rectangleClassAt_iff (off m i) (off m j) (off m l) (off m o)
      (tanh_heights (hpos' n)) (hb n)).1 (by rw [hc]; exact hk0 m)
  have hfam : ∀ n z, ((w (n + n₀)).1.1, z) ∈ rectangleDomain →
      Jr ((w (n + n₀)).1.1, z) = rectangleFamily ((w (n + n₀)).1.1 / 2) K₁ K₂ z := fun n z hz => by
    have h' := hJT ((w (n + n₀)).1.1 / 2) (by linarith [(max_le_iff.1 (hge n)).1]) z
    rw [show 2 * ((w (n + n₀)).1.1 / 2) = (w (n + n₀)).1.1 by ring] at h'
    exact h' hz
  -- one class of a pair, with the bounds along the splices
  obtain ⟨s, hs, p, b₁, b₂, c₁, c₂, hB₁, hB₂, hsp, hend⟩ :=
    Δ.exists_subseq_rectangle_neck_splice (J := J) hij.ne hjl.ne hlo.ne hio.ne hil.ne hK₁ hK₂ hJT
      hJ G he (R := fun _ => k) (fun n => (w (n + n₀)).2) (hh.comp (tendsto_add_atTop_nat n₀))
      hge (fun n => hE (n + n₀))
      (Δ.hasSmallRectangleSquares_of_neck G hij.ne hjl.ne hlo.ne hio.ne hil.ne
        (P := ![J i j, J j l, J l o, J i o]) (fun m => by fin_cases m <;> exact hJ _ _) (hJ i l)
        hK₁ hK₂ (fun n => (max_le_iff.1 (hge n)).2) hfam hf hwind he fun n => hE (n + n₀))
      (fun b p q m c => D.HasIndexBound (x := p) (y := q) (v := m) c b)
      (fun p q m c hne => by
        obtain ⟨U, hU⟩ := id hne
        refine ⟨fun t n hn =>
          (Δ.multiplicity_nonneg_of_triangle hK₁ hU (D.w_notMem_familySet t) hn).1, fun hfree => ?_⟩
        obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij.ne)
          (D.transverse j l hjl.ne) (D.transverse i l hil.ne) c
        exact ⟨ν, hν, by simpa using hlow₁ p q m c hfree hne ν hν⟩)
      (fun b p p' q m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceFirst hij.ne hjl.ne hil.ne (hJ i j) (hpos i j hij) hd hB)
      (fun b p q q' m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceSecond hij.ne hjl.ne hil.ne (hJ j l) (hpos j l hjl) hd hB)
      (fun b p q m m' δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceThird hij.ne hjl.ne hil.ne (hJ i l) (hpos i l hil) hd hB)
      (fun b p q m c => D.HasIndexBound (x := p) (y := q) (v := m) c b)
      (fun p q m c hne => by
        obtain ⟨U, hU⟩ := id hne
        refine ⟨fun t n hn =>
          (Δ.multiplicity_nonneg_of_triangle hK₂ hU (D.w_notMem_familySet t) hn).1, fun hfree => ?_⟩
        obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i l hil.ne)
          (D.transverse l o hlo.ne) (D.transverse i o hio.ne) c
        exact ⟨ν, hν, by simpa using hlow₂ p q m c hfree hne ν hν⟩)
      (fun b p q q' m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceSecond hil.ne hlo.ne hio.ne (hJ l o) (hpos l o hlo) hd hB)
      (fun b p q m m' δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceThird hil.ne hlo.ne hio.ne (hJ i o) (hpos i o hio) hd hB)
  -- no disc breaks off
  have hzero : ∀ t, IsTriangleMultiplicity (D.w t) c₁ 0 ∧ IsTriangleMultiplicity (D.w t) c₂ 0 :=
    fun t => by
    obtain ⟨r₁, hr₁, -⟩ := existsUnique_isTriangleMultiplicity (off t i) (off t j) (off t l) c₁
    obtain ⟨r₂, hr₂, -⟩ := existsUnique_isTriangleMultiplicity (off t i) (off t l) (off t o) c₂
    have h0 := (existsUnique_hasRectangleWinding (off t i) (off t j) (off t l) (off t o) k).unique
      (hk0 t) (hsp 0 ▸ hasRectangleWinding_spliceFirstPair (off t i) (off t j) (off t l) (off t o)
        hr₁ hr₂)
    have h1 := hB₁.1 t r₁ hr₁
    have h2 := hB₂.1 t r₂ hr₂
    exact ⟨(show r₁ = 0 by omega) ▸ hr₁, (show r₂ = 0 by omega) ▸ hr₂⟩
  have hfree₁ := D.isWFreeTriangle_of_zero (x := x) (y := y) (v := p) fun t => (hzero t).1
  have hfree₂ := D.isWFreeTriangle_of_zero (x := p) (y := z) (v := v) fun t => (hzero t).2
  obtain ⟨ν₁, hν₁, hle₁⟩ := hB₁.2 hfree₁
  obtain ⟨ν₂, hν₂, hle₂⟩ := hB₂.2 hfree₂
  have hsum := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hkμ
    (hsp 0 ▸ Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse i l hil.ne)
      (D.transverse l o hlo.ne) (D.transverse i o hio.ne) hν₁ hν₂)
  obtain rfl : b₁ = 0 := by omega
  obtain rfl : b₂ = 0 := by omega
  obtain rfl : ν₁ = 0 := by omega
  obtain rfl : ν₂ = 0 := by omega
  exact ⟨by omega, fun n => s n + n₀, fun a b hab => Nat.add_lt_add_right (hs hab) n₀, p, c₁, c₂,
    hfree₁, hν₁, hfree₂, hν₂, (hsp 0).symm, hend rfl rfl⟩

end MultiAnalyticData

end FloerAnalysis
