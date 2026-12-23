/-
The weighted rectangle sums of a quadruple at truncated variables.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativityFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDomains

/-!
# The rectangles of bounded multiplicity at the basepoint

The rigid rectangles of a family over rectangles wind non-negatively about every point off the
circles.  So over a class that winds at most `N` times about a basepoint the discs, triangles and
rectangles of a configuration have multiplicities between zero and `N` there, and when those of
each multiplicity are finitely many so are the configurations.  The ends of the spaces of
rectangles then make them evenly many, which gives the inputs of the associativity of weighted
sums at every truncation (Ozsváth and Szabó, Theorem 8.16).

## Main definitions

* `FloerAnalysis.MultiDiagram.indexSelection`: the selection of all classes of the rigid indices.

## Main results

* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_rectangle_member`: positivity off circles.
* `FloerAnalysis.MultiAnalyticData.natCast_card_rectangleGlue_eq_zero`: the parity.
* `FloerAnalysis.MultiAnalyticData.weightedRectangleEnds`: the weighted inputs.
-/

open scoped Manifold ContDiff Real
open Function Set Metric Topology HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- Finitely many points of each multiplicity, none of them negative, leave finitely many of
bounded multiplicity. -/
theorem finite_setOf_forall_le {T : Type*} {P : T → ℤ → Prop} (hex : ∀ t, ∃ k, P t k)
    (h0 : ∀ t k, P t k → 0 ≤ k) (hfin : ∀ k, Finite {t // P t k}) (N : ℤ) :
    {t | ∀ k, P t k → k ≤ N}.Finite := by
  refine ((Finset.Icc (0 : ℤ) N).finite_toSet.biUnion fun k _ =>
    finite_coe_iff.1 (hfin k)).subset fun t ht => ?_
  obtain ⟨k, hk⟩ := hex t
  exact mem_biUnion (x := k) (Finset.mem_Icc.2 ⟨h0 t k hk, ht k hk⟩) hk

/-- Finitely many points of multiplicity at most `N`, none of them negative, leave finitely many
non-zero weights at the truncation `N`. -/
theorem finite_support_weight_of_le {T : Type*} {P : T → ℤ → Prop} {N : ℕ}
    (hu : ∀ t, ∃! k, P t k) (h0 : ∀ t k, P t k → 0 ≤ k)
    (hfin : {t | ∀ k, P t k → k ≤ (N : ℤ)}.Finite) :
    (support fun t => Weighted.weight (Weighted.truncValue N)
      (Degeneration.exponentOf fun _ => P t)).Finite := by
  refine hfin.subset fun t ht k hk => not_lt.1 fun hlt => ht (Weighted.weight_truncValue_eq_zero ?_)
  obtain ⟨k₀, hk₀, hku⟩ := hu t
  rw [Degeneration.exponentOf_eq (n := fun _ => k₀) fun _ r => ⟨hku r, fun e => e ▸ hk₀⟩,
    ← hku k hk]
  have := h0 t k hk
  omega

/-- Pairs over a value are finitely many when their parts are non-negative, add up to at most `N`
and are finitely many under this bound. -/
theorem finite_pairs_of_add_le {ι : Type} [Finite ι] {B C : ι → Type} {κ : Type*}
    {glue : (Σ a, B a × C a) → κ} {k : κ} {P : ∀ a, B a → ℤ → Prop} {Q : ∀ a, C a → ℤ → Prop}
    {R : κ → ℤ → Prop} {N : ℤ} (hB : ∀ a, {b | ∀ r, P a b r → r ≤ N}.Finite)
    (hC : ∀ a, {c | ∀ r, Q a c r → r ≤ N}.Finite) (hP : ∀ a b, ∀ r, P a b r → 0 ≤ r)
    (hQ : ∀ a c, ∀ r, Q a c r → 0 ≤ r) (hPex : ∀ a b, ∃ r, P a b r) (hQex : ∀ a c, ∃ r, Q a c r)
    (hadd : ∀ t r s, P t.1 t.2.1 r → Q t.1 t.2.2 s → R (glue t) (r + s))
    (hR : ∀ r, R k r → r ≤ N) : Finite {t // glue t = k} := by
  refine finite_coe_iff.2 (Set.Finite.subset
    (finite_iUnion fun a => ((hB a).prod (hC a)).image (Sigma.mk a)) ?_)
  rintro ⟨a, b, c⟩ (ht : glue _ = k)
  obtain ⟨r₀, hr₀⟩ := hPex a b
  obtain ⟨s₀, hs₀⟩ := hQex a c
  refine mem_iUnion.2 ⟨a, (b, c), ⟨fun r hr => ?_, fun s hs => ?_⟩, rfl⟩
  · linarith [hR _ (ht ▸ hadd ⟨a, b, c⟩ r s₀ hr hs₀), hQ a c s₀ hs₀]
  · linarith [hR _ (ht ▸ hadd ⟨a, b, c⟩ r₀ s hr₀ hs), hP a b r₀ hr₀]

/-- The points of a sum with a property are those of the two sides. -/
theorem finite_and_natCast_card_subtype_sum {α β : Type*} {p : α ⊕ β → Prop}
    (hα : Finite {a // p (Sum.inl a)}) (hβ : Finite {b // p (Sum.inr b)}) :
    Finite {c // p c} ∧ (Nat.card {c // p c} : ZMod 2) =
      (Nat.card {a // p (Sum.inl a)} : ZMod 2) + Nat.card {b // p (Sum.inr b)} :=
  ⟨Finite.of_equiv _ Equiv.subtypeSum.symm, by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.cast_add]⟩

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The selection of all discs of index one, rectangles of index minus one and triangles of index
zero. -/
abbrev indexSelection (i j l o : Fin n) : D.EndSelection i j l o where
  disc₁ _ _ φ := IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1
  disc₂ _ _ φ := IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1
  disc₃ _ _ φ := IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1
  disc₄ _ _ φ := IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1
  rect _ _ _ _ R := Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    R (-1)
  upper₁ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0
  upper₂ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0
  lower₁ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0
  lower₂ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ 0
  index₁ _ _ _ h := h
  index₂ _ _ _ h := h
  index₃ _ _ _ h := h
  index₄ _ _ _ h := h

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) {i j l o : Fin n}
  {P : Fin 4 → M.PathOn} {σ : ℝ → ℝ}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)

include hJr in
/-- **Rectangles are not negative off the circles.** -/
theorem winding_nonneg_of_rectangle_member (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {x : M.Generator i j} {y : M.Generator j l} {z : M.Generator l o} {v : M.Generator i o}
    {R : M.RectClass x y z v}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hq : q ∈ rectangleModuli Jr R) {p : M.Surface} (hp : p ∉ ⋃ a, familySet M.curve a) {k : ℤ}
    (hk : HasRectangleWinding p R k) : 0 ≤ k := by
  have h₀ := Δ.winding_nonneg_of_rectangleModuli hJr R ⟨⟨q, hq⟩⟩
  obtain ⟨hh, hb, -, rfl⟩ := hq
  have hwind : ∀ {p}, p ∉ ⋃ a, familySet M.curve a → ∀ {k},
      HasRectangleWinding p (rectangleClassAt (tanh_heights hh) q.2 hb) k ↔
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension q.2) k := fun hp _ =>
    hasRectangleWinding_rectangleClassAt_iff (M.notMem_circle hp i) (M.notMem_circle hp j)
      (M.notMem_circle hp l) (M.notMem_circle hp o) (tanh_heights hh) hb
  exact Δ.winding_nonneg_of_rectangle hij hjl hlo hio (tanh_heights hh) hb
    (fun q' hq' k' hk' => h₀ q' hq' k' ((hwind (Δ.marked_finite_and_off.2 q' hq')).2 hk'))
    hp ((hwind hp).1 hk)

variable (hij : i < j) (hjl : j < l) (hlo : l < o) (hio : i < o) (m : Fin M.k)
  {J : Fin n → Fin n → M.PathOn} {K : Fin n → Fin n → Fin n → M.FamilyOn}
  (h₁ : MinusTriangle.LevelEnds (M.curve i) (M.curve j) (M.curve l) (M.w m) (J i j) (J j l)
    (J i l) (K i j l))
  (h₂ : MinusTriangle.LevelEnds (M.curve i) (M.curve l) (M.curve o) (M.w m) (J i l) (J l o)
    (J i o) (K i l o))
  (h₃ : MinusTriangle.LevelEnds (M.curve j) (M.curve l) (M.curve o) (M.w m) (J j l) (J l o)
    (J j o) (K j l o))
  (h₄ : MinusTriangle.LevelEnds (M.curve i) (M.curve j) (M.curve o) (M.w m) (J i j) (J j o)
    (J i o) (K i j o))
  {N : ℕ} (hfin : ∀ x y z v,
    {t : Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v |
      ∀ r, HasRectangleWinding (M.w m) t.1.1 r → r ≤ (N : ℤ)}.Finite)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace M.Surface M.d → W} {he : IsEmbedding e}

include hJr hij hjl hlo hio h₁ h₂ h₃ h₄ hfin

/-- **The parity over a class of bounded multiplicity.**  When the discs and triangles of each
multiplicity at the basepoint and the rectangles of multiplicity at most `N` are finitely many and
the rectangles of the class have their ends, the configurations over it are evenly many. -/
theorem natCast_card_rectangleGlue_eq_zero {x : M.Generator i j} {y : M.Generator j l}
    {z : M.Generator l o} {v : M.Generator i o} {k : M.RectClass x y z v}
    (hb : ∀ r, HasRectangleWinding (M.w m) k r → r ≤ (N : ℤ))
    (h : M.HasEndsOver he (M.indexSelection i j l o) J Jr (K i j l) (K i l o) (K j l o) (K i j o)
      k) :
    (Nat.card {t // Weighted.rectangleGlue (M.curve i) (M.curve j) (M.curve l) (M.curve o)
      (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o) (K j l o) (K i j o) Jr
      (x := x) (y := y) (z := z) (v := v) t = k} : ZMod 2) = 0 := by
  have : Finite (M.Generator i j) := (M.pair i j hij.ne).finite_generator
  have : Finite (M.Generator j l) := (M.pair j l hjl.ne).finite_generator
  have : Finite (M.Generator l o) := (M.pair l o hlo.ne).finite_generator
  have : Finite (M.Generator i o) := (M.pair i o hio.ne).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l (hij.trans hjl).ne).finite_generator
  have : Finite (M.Generator j o) := (M.pair j o (hjl.trans hlo).ne).finite_generator
  have hw := fun a => M.w_notMem_circle' m a
  have hwn : M.w m ∉ ⋃ a, familySet M.curve a := Δ.marked_finite_and_off.2 _ (Δ.w_mem m)
  have hr0 : ∀ x y z v
      (t : Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v) r,
      HasRectangleWinding (M.w m) t.1.1 r → 0 ≤ r := fun x y z v t r hr' =>
    Δ.winding_nonneg_of_rectangle_member hJr hij.ne hjl.ne hlo.ne hio.ne t.2.2 hwn hr'
  have hte : ∀ a b c x y v
      (t : Weighted.Triangle (M.curve a) (M.curve b) (M.curve c) (K a b c) x y v),
      ∃ r, IsTriangleMultiplicity (M.w m) t.1.1 r := fun a b c x y v t =>
    (existsUnique_isTriangleMultiplicity (hw a) (hw b) (hw c) t.1.1).exists
  have hde : ∀ a b P x x' (t : Degeneration.Disc (M.curve a) (M.curve b) P x x'),
      ∃ r, IsClassMultiplicity (range ∘ M.curve a) (range ∘ M.curve b) (M.w m) t.1.1 r :=
    fun a b P x x' t => (CLS.existsUnique_hasClassMultiplicity (hw a) (hw b) t.1.1).exists
  have hre : ∀ x y z v
      (t : Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v),
      ∃ r, HasRectangleWinding (M.w m) t.1.1 r := fun x y z v t =>
    (existsUnique_hasRectangleWinding (hw i) (hw j) (hw l) (hw o) t.1.1).exists
  have ht₁ := fun x y v =>
    finite_setOf_forall_le (hte i j l x y v) (h₁.nonneg x y v) (h₁.finite x y v) N
  have ht₂ := fun x y v =>
    finite_setOf_forall_le (hte i l o x y v) (h₂.nonneg x y v) (h₂.finite x y v) N
  have ht₃ := fun x y v =>
    finite_setOf_forall_le (hte j l o x y v) (h₃.nonneg x y v) (h₃.finite x y v) N
  have ht₄ := fun x y v =>
    finite_setOf_forall_le (hte i j o x y v) (h₄.nonneg x y v) (h₄.finite x y v) N
  have hd₁ := fun a b =>
    finite_setOf_forall_le (hde i j _ a b) (h₁.nonneg_ab a b) (h₁.finite_ab a b) N
  have hd₂ := fun a b =>
    finite_setOf_forall_le (hde j l _ a b) (h₁.nonneg_bc a b) (h₁.finite_bc a b) N
  have hd₃ := fun a b =>
    finite_setOf_forall_le (hde l o _ a b) (h₂.nonneg_bc a b) (h₂.finite_bc a b) N
  have hd₄ := fun a b =>
    finite_setOf_forall_le (hde i o _ a b) (h₂.nonneg_ac a b) (h₂.finite_ac a b) N
  have f₁ := finite_pairs_of_add_le (glue := fun t : Σ p : M.Generator i l,
      Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) (K i j l) x y p ×
        Weighted.Triangle (M.curve i) (M.curve l) (M.curve o) (K i l o) p z v =>
      spliceFirstPair t.2.1.1.1 t.2.2.1.1) (k := k)
    (ht₁ x y) (ht₂ · z v) (h₁.nonneg x y)
    (h₂.nonneg · z v) (hte i j l x y) (hte i l o · z v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceFirstPair (hw i) (hw j) (hw l) (hw o) h₁ h₂) hb
  have f₂ := finite_pairs_of_add_le (glue := fun t : Σ p : M.Generator j o,
      Weighted.Triangle (M.curve j) (M.curve l) (M.curve o) (K j l o) y z p ×
        Weighted.Triangle (M.curve i) (M.curve j) (M.curve o) (K i j o) x p v =>
      spliceSecondPair t.2.1.1.1 t.2.2.1.1) (k := k)
    (ht₃ y z) (ht₄ x · v) (h₃.nonneg y z)
    (h₄.nonneg x · v) (hte j l o y z) (hte i j o x · v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceSecondPair (hw i) (hw j) (hw l) (hw o) h₁ h₂) hb
  have f₃ := finite_pairs_of_add_le (glue := fun t : Σ x' : M.Generator i j,
      M.SelectedDiscs (M.indexSelection i j l o).disc₁ (J i j) x x' ×
        Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x' y z v =>
      spliceRectangleFirst t.2.1.1.1 t.2.2.1.1) (k := k)
    (hd₁ x) (hfin · y z v)
    (h₁.nonneg_ab x) (hr0 · y z v) (hde i j _ x) (hre · y z v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceRectangleFirst (hw i) (hw j) (hw l) (hw o) h₁ h₂)
    hb
  have f₄ := finite_pairs_of_add_le (glue := fun t : Σ y' : M.Generator j l,
      M.SelectedDiscs (M.indexSelection i j l o).disc₂ (J j l) y y' ×
        Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y' z v =>
      spliceRectangleSecond t.2.1.1.1 t.2.2.1.1) (k := k)
    (hd₂ y) (hfin x · z v)
    (h₁.nonneg_bc y) (hr0 x · z v) (hde j l _ y) (hre x · z v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceRectangleSecond (hw i) (hw j) (hw l) (hw o) h₁ h₂)
    hb
  have f₅ := finite_pairs_of_add_le (glue := fun t : Σ z' : M.Generator l o,
      M.SelectedDiscs (M.indexSelection i j l o).disc₃ (J l o) z z' ×
        Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z' v =>
      spliceRectangleThird t.2.1.1.1 t.2.2.1.1) (k := k)
    (hd₃ z) (hfin x y · v)
    (h₂.nonneg_bc z) (hr0 x y · v) (hde l o _ z) (hre x y · v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceRectangleThird (hw i) (hw j) (hw l) (hw o) h₁ h₂)
    hb
  have f₆ := finite_pairs_of_add_le (glue := fun t : Σ v' : M.Generator i o,
      Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v' ×
        M.SelectedDiscs (M.indexSelection i j l o).disc₄ (J i o) v' v =>
      spliceRectangleLast t.2.1.1.1 t.2.2.1.1) (k := k)
    (hfin x y z) (hd₄ · v)
    (hr0 x y z) (h₂.nonneg_ac · v) (hre x y z) (hde i o _ · v)
    (fun _ _ _ h₁ h₂ => hasRectangleWinding_spliceRectangleLast (hw i) (hw j) (hw l) (hw o) h₁ h₂)
    hb
  refine Eq.trans ?_ (M.natCast_card_ends_eq_zero hij hjl hlo h)
  have s₂ := finite_and_natCast_card_subtype_sum (p := fun t => Weighted.rectangleGlue (M.curve i)
    (M.curve j) (M.curve l) (M.curve o) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o)
    (K j l o) (K i j o) Jr (x := x) (y := y) (z := z) (v := v)
    (.inl (.inl (.inl (.inl t)))) = k) f₁ f₂
  have s₃ := finite_and_natCast_card_subtype_sum (p := fun t => Weighted.rectangleGlue (M.curve i)
    (M.curve j) (M.curve l) (M.curve o) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o)
    (K j l o) (K i j o) Jr (x := x) (y := y) (z := z) (v := v) (.inl (.inl (.inl t))) = k) s₂.1 f₃
  have s₄ := finite_and_natCast_card_subtype_sum (p := fun t => Weighted.rectangleGlue (M.curve i)
    (M.curve j) (M.curve l) (M.curve o) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o)
    (K j l o) (K i j o) Jr (x := x) (y := y) (z := z) (v := v) (.inl (.inl t)) = k) s₃.1 f₄
  have s₅ := finite_and_natCast_card_subtype_sum (p := fun t => Weighted.rectangleGlue (M.curve i)
    (M.curve j) (M.curve l) (M.curve o) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o)
    (K j l o) (K i j o) Jr (x := x) (y := y) (z := z) (v := v) (.inl t) = k) s₄.1 f₅
  have s₆ := finite_and_natCast_card_subtype_sum (p := fun t => Weighted.rectangleGlue (M.curve i)
    (M.curve j) (M.curve l) (M.curve o) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o)
    (K j l o) (K i j o) Jr (x := x) (y := y) (z := z) (v := v) t = k) s₅.1 f₆
  rw [s₆.2, s₅.2, s₄.2, s₃.2, s₂.2]
  rfl

open Weighted in
/-- **The inputs of the associativity of weighted sums** at the truncation `N`, from the finiteness
up to the multiplicity `N` and the ends of each class of multiplicity at most `N`. -/
theorem weightedRectangleEnds
    (hends : ∀ x y z v (k : M.RectClass (i := i) (j := j) (l := l) (o := o) x y z v),
      Polygon.IsRectangleClassIndex (M.curve i) (M.curve j) (M.curve l) (M.curve o) k 0 →
      (∀ r, HasRectangleWinding (M.w m) k r → r ≤ (N : ℤ)) →
      M.HasEndsOver he (M.indexSelection i j l o) J Jr (K i j l) (K i l o) (K j l o) (K i j o) k) :
    Weighted.RectangleEnds (truncValue N) (M.curve i) (M.curve j) (M.curve l) (M.curve o)
      (fun _ => M.w m) (J i j) (J j l) (J l o) (J i o) (K i j l) (K i l o) (K j l o) (K i j o)
      Jr := by
  have hwn : M.w m ∉ ⋃ a, familySet M.curve a := Δ.marked_finite_and_off.2 _ (Δ.w_mem m)
  have hw := fun a => M.w_notMem_circle' m a
  have e₁ := h₁.weightedTriangleEnds N
  have e₂ := h₂.weightedTriangleEnds N
  have hr0 : ∀ x y z v
      (t : Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v) r,
      HasRectangleWinding (M.w m) t.1.1 r → 0 ≤ r := fun x y z v t r hr' =>
    Δ.winding_nonneg_of_rectangle_member hJr hij.ne hjl.ne hlo.ne hio.ne t.2.2 hwn hr'
  refine
    { off := fun _ c => ⟨hw i c, hw j c, hw l c, hw o c⟩
      discs_ab := fun a b => ⟨e₁.finite_ab a b, e₁.nonneg_ab a b⟩
      discs_bc := fun a b => ⟨e₁.finite_bc a b, e₁.nonneg_bc a b⟩
      discs_cd := fun a b => ⟨e₂.finite_bc a b, e₂.nonneg_bc a b⟩
      discs_ad := fun a b => ⟨e₂.finite_ac a b, e₂.nonneg_ac a b⟩
      triangles₁ := fun a b c => ⟨e₁.finite a b c, e₁.nonneg a b c⟩
      triangles₂ := fun a b c => ⟨e₂.finite a b c, e₂.nonneg a b c⟩
      triangles₃ := fun a b c =>
        ⟨(h₃.weightedTriangleEnds N).finite a b c, (h₃.weightedTriangleEnds N).nonneg a b c⟩
      triangles₄ := fun a b c =>
        ⟨(h₄.weightedTriangleEnds N).finite a b c, (h₄.weightedTriangleEnds N).nonneg a b c⟩
      rectangles := fun x y z v => ⟨finite_support_weight_of_le
        (T := Weighted.Rectangle (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr x y z v)
        (P := fun t => HasRectangleWinding (M.w m) t.1.1)
        (fun t => existsUnique_hasRectangleWinding (hw i) (hw j) (hw l) (hw o) t.1.1)
        (hr0 x y z v) (hfin x y z v), fun t _ => hr0 x y z v t⟩
      even := fun x y z v k h0 hne => ?_ }
  suffices hb : ∀ r, HasRectangleWinding (M.w m) k r → r ≤ (N : ℤ) from
    Δ.natCast_card_rectangleGlue_eq_zero hJr hij hjl hlo hio m h₁ h₂ h₃ h₄ hfin hb
      (hends x y z v k h0 hb)
  intro r hr
  obtain ⟨s, hs, hsu⟩ := existsUnique_hasRectangleWinding (hw i) (hw j) (hw l) (hw o) k
  have he' : rectangleExponent (M.curve i) (M.curve j) (M.curve l) (M.curve o)
      (fun _ : Fin 1 => M.w m) k 0 = s.toNat :=
    Degeneration.exponentOf_eq (n := fun _ => s) (fun _ q => ⟨hsu q, fun h => h ▸ hs⟩) 0
  have hle := le_of_not_gt fun hlt => hne (weight_truncValue_eq_zero (N := N) hlt)
  have e₃ : r = s := hsu r hr
  omega

end MultiAnalyticData

end FloerAnalysis

end
