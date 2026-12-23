/-
The ends of the spaces of triangles along a path between two regular families are evenly many.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyBreak
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyPathPoints
import Canon.Lemmas.FloerAnalysis.TRI.PathGluable
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings

/-!
# Even ends of a path of families

Let a path of families over the triangle join two regular families and be regular together with
the time.  Then its pairs of index minus one are finitely many and lie inside the interval, and a
sequence of pairs of index zero without limit breaks there into a disc of index one and such a
pair.  So when these configurations can be glued, the ends are evenly many (Ozsváth and Szabó,
Proposition 8.13).

## Main results

* `FloerAnalysis.MultiDiagram.natCast_card_homotopyEndClass`: the ends of one class.
* `FloerAnalysis.MultiAnalyticData.hasEvenHomotopyEnds_of_path`: the parity.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family)

namespace MultiDiagram

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}
  {Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {M₀ M₁ M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- The ends of a class of index zero are the points of the two extreme spaces in this class and
the configurations that splice to it. -/
theorem natCast_card_homotopyEndClass {k : D.TriClass x y v} (hw : IsWFreeTriangle D.w k)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
    [Finite (M₀ x y v k)] [Finite (M₁ x y v k)]
    [Finite {t // D.breakingClass Jij Jjl Jil (fun _ _ _ _ => True) (-1) M t = k}] :
    (Nat.card {t // D.homotopyEndClass Jij Jjl Jil (fun _ _ _ _ => True) (M₀ := M₀) (M₁ := M₁)
        (M := M) t = k} : ZMod 2) =
      (Nat.card {t // D.breakingClass Jij Jjl Jil (fun _ _ _ _ => True) (-1) M t = k} : ZMod 2) +
        (Nat.card (M₀ x y v k) + Nat.card (M₁ x y v k)) := by
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.card_sum, ← Nat.card_sum]
  let f : {t // D.breakingClass Jij Jjl Jil (fun _ _ _ _ => True) (-1) M t = k} ⊕
        (M₀ x y v k ⊕ M₁ x y v k) →
      {t // D.homotopyEndClass Jij Jjl Jil (fun _ _ _ _ => True) (M₀ := M₀) (M₁ := M₁)
        (M := M) t = k} := fun
    | .inl ⟨.inl (.inl t), h⟩ => ⟨.inl (.inl (.inr t)), h⟩
    | .inl ⟨.inl (.inr t), h⟩ => ⟨.inl (.inr t), h⟩
    | .inl ⟨.inr t, h⟩ => ⟨.inr t, h⟩
    | .inr (.inl a) => ⟨.inl (.inl (.inl (.inl ⟨⟨k, hw, hμ, trivial⟩, a⟩))), rfl⟩
    | .inr (.inr a) => ⟨.inl (.inl (.inl (.inr ⟨⟨k, hw, hμ, trivial⟩, a⟩))), rfl⟩
  refine congrArg Nat.cast (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · rintro (⟨(t | t) | t, h⟩ | a | a) (⟨(t' | t') | t', h'⟩ | a' | a') e <;>
      cases congrArg Subtype.val e <;> rfl
  · rintro ⟨(((⟨⟨c, hc⟩, a⟩ | ⟨⟨c, hc⟩, a⟩) | t) | t) | t, h⟩
    · obtain rfl : c = k := h
      exact ⟨.inr (.inl a), rfl⟩
    · obtain rfl : c = k := h
      exact ⟨.inr (.inr a), rfl⟩
    · exact ⟨.inl ⟨.inl (.inl t), h⟩, rfl⟩
    · exact ⟨.inl ⟨.inl (.inr t), h⟩, rfl⟩
    · exact ⟨.inl ⟨.inr t, h⟩, rfl⟩

end MultiDiagram

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))

variable
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K K' : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hK' : Δ.IsRegularFamily p J i j l K')

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK hK' in
/-- **Even ends of a path.**  For a path of families of one corner size from `K` to `K'` that is
regular with the time in the classes of index at most zero, and with gluing at the three
vertices, the ends are evenly many. -/
theorem hasEvenHomotopyEnds_of_path (hadm : D.IsAdmissible)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {T : ℝ} (hT : 1 ≤ T) {H : ℝ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (H τ))
    (hHs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) =>
        PathCoefficients.coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hHc : Continuous H) (hH₀ : ∀ τ ≤ 0, EqOn (H τ) K (ball 0 1))
    (hH₁ : ∀ τ, 1 ≤ τ → EqOn (H τ) K' (ball 0 1))
    (hregular : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), IsWFreeTriangle D.w ψ → μ ≤ 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      ∀ a : pathModuli H ψ, ∀ Φ Ψ V₀ W₀ ρ R,
        IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
        ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
          IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
            (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ)))
    (hfirst : ∀ (x x' : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x' y v),
      IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1) →
      ∀ τ, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c, ∀ d : D.DiscClass x x',
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) d 1 →
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 d,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsPathVertexGluable (pathModuli H (spliceFirst d c)) τ 2 u (Duality.halfTurn w))
    (hsecond : ∀ (x : D.Generator i j) (y y' : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y' v),
      IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1) →
      ∀ τ, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c, ∀ d : D.DiscClass y y',
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) d 1 →
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 d,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsPathVertexGluable (pathModuli H (spliceSecond d c)) τ 1 u (Duality.halfTurn w))
    (hthird : ∀ (x : D.Generator i j) (y : D.Generator j l) (v' v : D.Generator i l)
      (c : D.TriClass x y v'),
      IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1) →
      ∀ τ, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c, ∀ d : D.DiscClass v' v,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) d 1 →
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve l)) v'.1 v.1 d,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsPathVertexGluable (pathModuli H (spliceThird c d)) τ 0 u w) :
    Δ.HasEvenHomotopyEnds J i j l K K' := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hF := hfred T hT
  have hI := hindex T hT
  -- the bound on the index along the path
  have hlow : ∀ τ p' q m (c : D.TriClass (i := i) (j := j) (l := l) p' q m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c).Nonempty → IsWFreeTriangle D.w c → ∀ ν : ℤ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν →
          -1 ≤ ν := by
    intro τ p' q m c ⟨u, hu⟩ hfree ν hν
    by_contra hlt
    exact hlt (Δ.neg_one_le_index_of_mem_path hij hjl hil hJij.path hJjl.path hJil.path hH hHs hp
      hp' hF hI hν (hregular p' q m c ν hfree (by omega) hν) ⟨(τ, u), hu⟩)
  -- the two extreme families have no triangles of negative index
  have hneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), IsWFreeTriangle D.w ψ → μ < 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ = ∅ ∧ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' ψ = ∅ :=
    fun x y v ψ μ _ hlt hμ => ⟨eq_empty_of_forall_notMem fun u hu => hlt.not_ge
      (Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath ⟨u, hu⟩ hμ),
      eq_empty_of_forall_notMem fun u hu => hlt.not_ge
      (Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK' hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath ⟨u, hu⟩ hμ)⟩
  set M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type :=
    fun _ _ _ ψ => ↥(pathModuli H ψ)
  have hM : ∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) (-1) M x y v) := fun x y v =>
    Δ.finite_pathTrianglePoints hij hjl hil hJij.path hJjl.path hJil.path hH hHs hHc hp hp' hF hI
      hregular hH₀ hH₁ hneg hadm hJij.positive hJjl.positive hJil.positive x y v
  refine ⟨M, hM, fun x y v ψ ⟨q⟩ => Δ.multiplicity_nonneg_of_trianglePoint (hH q.1.1) ψ
    ⟨⟨q.1.2, q.2⟩⟩, fun x y v k hfree hk => ?_⟩
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := hJij.finite
  have := hJjl.finite
  have := hJil.finite
  have : Finite (D.ModuliPoints K x y v k) := Δ.finite_triangleModuli_of_index_zero hij hjl hil hp
    hp' hJij hJjl hJil hfred hindex hK hfree hk
  have : Finite (D.ModuliPoints K' x y v k) := Δ.finite_triangleModuli_of_index_zero hij hjl hil hp
    hp' hJij hJjl hJil hfred hindex hK' hfree hk
  rw [D.natCast_card_homotopyEndClass hfree hk]
  set ev : ∀ p q m c, M p q m c → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun _ _ _ _ a => a.1.2
  set par : ∀ p q m c, M p q m c → ℝ := fun _ _ _ _ a => a.1.1
  have hev : ∀ p q m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) p.1 q.1 m.1 (ev p q m c a),
      Quot.mk _ ⟨ev p q m c a, h⟩ = c := fun p q m c a => ⟨a.2.fst, a.2.snd.1⟩
  have hspec := fun t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) (-1) M
      x y v => D.breakingDisc_spec ev hev hij hjl hil t
  have hglue : ∀ t : {t // D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) (-1) M t =
      k}, IsPathVertexGluable (pathModuli H k) (D.breakingPoint par t.1) (D.breakingVertex t.1)
        (D.breakingPoint ev t.1) (D.breakingDisc t.1) := by
    rintro ⟨((⟨x', O, ⟨c, hc⟩, a⟩ | ⟨y', O, ⟨c, hc⟩, a⟩) | ⟨v', ⟨⟨c, hc⟩, a⟩, O⟩), ht⟩
    · subst ht
      exact hfirst x x' y v c hc.1 hc.2.1 a.1.1 a.1.2 a.2 O.1.1 O.1.2.2 _ (D.discRep_spec O).1
    · subst ht
      exact hsecond x y y' v c hc.1 hc.2.1 a.1.1 a.1.2 a.2 O.1.1 O.1.2.2 _ (D.discRep_spec O).1
    · subst ht
      exact hthird x y v' v c hc.1 hc.2.1 a.1.1 a.1.2 a.2 O.1.1 O.1.2.2 _ (D.discRep_spec O).1
  choose Φ hΦ hex huniq using hglue
  -- the triangles are not constant in the coordinates of their vertices
  have hnc : ∀ t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) (-1) M x y v,
      ∃ s r, D.breakingPoint ev t (vertexReading (D.breakingVertex t) s r) ≠
        D.breakingPoint ev t (vertexPoint (D.breakingVertex t - 1)) := fun t => by
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (D.breakingPoint ev t)
      (D.breakingVertex t)).atTop _ (dist_pos.2 (hspec t).2.1)
    refine ⟨0, R, fun h => ?_⟩
    have h' := hR 0 R le_rfl
    rw [h] at h'
    exact lt_irrefl _ h'
  refine natCast_card_path_ends_eq_zero (X := SymmetricProductSpace D.Surface D.d) hH₀ hH₁
    (Δ.exists_realChart_path hij hjl hil hJij.path hJjl.path hJil.path hH hHs hHc hp hp' hF hI
      hk (hregular x y v k 0 hfree le_rfl hk) rfl) (τ₀ := fun t => D.breakingPoint par t.1) (fun t => ?_)
    (P := fun t => D.breakingVertex t.1) (U := fun t => D.breakingPoint ev t.1)
    (f := fun t s r => D.breakingDisc t.1 (GLUB.stripPointIn s r))
    (z := fun t => D.breakingDisc t.1 (vertexPoint 0))
    (fun t a => ?_) (fun t a => ?_) (fun t => hnc t.1) (fun t => ?_)
    (fun t => (D.breakingDisc t.1).continuous.comp GLUB.continuous_stripPointIn)
    (fun t => GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hspec t.1).2.2.2.2 _)
    hΦ hex huniq (fun t t' hne => ?_) (fun w s hs => ?_)
  · rcases t with ⟨((⟨x', O, ⟨c, hc⟩, a⟩ | ⟨y', O, ⟨c, hc⟩, a⟩) | ⟨v', ⟨⟨c, hc⟩, a⟩, O⟩), ht⟩ <;>
      exact time_mem_Ioo_of_index_neg hH₀ hH₁ hneg hc.1 hc.2.1 (by norm_num) a
  · rw [(hspec t.1).1, (a.2.fst).apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint]
  · exact (hspec t.1).2.2.1 ▸ hasLimits_stripPointIn _
  · -- configurations that differ are apart
    by_cases hτ : D.breakingPoint par t.1 = D.breakingPoint par t'.1
    swap
    · refine ⟨|D.breakingPoint par t.1 - D.breakingPoint par t'.1| / 3,
        div_pos (abs_pos.2 (sub_ne_zero.2 hτ)) (by norm_num), fun a h₁ h₂ _ => hτ ?_⟩
      have := abs_sub_le (D.breakingPoint par t.1) a.1.1 (D.breakingPoint par t'.1)
      rw [abs_sub_comm (D.breakingPoint par t.1) a.1.1] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
    obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearVertex_configuration
      (ev := fun a : pathModuli H k => a.1.2) (U := D.breakingPoint ev t.1)
      (U' := D.breakingPoint ev t'.1) (D := D.breakingDisc t.1) (D' := D.breakingDisc t'.1)
      (k := D.breakingVertex t.1) (k' := D.breakingVertex t'.1) (hnc t.1) (hspec t.1).2.2.1
      (hspec t'.1).2.2.1 (fun a => by rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint])
      (fun a => by rw [(hspec t'.1).2.2.2.1, (a.2.fst).apply_vertexPoint]) (hspec t.1).2.2.2.2
      (hspec t'.1).2.2.2.2
      (fun hk' hU _ htr => hne (Subtype.ext (D.eq_of_breaking_data ev hev (par := par)
        (fun _ _ _ _ a a' h h' => Subtype.ext (Prod.ext h' h)) hk' hU hτ
        (htr.elim fun _ h => GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id h))))
    exact ⟨ε, hε, fun a _ _ => h a⟩
  -- a sequence at bounded times without limit breaks once
  rcases Δ.exists_subseq_tendsto_or_breaking_path hij hjl hil hJij.path hJjl.path hJil.path
    hJij.positive hJjl.positive hJil.positive hH hlow hadm hHc he hfree hk w hs with
    hlim | ⟨t, ht, hts, φ, hφ, hnear⟩
  exacts [Or.inl hlim, Or.inr ⟨⟨t, ht⟩, hts, φ, hφ, hnear⟩]

end MultiAnalyticData

end FloerAnalysis

end
