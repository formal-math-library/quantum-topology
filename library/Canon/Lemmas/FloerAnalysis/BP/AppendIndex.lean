/-
The Maslov index of a disc with a constant point appended.
-/
import Canon.Lemmas.FloerAnalysis.BP.AppendClass
import Canon.Lemmas.FloerAnalysis.IND.MaslovSplit
import Canon.Lemmas.FloerAnalysis.IND.PointWinding

/-!
# The index of a disc with a constant point appended

Let two crossing families of curves get one circle more each, and let `e` be a common point of
the new circles.  A Whitney disc of the old families with the constant point `e` appended has the
index of the disc plus twice its winding about the divisor of `e`: in the two windings that make
up the index the point adds the square of the resultant with `e` and constants, and the counts at
the two ends gain the same term at `e`.

## Main results

* `FloerAnalysis.BP.maslovIndex_appendDisc`: the index of the disc with the point appended.
-/

noncomputable section

open Set Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerAnalysis.BP

open IND TransverseField

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The product over the points of a tuple with a point appended. -/
theorem pointsProd_appendPoint (h : S → ℂ) (A : SymmetricProductSpace S d) (e : S) :
    pointsProd h (appendPoint (A, e)) = h e * pointsProd h A := by
  simp [pointsProd, points_appendPoint]

/-- The product over the pairs of points of a tuple with a point appended. -/
theorem pairProd_appendPoint {h : S → S → ℂ} (hsymm : ∀ a b, h a b = h b a)
    (A : SymmetricProductSpace S d) (e : S) :
    pairProd h (appendPoint (A, e)) (appendPoint (A, e)) =
      pairProd h A A * pairProd h A (mk fun _ : Fin 1 => e) ^ 2 * h e e := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  simp only [appendPoint_mk, pairProd_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_mul_distrib, hsymm e, Finset.univ_unique, Finset.prod_singleton]
  ring

/-- The discriminant of a tuple with a point appended. -/
theorem discr_appendPoint (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d) (e : S) :
    discr φ (appendPoint (A, e)) =
      discr φ A * ((-1) ^ d * resultant φ A (mk fun _ : Fin 1 => e) ^ 2) := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective A
  have h0 : (Finset.univ.erase (0 : Fin (d + 1))) = Finset.univ.map (Fin.succEmb d) := by
    ext j
    simp [Fin.exists_succ_eq]
  have hs : ∀ i : Fin d, (Finset.univ.erase i.succ) =
      insert (0 : Fin (d + 1)) ((Finset.univ.erase i).map (Fin.succEmb d)) := fun i => by
    ext j
    induction j using Fin.cases <;> simp [(Fin.succ_ne_zero i).symm, Fin.succ_ne_zero]
  have hn : ∀ i : Fin d, (0 : Fin (d + 1)) ∉ (Finset.univ.erase i).map (Fin.succEmb d) :=
    fun i => by simp [Fin.succ_ne_zero]
  have hres : resultant φ (mk p) (mk fun _ : Fin 1 => e) = ∏ i, (φ e - φ (p i)) := by
    simp [resultant, pairProd_mk]
  rw [hres]
  simp only [discr, appendPoint_mk, offDiagProd_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, h0, hs, Finset.prod_insert (hn _), Finset.prod_map, Fin.coe_succEmb,
    Finset.prod_mul_distrib]
  have : ∏ i, (φ (p i) - φ e) = (-1) ^ d * ∏ i, (φ e - φ (p i)) := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [this]
  ring

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The index with a constant point appended.**  The circles of the new families are `a₀`, `b₀`
and the old ones, `e` is a common point of `a₀` and `b₀`, and `n` is the winding of the old disc
about the divisor of `e`. -/
theorem maslovIndex_appendDisc [CompactSpace S] {a b : Fin d → Circle → S}
    {a₀ b₀ : Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (ha' : IsCurveFamily (Fin.cons a₀ a : Fin (d + 1) → Circle → S))
    (hb' : IsCurveFamily (Fin.cons b₀ b : Fin (d + 1) → Circle → S))
    (hab' : Crosses (Fin.cons a₀ a : Fin (d + 1) → Circle → S) (Fin.cons b₀ b))
    {e : S} (hea : e ∈ range a₀) (heb : e ∈ range b₀)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    (hy : y ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u)
    {μ μ' n : ℤ}
    (hμ : HasMaslovIndex (mk : (Fin d → S) → SymmetricProductSpace S d)
      (fun k => range (a k)) (fun k => range (b k)) x y u μ)
    (hμ' : HasMaslovIndex (mk : (Fin (d + 1) → S) → SymmetricProductSpace S (d + 1))
      (fun k => range ((Fin.cons a₀ a : Fin (d + 1) → Circle → S) k))
      (fun k => range ((Fin.cons b₀ b : Fin (d + 1) → Circle → S) k))
      (appendPoint (x, e)) (appendPoint (y, e)) (appendDisc u e) μ')
    (hn : HasWindingAt e u n) : μ' = μ + 2 * n := by
  classical
  obtain ⟨V, hV, hVa', hVb'⟩ := exists_transverse (sa := fun _ => (1 : ℝ))
    (sb := fun _ => (1 : ℝ)) ha' hb' hab' (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  have hVa : PointsTo a (fun _ => (1 : ℝ)) V := fun k t => by
    simpa using hVa' k.succ t
  have hVb : PointsTo b (fun _ => (1 : ℝ)) V := fun k t => by
    simpa using hVb' k.succ t
  have him : ∀ {m : ℕ} {c : Fin m → Circle → S}, PointsTo c (fun _ => (1 : ℝ)) V →
      ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0 := fun {m c} h k t e' => by
    simpa [e'] using h k t
  have hVe : V e ≠ 0 := by
    obtain ⟨t, rfl⟩ := hea
    simpa using hVa'.ne_zero 0 t
  obtain ⟨FR, FH, sR, sH, nR, nH, ⟨hR, hRg, hFR, hnR⟩, hH, hHg, hFH, hnH⟩ :=
    exists_windings ha hb hV hVa.ne_zero hVb.ne_zero hu
  obtain ⟨G, hG, hGl, hGn⟩ := hn
  obtain ⟨s, hs, hsg, hsF⟩ :=
    isGlued_apply_zero (MultiplicityUnique.continuousOn_diskExtension u) hG hGl
  -- the factor of the appended point in a chart
  set κ : Chart S → ℂ := fun φ => (component (fun _ => 1) φ.1 e)⁻¹ with hκ
  have hκV : ∀ φ : Chart S, component V φ.1 e = component (fun _ => 1) φ.1 e * V e := fun φ => by
    simp [component]
  have hκ0 : ∀ φ : Chart S, e ∈ φ.1.source → component (fun _ => 1) φ.1 e ≠ 0 := fun φ hφ => by
    simpa [component] using ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas e) φ.2
      (mem_chart_source ℂ e) hφ
  have hκg : ∀ φ ψ : Chart S, e ∈ φ.1.source → e ∈ ψ.1.source →
      κ φ = κ ψ * chartSlope φ.1 ψ.1 e e := fun φ ψ hφ hψ => by
    simp only [hκ, component_change φ.2 ψ.2 _ hφ hψ, chartSlope_self, mul_inv]
    field_simp [ChartChange.deriv_ne_zero φ.2 ψ.2 hφ hψ, hκ0 φ hφ]
  have hpts : ∀ (φ : Chart S) (c : ℂ), c ∈ pointsIn (diskExtension (appendDisc u e)) φ →
      c ∈ pointsIn (diskExtension u) φ ∧ e ∈ φ.1.source ∧
        c ∈ chartDomain (diskExtension u) (fun _ => mk fun _ : Fin 1 => e) φ := fun φ c hc => by
    have hc' : ∀ q ∈ e ::ₘ points (diskExtension u c), q ∈ φ.1.source := by
      rw [← points_diskExtension_appendDisc]; exact hc
    have hA : ∀ q ∈ points (diskExtension u c), q ∈ φ.1.source :=
      fun q hq => hc' q (Multiset.mem_cons_of_mem hq)
    refine ⟨hA, hc' e (Multiset.mem_cons_self _ _), hA, fun q hq => ?_⟩
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
    exact hc' e (Multiset.mem_cons_self _ _)
  have hu' := isWhitneyDisk_appendDisc (a' := fun k => range ((Fin.cons a₀ a : Fin (d + 1) → _) k))
    (b' := fun k => range ((Fin.cons b₀ b : Fin (d + 1) → _) k))
    (fun t ⟨p, hp, hpt⟩ => ⟨Fin.cons e p, Fin.cases (by simpa using hea) (by simpa using hp),
      by rw [← hpt, appendPoint_mk]⟩)
    (fun t ⟨p, hp, hpt⟩ => ⟨Fin.cons e p, Fin.cases (by simpa using heb) (by simpa using hp),
      by rw [← hpt, appendPoint_mk]⟩) hu
  obtain ⟨⟨px, hpxa, hpx⟩, qx, hqxb, hqx⟩ := hx
  obtain ⟨⟨py, hpya, hpy⟩, qy, hqyb, hqy⟩ := hy
  have hsum : ∀ p q : Fin d → S, (∀ k, p k ∈ range (a k)) → (∀ k, q k ∈ range (b k)) →
      mk p = mk q → ∑ k, Index.turnTerm (Fin.cons a₀ a : Fin (d + 1) → Circle → S) (Fin.cons b₀ b)
          V ((Fin.cons e p : Fin (d + 1) → S) k) =
        Index.turnTerm (Fin.cons a₀ a : Fin (d + 1) → Circle → S) (Fin.cons b₀ b) V e +
          ∑ k, Index.turnTerm a b V (p k) := fun p q hp hq hpq => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    obtain ⟨j, hj⟩ : ∃ j, q j = p k :=
      mem_points_mk.1 (hpq ▸ mem_points_mk.2 ⟨k, rfl⟩)
    obtain ⟨s₁, hs₁⟩ := hp k
    obtain ⟨t₁, ht₁⟩ := hj ▸ hq j
    rw [Index.turnTerm_eq ha hb V hs₁ ht₁,
      Index.turnTerm_eq ha' hb' V (i := k.succ) (j := j.succ) (s := s₁) (t := t₁)
        (by simpa using hs₁) (by simpa using ht₁)]
    simp only [Fin.cons_succ]
  have h1 := IND.maslovIndex_eq ha hb hab hV (him hVa) (him hVb) hu hμ hpx hpy hR hRg hFR hH hHg
    hFH hnR hnH
  have h2 := IND.maslovIndex_eq (a := (Fin.cons a₀ a : Fin (d + 1) → Circle → S))
    (b := Fin.cons b₀ b) ha' hb' hab' hV (him hVa') (him hVb') hu' hμ'
    (px := Fin.cons e px) (py := Fin.cons e py)
    (by rw [← hpx, appendPoint_mk]) (by rw [← hpy, appendPoint_mk])
    (FR := fun z => FR z * (G z 0 * G z 0) * ((-1) ^ d * V e)) (FH := fun z => FH z * V e)
    (sR := fun φ z => sR φ z * (s φ z * s φ z) * κ φ) (sH := fun φ z => sH φ z * κ φ)
    (fun φ c hc hcφ => by
      obtain ⟨hA, he, hdom⟩ := hpts φ c hcφ
      obtain ⟨hc1, hc0⟩ := hR φ c hc hA
      obtain ⟨hs1, hs0⟩ := hs φ c hc hdom
      exact ⟨(hc1.mul (hs1.mul hs1)).mul continuousWithinAt_const,
        mul_ne_zero (mul_ne_zero hc0 (mul_ne_zero hs0 hs0)) (inv_ne_zero (hκ0 φ he))⟩)
    (fun φ ψ c hc hcφ hcψ => by
      obtain ⟨hA, he, hdom⟩ := hpts φ c hcφ
      obtain ⟨hA', he', hdom'⟩ := hpts ψ c hcψ
      rw [hRg φ ψ c hc hA hA', hsg φ ψ c hc hdom hdom', hκg φ ψ he he', diskExtension_appendDisc,
        pairProd_appendPoint (fun q r => chartSlope_comm φ.1 ψ.1 q r), pairSlope]
      ring)
    (fun φ c hc hcφ => by
      obtain ⟨hA, he, hdom⟩ := hpts φ c hcφ
      simp only [hFR φ c hc hA, hsF φ c hc hdom, diskExtension_appendDisc, selfIncidence,
        discr_appendPoint, fieldProd, pointsProd_appendPoint, hκV, hκ]
      field_simp [hκ0 φ he])
    (fun φ c hc hcφ => by
      obtain ⟨hA, he, -⟩ := hpts φ c hcφ
      obtain ⟨hc1, hc0⟩ := hH φ c hc hA
      exact ⟨hc1.mul continuousWithinAt_const, mul_ne_zero hc0 (inv_ne_zero (hκ0 φ he))⟩)
    (fun φ ψ c hc hcφ hcψ => by
      obtain ⟨hA, he, -⟩ := hpts φ c hcφ
      obtain ⟨hA', he', -⟩ := hpts ψ c hcψ
      rw [hHg φ ψ c hc hA hA', hκg φ ψ he he', diskExtension_appendDisc, pointsProd_appendPoint]
      ring)
    (fun φ c hc hcφ => by
      obtain ⟨hA, he, -⟩ := hpts φ c hcφ
      simp only [hFH φ c hc hA, diskExtension_appendDisc, fieldProd, pointsProd_appendPoint,
        hκV, hκ]
      field_simp [hκ0 φ he])
    ((hnR.mul (hGn.mul hGn)).mul
      (hasWinding_const (mul_ne_zero (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0)) hVe)))
    (hnH.mul (hasWinding_const hVe))
  rw [hsum px qx hpxa hqxb (hpx.trans hqx.symm), hsum py qy hpya hqyb (hpy.trans hqy.symm)] at h2
  omega

end FloerAnalysis.BP
