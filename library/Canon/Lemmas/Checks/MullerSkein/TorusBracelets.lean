/-
The product of the bracelets of the curves of the torus.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Skein.LoopBandClass
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Skein.Muller.QuantumBracelet

/-!
# The bracelets of the curves of the torus

The torus has a simple closed curve of every coprime slope `(a, b)`.  Let `C (n a, n b)` be the
class of the bracelet of this curve with the weight `n ≥ 1`, and let `C (0, 0) = 2`.  In the skein
algebra of the torus without marked points these classes multiply by the formula of Frohman and
Gelca.

## Main results

* `Checks.MullerSkein.exists_algHom_skeinModule`: the skein algebra of framed links maps to the
  skein algebra of a marked surface.
* `Checks.MullerSkein.isBraceletClass_torusCurve_iff`: the class of the bracelet of a curve of the
  torus is the image of the threaded element.
* `Checks.MullerSkein.exists_torus_bracelets`: the formula for the products.
-/

open Set Skein Skein.MullerSkein
open scoped Manifold ContDiff

namespace Checks.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- For a surface with any set `P` of marked points there is an algebra map from the skein algebra
of framed links to the skein algebra of the marked surface which keeps the class of a link. -/
theorem exists_algHom_skeinModule [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ B : SkeinModule (thickenedOrientation o) R q →ₐ[R] MullerSkein o P R q,
      ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), B (SkeinModule.mk (thickenedOrientation o) R q K) =
        mk o P R q (RibbonCurl.ofLink P Unit K) := by
  obtain ⟨B, hB⟩ := exists_algHom_skeinModule_tangleSkein P Unit hE o R q
  let π : TangleSkein o P Unit R q →ₗ[R] MullerSkein o P R q :=
    Submodule.mapQ _ (mullerSubmodule o P R q) LinearMap.id (Submodule.span_mono subset_union_left)
  have hπ : ∀ T, π (TangleSkein.mk o P Unit R q T) = mk o P R q T := fun T => rfl
  have hmul : ∀ x y, π (x * y) = π x * π y := by
    intro x y
    induction x using TangleSkein.induction_on with
    | hmk T =>
      induction y using TangleSkein.induction_on with
      | hmk T' => rw [TangleSkein.mk_mul_mk, hπ, hπ, hπ, mk_mul_mk]
      | hzero => simp
      | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | hsmul r y hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
    | hzero => simp
    | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  have hone : π 1 = 1 := by rw [TangleSkein.one_def, hπ, one_def]
  exact ⟨(AlgHom.ofLinearMap π hone hmul).comp B, fun K => congrArg π (hB K)⟩

/-- On a surface without boundary the class of a vertical band over a closed curve is the image of
the class of the curve. -/
theorem mk_eq_of_isBandOver [T2Space S] [BoundarylessManifold I S] {o : Manifold.Orientation I S}
    {R : Type*} [CommRing R] {q : Rˣ}
    {B : SkeinModule (thickenedOrientation o) R q →ₐ[R] MullerSkein o ∅ R q}
    (hB : ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      B (SkeinModule.mk (thickenedOrientation o) R q K) = mk o ∅ R q (RibbonCurl.ofLink ∅ Unit K))
    {T : MarkedTangle I (∅ : Set S)} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hT : IsQuantumBracelet.IsBandOver T γ η r) :
    mk o ∅ R q T = B (curveClass o R q (γ '' Icc 0 1)) := by
  obtain ⟨U, hU, -, hiso⟩ := exists_isotopic_prod_Icc_of_verticalBand hT (inter_empty _)
  obtain ⟨K, rfl⟩ := StatedTangle.exists_ofLink_eq Unit U
  rw [curveClass_eq_mk_of_coe_eq o R q hU, hB, mk_eq_of_isotopic o ∅ R q hiso]

/-- The curve of a coprime slope on the torus carries a vertical band. -/
theorem exists_isBandOver_slopeParam {a b : ℤ} (h : IsCoprime a b) :
    ∃ T : MarkedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle)),
      IsQuantumBracelet.IsBandOver T (Torus.slopeParam a b) (fun _ => 0) 1 := by
  have hinj : ∀ t t', Torus.slopeParam a b t = Torus.slopeParam a b t' → ∃ k : ℤ, t' = t + k :=
    fun _ _ e => (Torus.slopeParam_eq_iff h).1 e
  have hb := isBandFamily_verticalBand_const (I := (𝓡 1).prod (𝓡 1)) (n := 1)
    (γ := fun _ => Torus.slopeParam a b) (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => Torus.contMDiff_slopeParam a b) (fun _ => Torus.periodic_slopeParam a b)
    (fun _ => Torus.mfderiv_slopeParam_ne_zero h.ne_zero_or_ne_zero) (fun _ => hinj)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  exact ⟨linkTangle ∅ Unit hb, one_pos, fun _ ht _ ht' e => eq_or_ends_of_exists_int hinj ht ht' e,
    bandSet_verticalBand_eq_image one_pos (Torus.periodic_slopeParam a b) (fun _ => rfl),
    Or.inl (isTangleParam_of_isBandFamily hb _)⟩

/-- The curve of a coprime slope on the torus, with any weight, is an integer lamination. -/
theorem isIntegerLamination_torusCurve {a b : ℤ} (h : IsCoprime a b) (n : ℕ) :
    MarkedSurface.IsIntegerLamination (∅ : Set (Circle × Circle))
      (Finsupp.single (torusCurve a b) n) := by
  obtain ⟨u, w, huw⟩ := h
  let f := (Torus.linDiffeomorph (a := a) (b := -w) (c := b) (d := u)
    (by linarith)).toHomeomorph
  have hf : f '' {q : Circle × Circle | q.2 = 1} = torusCurve a b := by
    have h1 : {q : Circle × Circle | q.2 = 1} = torusCurve 1 0 := by
      ext ⟨z, w⟩
      simp [torusCurve, eq_comm]
    have h2 := Torus.linMap_image_range_slopeMap a (-w) b u 1 0
    simp only [mul_one, mul_zero, add_zero] at h2
    exact h1 ▸ h2
  have key : ∀ C ∈ (Finsupp.single (torusCurve a b) n).support, C = torusCurve a b := fun C hC =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset hC)
  refine ⟨fun C hC => ?_, fun C hC C' hC' hne => absurd ((key C hC).trans (key C' hC').symm) hne⟩
  rw [key C hC, ← hf]
  have h2 := MarkedSurface.isIrreducible_torus_loop.image f
  have h3 := MarkedSurface.isConnected_torus_loop.image f f.continuous.continuousOn
  rw [image_empty] at h2
  rw [sdiff_empty] at h3 ⊢
  exact ⟨h2, h3⟩

/-- Let `B` be the map from the skein algebra of framed links to the skein algebra of the torus
without marked points.  The class of the bracelet of the curve of slope `(a, b)` with weight `n` is
the image under `B` of the threaded element of `(n a, n b)`. -/
theorem isBraceletClass_torusCurve_iff {R : Type*} [CommRing R] {v : Rˣ}
    {B : SkeinModule (thickenedOrientation Surface.torusOrientation) R (v ^ 2) →ₐ[R]
      MullerSkein Surface.torusOrientation ∅ R (v ^ 2)}
    (hB : ∀ K, B (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R (v ^ 2) K) =
      mk Surface.torusOrientation ∅ R (v ^ 2) (RibbonCurl.ofLink ∅ Unit K))
    {a b : ℤ} (h : IsCoprime a b) {n : ℕ} (hn : n ≠ 0)
    (x : MullerSkein Surface.torusOrientation ∅ R (v ^ 2)) :
    IsBraceletClass Surface.torusOrientation ∅ R v (Finsupp.single (torusCurve a b) n) x ↔
      x = B (torusThreaded R (v ^ 2) (n * a, n * b)) := by
  have hthr : B (torusThreaded R (v ^ 2) (n * a, n * b)) = Polynomial.aeval
      (B (curveClass Surface.torusOrientation R (v ^ 2) (torusCurve a b)))
      (Polynomial.Chebyshev.C R n) := by
    rw [Polynomial.aeval_algHom_apply]
    exact congrArg B (torusThreaded_zsmul R (v ^ 2) (u := (a, b)) h n)
  have hprod : ∀ (m : ℤ) (y : MullerSkein Surface.torusOrientation ∅ R (v ^ 2)),
      IsQuantumBracelet.IsProduct Surface.torusOrientation ∅ R (v ^ 2)
        (Finsupp.single (torusCurve a b) n) m y ↔
          m = 0 ∧ y = B (torusThreaded R (v ^ 2) (n * a, n * b)) := by
    intro m y
    have hs : (Finsupp.single (torusCurve a b) n).support.toList = [torusCurve a b] := by
      rw [Finsupp.support_single _ hn, Finset.toList_singleton]
    constructor
    · rintro ⟨j, C, γ, η, r, T, hl, hT, rfl, rfl⟩
      rw [hs, List.perm_singleton] at hl
      obtain rfl : j = 1 := by simpa using congrArg List.length hl
      have hC : C 0 = torusCurve a b := by simpa using hl
      refine ⟨by simp [IsQuantumBracelet.exponent, IsQuantumBracelet.selfExponent], ?_⟩
      simp [hC, hthr, mk_eq_of_isBandOver hB (hT 0).2, (hT 0).1]
    · rintro ⟨rfl, rfl⟩
      obtain ⟨T, hT⟩ := exists_isBandOver_slopeParam h
      have hC : Torus.slopeParam a b '' Icc 0 1 = torusCurve a b :=
        (image_Icc_eq_range_of_periodic (Torus.periodic_slopeParam a b)).trans
          (Torus.range_slopeParam a b)
      refine ⟨1, fun _ => torusCurve a b, fun _ => Torus.slopeParam a b, fun _ _ => 0, fun _ => 1,
        fun _ => T, by simp [hs], fun _ => ⟨hC, hT⟩, ?_, ?_⟩
      · simp [IsQuantumBracelet.exponent, IsQuantumBracelet.selfExponent]
      · simp [hthr, mk_eq_of_isBandOver hB hT, hC]
  refine ⟨fun hx => ?_, fun hx => ⟨⟨by simp, finite_empty, empty_subset _⟩,
    isIntegerLamination_torusCurve h n, ⟨0, _, (hprod _ _).2 ⟨rfl, rfl⟩⟩, fun m y hy => ?_⟩⟩
  · simpa using hx.2.2.2 0 _ ((hprod _ _).2 ⟨rfl, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := (hprod m y).1 hy
    simpa using hx

/-- **Products of bracelets on the torus.**  For every coprime pair `(a, b)` and every weight
`n ≥ 1` let `C (n a, n b)` be the class of the bracelet of the curve of slope `(a, b)` with weight
`n`, and let `C (0, 0) = 2`.  Then
`C (a, b) * C (c, d) = q ^ (a d - b c) C (a + c, b + d) + q ^ (b c - a d) C (a - c, b - d)`,
where `q = v ^ 2` is the parameter of the skein algebra. -/
theorem exists_torus_bracelets (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ C : ℤ × ℤ → MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) R (v ^ 2),
      C (0, 0) = 2 ∧
      (∀ a b : ℤ, IsCoprime a b → ∀ n : ℕ, n ≠ 0 → ∀ x,
        IsBraceletClass Surface.torusOrientation ∅ R v (Finsupp.single (torusCurve a b) n) x ↔
          x = C (n * a, n * b)) ∧
      ∀ a b c d : ℤ, C (a, b) * C (c, d) =
        (((v ^ 2) ^ (a * d - b * c) : Rˣ) : R) • C (a + c, b + d) +
          (((v ^ 2) ^ (b * c - a * d) : Rˣ) : R) • C (a - c, b - d) := by
  obtain ⟨B, hB⟩ := exists_algHom_skeinModule (by simp) Surface.torusOrientation
    (∅ : Set (Circle × Circle)) R (v ^ 2)
  refine ⟨fun u => B (torusThreaded R (v ^ 2) u),
    (congrArg B (torusThreaded_isThreadedFamily R (v ^ 2)).1).trans (map_ofNat B 2),
    fun a b h n hn x => isBraceletClass_torusCurve_iff hB h hn x, fun a b c d => ?_⟩
  rw [← map_mul, torusThreaded_mul_eq, map_add, map_smul, map_smul, neg_sub]

end Checks.MullerSkein
