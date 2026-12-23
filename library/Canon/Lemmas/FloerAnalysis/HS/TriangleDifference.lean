/-
Two classes of triangles with equal jumps on one family differ by a class of disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.HS.EdgeGluing
import Canon.Lemmas.FloerAnalysis.HS.EdgeMatching
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Differences of classes of triangles

Let two classes of triangles have the same first two vertices, and let their multiplicities jump
equally across each curve of the second family at one point.  Then a class of disks on the two
other families joins their third vertices, with the differences of their indices and
multiplicities as index and multiplicities.  The same holds with the roles of the second and third
families interchanged.

## Main results

* `FloerAnalysis.HS.exists_class_difference_second`,
  `FloerAnalysis.HS.exists_class_difference_third`.
* `FloerAnalysis.HS.exists_hasJump_second`, `FloerAnalysis.HS.exists_hasJump_third`: the
  multiplicities of a class have jumps.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' y y' θ v : SymmetricProductSpace S d}

/-- The function gives the multiplicities of a class of triangles at the points off the three
families. -/
def IsTriangleMultiplicities (a b c : Fin d → Circle → S)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (f : S → ℤ) : Prop :=
  ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
    IsTriangleMultiplicity w ψ (f w)

/-- Every class of triangles has its multiplicities. -/
theorem exists_isTriangleMultiplicities
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    ∃ f, IsTriangleMultiplicities a b c ψ f := by
  classical
  refine ⟨fun w => if h : ∃ n, IsTriangleMultiplicity w ψ n then h.choose else 0,
    fun w h₁ h₂ h₃ => ?_⟩
  have h := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
    h₁ h₂ h₃ ψ
  simp only [dif_pos h]
  exact h.choose_spec

/-- The multiplicities are the windings of every representative. -/
theorem IsTriangleMultiplicities.hasWindingAt
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u}
    {f : S → ℤ} (hf : IsTriangleMultiplicities a b c (Quot.mk _ ⟨u, hu⟩) f) (w : S)
    (h₁ : ∀ k, w ∉ range (a k)) (h₂ : ∀ k, w ∉ range (b k)) (h₃ : ∀ k, w ∉ range (c k)) :
    HasWindingAt w u (f w) :=
  (isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c) h₁ h₂ h₃
    hu).1 (hf w h₁ h₂ h₃)

omit [RiemannSurface S] [Nonempty S] in
/-- The reflection negates a jump. -/
theorem hasJump_neg {f : S → ℤ} {g : Circle → S} {t : ℝ} {n : ℤ} (h : HasJump f g t n) :
    HasJump (fun w => -f w) g t (-n) := by
  filter_upwards [h] with ε he
  omega

/-- The multiplicities of a class jump across the second family. -/
theorem exists_hasJump_second (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {f : S → ℤ} (hf : IsTriangleMultiplicities a b c ψ f) {k : Fin d} {t : ℝ}
    (hta : ∀ j, b k (Circle.exp t) ∉ range (a j)) (htc : ∀ j, b k (Circle.exp t) ∉ range (c j)) :
    ∃ j, HasJump f (b k) t j := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨V, hV⟩ := exists_isBoundaryLift hb fun s hs => mem_torus_second u.2 hs
    exact ⟨_, hasJump_second ha hb hc u.2 hV hf.hasWindingAt hta htc⟩

/-- The multiplicities of a class jump across the third family. -/
theorem exists_hasJump_third (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {f : S → ℤ} (hf : IsTriangleMultiplicities a b c ψ f) {k : Fin d} {t : ℝ}
    (hta : ∀ j, c k (Circle.exp t) ∉ range (a j)) (htb : ∀ j, c k (Circle.exp t) ∉ range (b j)) :
    ∃ j, HasJump f (c k) t j := by
  induction ψ using Quot.ind with
  | mk u =>
    have hu := isWhitneyTriangle_comp_conjDisk u.2
    obtain ⟨V, hV⟩ := exists_isBoundaryLift hc fun s hs => mem_torus_second hu hs
    have h := hasJump_second ha hc hb hu hV (f := fun w => -f w)
      (fun w h₁ h₂ h₃ => hasWindingAt_comp_conjDisk (hf.hasWindingAt w h₁ h₃ h₂)) hta htb
    exact ⟨_, by simpa only [neg_neg] using hasJump_neg h⟩

/-- Representatives with equal jumps across the second family are made to agree on its edge. -/
theorem exists_matching_second (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u)
    (hu₀ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y
      u₀) {f f₀ : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      HasWindingAt w u (f w))
    (hf₀ : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      HasWindingAt w u₀ (f₀ w))
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f (b k) t j ∧ HasJump f₀ (b k) t j) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u' ∧
      u.HomotopicWith u'
        (IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
        u' z = u₀ z := by
  obtain ⟨V, hV⟩ := exists_isBoundaryLift hb fun s hs => mem_torus_second hu hs
  obtain ⟨W, hW⟩ := exists_isBoundaryLift hb fun s hs => mem_torus_second hu₀ hs
  refine exists_homotopicWith_eq_on_second hb hu hu₀ hV hW fun k => ?_
  obtain ⟨t, j, hta, htc, hj, hj₀⟩ := hjump k
  have e := (hasJump_second ha hb hc hu hV hf hta htc).unique hj
  have e₀ := (hasJump_second ha hb hc hu₀ hW hf₀ hta htc).unique hj₀
  have hle : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hend : ∀ s ∈ Icc π (3 * π / 2),
      diskExtension u (Complex.exp (s * Complex.I)) =
          diskExtension u₀ (Complex.exp (s * Complex.I)) →
        Circle.exp (V k s) = Circle.exp (W k s) := fun s hs he =>
    congrFun ((isClosedEmbedding_mk_curves hb).injective
      ((hV.2 s hs).trans (he.trans (hW.2 s hs).symm))) k
  refine sub_eq_of_crossCount (hend π (left_mem_Icc.2 hle) ?_)
    (hend (3 * π / 2) (right_mem_Icc.2 hle) ?_) (e.trans e₀.symm)
  · rw [Complex.exp_pi_mul_I, diskExtension, diskExtension, dif_pos (by simp), dif_pos (by simp),
      hu.2.1 _ rfl, hu₀.2.1 _ rfl]
  · rw [exp_three_pi_div_two_mul_I, diskExtension, diskExtension, dif_pos (by simp),
      dif_pos (by simp), hu.1 _ rfl, hu₀.1 _ rfl]

variable (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)

include ha hb hc hab hbc hac in
/-- The index of a class is that of the polygon of each representative. -/
theorem hasPolygonIndex_of_isTriangleIndex
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u)
    {μ : ℤ} (h : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) (Quot.mk _ ⟨u, hu⟩) μ)
    {Θx Θy Θv : ℝ}
    (hΘx : IsCornerAngle SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (b k))
      x Θx)
    (hΘy : IsCornerAngle SymmetricProductSpace.mk (fun k => range (b k)) (fun k => range (c k))
      θ Θy)
    (hΘv : IsCornerAngle SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (c k))
      v Θv) :
    Polygon.HasPolygonIndex SymmetricProductSpace.mk 3 Polygon.triangleTimes
      (Polygon.triangleFamilies a b c) (Polygon.triangleAngles Θx Θy Θv) u μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨m, hm, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u hu)
  obtain rfl : m = μ := (Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
    (Quot.mk _ ⟨u, hu⟩)).unique ⟨u, hu, rfl, hm⟩ h
  exact Polygon.hasPolygonIndex_of_hasTriangleIndex SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac hu hΘx hΘy hΘv hm

include ha hb hc hab hbc hac in
/-- Two classes of triangles with one first and second vertex and equal jumps across the second
family differ by a class of disks between their third vertices. -/
theorem exists_class_difference_second
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b))
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
    (hxa' : x' ∈ torus (range ∘ a)) (hxc' : x' ∈ torus (range ∘ c))
    (hya' : y' ∈ torus (range ∘ a)) (hyc' : y' ∈ torus (range ∘ c))
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ x'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀) (hf : IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f (b k) t j ∧ HasJump f₀ (b k) t j) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x' y',
      IsMaslovIndex (range ∘ a) (range ∘ c) φ (μ - μ₀) ∧
      ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
        IsClassMultiplicity (range ∘ a) (range ∘ c) w φ (f w - f₀ w) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  induction ψ₀ using Quot.ind with
  | mk u₀ =>
    induction ψ using Quot.ind with
    | mk u =>
      obtain ⟨u₀, hu₀⟩ := u₀
      obtain ⟨u, hu⟩ := u
      obtain ⟨u', hu', hhom, hedge⟩ :=
        exists_matching_second ha hb hc hu hu₀ hf.hasWindingAt hf₀.hasWindingAt hjump
      have hclass := (triangleClass_mk_eq_mk_iff hu hu').2 hhom
      rw [hclass] at hμ hf
      obtain ⟨Θx, hΘx, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hb hxa hxb
      obtain ⟨Θθ, hΘθ, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff hb hc hθb hθc
      obtain ⟨Θu, hΘu, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hc hxa' hxc'
      obtain ⟨Θv, hΘv, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hc hya' hyc'
      have hI := hasPolygonIndex_glueAlongEdge SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff
        (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hb hc hu' hu₀
        (h := hedge) (θw := Polygon.bigonAngles Θu Θv)
        (by simp only [Polygon.triangleAngles, Polygon.bigonAngles]; ring)
        (hasPolygonIndex_of_isTriangleIndex ha hb hc hab hbc hac hu' hμ hΘx hΘθ hΘv)
        (hasPolygonIndex_of_isTriangleIndex ha hb hc hab hbc hac hu₀ hμ₀ hΘx hΘθ hΘu)
      refine ⟨Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge) hu' hu₀⟩,
        ⟨_, _, rfl, Polygon.hasMaslovIndex_of_hasPolygonIndex ha hc hΘu hΘv hI⟩,
        fun w h₁ h₂ h₃ => ?_⟩
      obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity
        (a := range ∘ a) (b := range ∘ c) h₁ h₃
        (Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge) hu' hu₀⟩ :
          WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x' y')
      have e := hasWindingAt_glueAlongEdge
        ((CLS.hasClassMultiplicity_iff_hasWindingAt (a := range ∘ a) (b := range ∘ c) h₁ h₃ _).1 hn)
        (hf.hasWindingAt w h₁ h₂ h₃) (hf₀.hasWindingAt w h₁ h₂ h₃)
      exact e ▸ hn

include ha hb hc hab hbc hac in
/-- Two classes of triangles with one second and third vertex and equal jumps across the third
family differ by a class of disks between their first vertices. -/
theorem exists_class_difference_third
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b))
    (hya : y ∈ torus (range ∘ a)) (hyb : y ∈ torus (range ∘ b))
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
    (hya' : y' ∈ torus (range ∘ a)) (hyc' : y' ∈ torus (range ∘ c))
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) y θ y'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀) (hf : IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k, ∃ t j, (∀ i, c k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, c k (Circle.exp t) ∉ range (b i)) ∧ HasJump f (c k) t j ∧ HasJump f₀ (c k) t j) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsMaslovIndex (range ∘ a) (range ∘ b) φ (μ - μ₀) ∧
      ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
        IsClassMultiplicity (range ∘ a) (range ∘ b) w φ (f w - f₀ w) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  induction ψ₀ using Quot.ind with
  | mk u₀ =>
    induction ψ using Quot.ind with
    | mk u =>
      obtain ⟨u₀, hu₀⟩ := u₀
      obtain ⟨u, hu⟩ := u
      have hinv : ∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
          (w.comp conjDisk).comp conjDisk = w := fun w => ContinuousMap.ext fun z =>
        congrArg w (Subtype.ext (by simp [coe_conjDisk]))
      obtain ⟨w', hw', ⟨H⟩, hedge⟩ := exists_matching_second ha hc hb
        (isWhitneyTriangle_comp_conjDisk hu) (isWhitneyTriangle_comp_conjDisk hu₀)
        (fun w h₁ h₂ h₃ => hasWindingAt_comp_conjDisk (hf.hasWindingAt w h₁ h₃ h₂))
        (fun w h₁ h₂ h₃ => hasWindingAt_comp_conjDisk (hf₀.hasWindingAt w h₁ h₃ h₂))
        (fun k => by
          obtain ⟨t, j, h₁, h₂, h₃, h₄⟩ := hjump k
          exact ⟨t, -j, h₁, h₂, hasJump_neg h₃, hasJump_neg h₄⟩)
      have hu' := isWhitneyTriangle_comp_conjDisk hw'
      have hclass : (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x θ y') = Quot.mk _ ⟨w'.comp conjDisk, hu'⟩ :=
        (triangleClass_mk_eq_mk_iff hu hu').2
          ⟨{ toFun := fun p => H (p.1, conjDisk p.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => (H.apply_zero _).trans (DFunLike.congr_fun (hinv u) z)
             map_one_left := fun z => H.apply_one _
             prop' := fun r => isWhitneyTriangle_comp_conjDisk (H.prop r) }⟩
      rw [hclass] at hμ hf
      obtain ⟨Θx, hΘx, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hb hxa hxb
      obtain ⟨Θy, hΘy, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hb hya hyb
      obtain ⟨Θθ, hΘθ, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff hb hc hθb hθc
      obtain ⟨Θv, hΘv, -⟩ := Polygon.exists_cornerAngle_turn SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff ha hc hya' hyc'
      have hI₀ := hasPolygonIndex_comp_conjDisk (a := a) (b := b) (c := c)
        (θ' := fun i => -Polygon.triangleAngles Θy Θθ Θv (2 - i))
        (by simp; ring)
        (hasPolygonIndex_of_isTriangleIndex ha hb hc hab hbc hac hu₀ hμ₀ hΘy hΘθ hΘv)
      have hI := hasPolygonIndex_comp_conjDisk (a := a) (b := b) (c := c)
        (θ' := fun i => -Polygon.triangleAngles Θx Θθ Θv (2 - i))
        (by simp; ring)
        (hasPolygonIndex_of_isTriangleIndex ha hb hc hab hbc hac hu' hμ hΘx hΘθ hΘv)
      rw [hinv] at hI
      have hedge' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
          (z : ℂ).im ≤ 0 → u₀.comp conjDisk z = w' z := fun z h₁ h₂ h₃ =>
        (hedge z h₁ h₂ h₃).symm
      have hI' := hasPolygonIndex_glueAlongEdge SymmetricProductSpace.contMDiff_mk
        SymmetricProductSpace.mk_eq_mk_iff
        (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hc hb
        (isWhitneyTriangle_comp_conjDisk hu₀) hw' (h := hedge')
        (θw := Polygon.bigonAngles Θx Θy)
        (by simp [Polygon.triangleAngles, Polygon.bigonAngles]; ring) hI₀ hI
      rw [show -μ₀ - -μ = μ - μ₀ by ring] at hI'
      refine ⟨Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge')
        (isWhitneyTriangle_comp_conjDisk hu₀) hw'⟩,
        ⟨_, _, rfl, Polygon.hasMaslovIndex_of_hasPolygonIndex ha hb hΘx hΘy hI'⟩,
        fun w h₁ h₂ h₃ => ?_⟩
      obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity
        (a := range ∘ a) (b := range ∘ b) h₁ h₂
        (Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge')
          (isWhitneyTriangle_comp_conjDisk hu₀) hw'⟩ :
          WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y)
      have hw'' := hasWindingAt_comp_conjDisk (hf.hasWindingAt w h₁ h₂ h₃)
      rw [hinv] at hw''
      have e := hasWindingAt_glueAlongEdge
        ((CLS.hasClassMultiplicity_iff_hasWindingAt (a := range ∘ a) (b := range ∘ b) h₁ h₂ _).1 hn)
        (hasWindingAt_comp_conjDisk (hf₀.hasWindingAt w h₁ h₂ h₃)) hw''
      rw [show f w - f₀ w = n by omega]
      exact hn

end FloerAnalysis.HS
