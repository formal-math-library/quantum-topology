import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Manifold3.SeifertFibred.TubeEnd
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Topology.CollarVertical
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration

/-!
# The linear model of a Seifert fibration of the three-sphere

Let the base of a Seifert fibration of the three-sphere be the Riemann sphere, regular off `0` and
`∞`.  The tubes over `0` and `∞` and the collar between them carry linear coordinates, which define
a map of the sphere onto itself that takes the orbits of a linear action to the fibres.  Its point
inverses are the orbits of a finite free action, so it is a covering, hence a homeomorphism; in
particular the two meridians meet once.

## Main results

* `Manifold3.SeifertFibration.injective_of_cyclic_fibres`: a map onto a simply connected space
  whose point inverses are the orbits of a free cyclic rotation is injective.
* `Manifold3.SeifertFibration.exists_closedModel`: the linear model.
-/

open Set Function Topology
open Canon.SphereThree
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne)
open Jordan (dir)

namespace Manifold3

/-- The two coordinates of a point of the sphere do not both vanish. -/
theorem secondCoord_ne_zero_of_firstCoord_eq_zero {x : Canon.SphereThree} (h : firstCoord x = 0) :
    secondCoord x ≠ 0 := fun h' => by
  have := normSq_firstCoord_add x
  simp [h, h'] at this

/-- The coordinates have norms of square sum one. -/
theorem norm_sq_coord_add (x : Canon.SphereThree) :
    ‖firstCoord x‖ ^ 2 + ‖secondCoord x‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_firstCoord_add]

namespace SeifertFibration

/-- A continuous map of the sphere onto a simply connected Hausdorff space whose point inverses
are the orbits of the rotations `(η ^ (-k), η)`, `η ^ m = 1`, acting freely, is injective. -/
theorem injective_of_cyclic_fibres {X : Type*} [TopologicalSpace X] [T2Space X]
    [SimplyConnectedSpace X] {P : Canon.SphereThree → X} (hP : Continuous P) (hs : Surjective P)
    {m k : ℤ} (hm : m ≠ 0) (hfree : ∀ η : Circle, η ^ m = 1 → η ^ (-k) = 1 → η = 1)
    (hfib : ∀ x y, P x = P y ↔ ∃ η : Circle, η ^ m = 1 ∧
      firstCoord y = ((η ^ (-k) : Circle) : ℂ) * firstCoord x ∧
        secondCoord y = (η : ℂ) * secondCoord x) : Injective P := by
  let H : Subgroup Circle := (zpowGroupHom m).ker
  have hmem : ∀ η : Circle, η ∈ H ↔ η ^ m = 1 := fun η => Iff.rfl
  have : Finite H := by
    refine (Set.finite_of_ncard_ne_zero (s := {θ : Circle | θ ^ m = 1}) ?_).to_subtype
    rw [ncard_zpow_eq_one hm]
    exact Int.natAbs_ne_zero.2 hm
  have hpt : ∀ (η : H) (x : Canon.SphereThree),
      Complex.normSq ((((η : Circle) ^ (-k) : Circle) : ℂ) * firstCoord x) +
        Complex.normSq (((η : Circle) : ℂ) * secondCoord x) = 1 := fun η x => by
    simp [Complex.normSq_mul, normSq_firstCoord_add]
  let _ : MulAction H Canon.SphereThree :=
    { smul := fun η x => ofCoords _ _ (hpt η x)
      one_smul := fun x => ext_coord (by simp [HSMul.hSMul, SMul.smul])
        (by simp [HSMul.hSMul, SMul.smul])
      mul_smul := fun η η' x => ext_coord
        (by simp [HSMul.hSMul, SMul.smul, mul_zpow, mul_assoc, mul_left_comm])
        (by simp [HSMul.hSMul, SMul.smul, mul_assoc]) }
  have hsmul : ∀ (η : H) (x : Canon.SphereThree),
      firstCoord (η • x) = (((η : Circle) ^ (-k) : Circle) : ℂ) * firstCoord x ∧
        secondCoord (η • x) = ((η : Circle) : ℂ) * secondCoord x := fun η x =>
    ⟨firstCoord_ofCoords _ _ _, secondCoord_ofCoords _ _ _⟩
  have : ContinuousConstSMul H Canon.SphereThree := ⟨fun η =>
    continuous_ofCoords (continuous_const.mul continuous_firstCoord)
      (continuous_const.mul continuous_secondCoord) (hpt η)⟩
  have : IsCancelSMul H Canon.SphereThree := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro η x hx
    obtain ⟨h1, h2⟩ := hsmul η x
    rw [hx] at h1 h2
    refine Subtype.ext ?_
    by_cases h : secondCoord x = 0
    · have hf : firstCoord x ≠ 0 := fun hf => secondCoord_ne_zero_of_firstCoord_eq_zero hf h
      have hk : (η : Circle) ^ (-k) = 1 :=
        Circle.coe_injective (by simpa using (mul_eq_right₀ hf).1 h1.symm)
      exact hfree η ((hmem η).1 η.2) hk
    · exact Circle.coe_injective (by simpa using (mul_eq_right₀ h).1 h2.symm)
  have hcov :=
    (hP.isClosedMap.isQuotientMap hP hs).isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (G := H) fun {x y} => by
      refine ⟨fun h => ?_, fun ⟨η, hη⟩ => ?_⟩
      · obtain ⟨η, hη, h1, h2⟩ := (hfib y x).1 h.symm
        exact ⟨⟨η, (hmem η).2 hη⟩, ext_coord ((hsmul _ y).1.trans h1.symm)
          ((hsmul _ y).2.trans h2.symm)⟩
      · obtain ⟨h1, h2⟩ := hsmul η y
        rw [show η • y = x from hη] at h1 h2
        exact ((hfib y x).2 ⟨η, (hmem η).1 η.2, h1, h2⟩).symm
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact hcov.isCoveringMap.injective_of_simplyConnectedSpace

variable {U : Set Canon.SphereThree}

/-- **The linear model.**  A Seifert fibration of the three-sphere over the Riemann sphere,
regular off `0` and `∞`, is that of the orbits of `θ • (z₁, z₂) = (θ ^ a * z₁, θ ^ b * z₂)` for
coprime `a` and `b`, up to a homeomorphism of the sphere. -/
theorem exists_closedModel (hU : U = univ) (S : SeifertFibration ↥U)
    (ψ : Quotient S.fibres ≃ₜ OnePoint ℂ)
    (hψ : ∀ x, ψ (S.fibreMk x) ≠ ((0 : ℂ) : OnePoint ℂ) →
      ψ (S.fibreMk x) ≠ OnePoint.infty → S.fibreMk x ∈ S.regularPart) :
    ∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ∃ h : Canon.SphereThree ≃ₜ Canon.SphereThree,
        ∀ x y, S.SameFibre x y ↔ ∃ θ : Circle,
          firstCoord (h y) = ((θ ^ a : Circle) : ℂ) * firstCoord (h x) ∧
          secondCoord (h y) = ((θ ^ b : Circle) : ℂ) * secondCoord (h x) := by
  subst hU
  have hM := boundary_eq_empty_of_isOpen_sphere (U := (univ : Set Canon.SphereThree)) isOpen_univ
  have : SimplyConnectedSpace Canon.SphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace ↥(univ : Set Canon.SphereThree) :=
    (Homeomorph.Set.univ Canon.SphereThree).toHomotopyEquiv.simplyConnectedSpace
  have hz : ∀ {x : Canon.SphereThree}, firstCoord x = 0 → secondCoord x ≠ 0 :=
    secondCoord_ne_zero_of_firstCoord_eq_zero
  -- the two charts and the tubes over them
  let j0 : ℂ → Quotient S.fibres := fun v => ψ.symm (v : OnePoint ℂ)
  let j1 : ℂ → Quotient S.fibres := fun v => ψ.symm (sphereInv (v : OnePoint ℂ))
  have hj0 : IsOpenEmbedding j0 := ψ.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hj1 : IsOpenEmbedding j1 :=
    (sphereInvHomeomorph.trans ψ.symm).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  obtain ⟨p, q, φ0, ρ0, hρ0, hT0, hφ0⟩ := S.exists_adapted_tube hM hj0
  obtain ⟨p', q', φ1, ρ1, hρ1, hT1, hφ1⟩ := S.exists_adapted_tube hM hj1
  have hval : ∀ {v : OnePoint ℂ} {b : Quotient S.fibres}, b = ψ.symm v → ψ b = v :=
    fun h => by rw [h, ψ.apply_symm_apply]
  -- the collar over the punctured plane
  let aB : Circle × ℝ → Quotient S.fibres := fun w => j0 ((Real.exp w.2 : ℂ) * (w.1 : ℂ))
  have haB : IsOpenEmbedding aB := by
    refine hj0.comp ?_
    have h : IsOpenEmbedding fun w : Circle × ℝ => Real.exp w.2 • (w.1 : ℂ) :=
      Schoenflies.isOpenEmbedding_exp_smul (E := ℂ)
    simpa only [Complex.real_smul] using h
  have haB0 : ∀ w : Circle × ℝ, ((Real.exp w.2 : ℂ) * (w.1 : ℂ)) ≠ 0 := fun w =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  have hreg : range aB ⊆ S.regularPart := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx⟩ := S.fibreMk_surjective (aB w)
    rw [← hx]
    refine hψ x ?_ ?_ <;> rw [hval hx]
    · exact fun h => haB0 w (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _
  obtain ⟨e, hec, her, hep⟩ := S.exists_isFibredCollar isOpen_univ haB hreg
  let e₀ : (Circle × Circle) × ℝ → ↥(univ : Set Canon.SphereThree) := fun w => ⟨e w, trivial⟩
  have he₀ : IsOpenEmbedding e₀ :=
    IsOpenEmbedding.of_comp _ isOpen_univ.isOpenEmbedding_subtypeVal hec.isOpenEmbedding
  have hπe : ∀ w, S.fibreMk (e₀ w) = aB (w.1.1, w.2) := fun w => (hep w).2
  have hrange : ∀ x, S.fibreMk x ∈ range aB → ∃ w, e₀ w = x := fun x hx => by
    obtain ⟨w, hw⟩ := (Set.ext_iff.1 her x).2 hx
    exact ⟨w, Subtype.ext hw⟩
  have hfib : ∀ z x, S.fibreMk x = S.fibreMk (e₀ z) → ∃ v, e₀ ((z.1.1, v), z.2) = x := by
    intro z x hx
    obtain ⟨w, rfl⟩ := hrange x ⟨_, (hx.trans (hπe z)).symm⟩
    rw [hπe, hπe] at hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (haB.injective hx)
    refine ⟨w.1.2, ?_⟩
    rw [← (show w.1.1 = z.1.1 from h1), ← (show w.2 = z.2 from h2)]
  -- the vertical angles of the tubes and their interpolation
  obtain ⟨β, α, hαβ⟩ : ∃ β α : ℤ, (q : ℤ) * β + p * α = 1 := by
    obtain ⟨A, B, h⟩ := hT0.isCoprime
    exact ⟨B, A, by linear_combination h⟩
  obtain ⟨β', α', hαβ'⟩ : ∃ β α : ℤ, (q' : ℤ) * β + p' * α = 1 := by
    obtain ⟨A, B, h⟩ := hT1.isCoprime
    exact ⟨B, A, by linear_combination h⟩
  let t₁ : ℝ := -Real.log ρ1
  let t₀ : ℝ := min (Real.log ρ0) t₁
  have hexp0 : ∀ t < t₀, Real.exp t < ρ0 := fun t ht =>
    (Real.lt_log_iff_exp_lt hρ0).1 (ht.trans_le (min_le_left _ _))
  have hexp1 : ∀ t, t₁ < t → Real.exp (-t) < ρ1 := fun t ht =>
    (Real.lt_log_iff_exp_lt hρ1).1 (by linarith [show t₁ = -Real.log ρ1 from rfl])
  obtain ⟨F0, hF0c, hF0b, hF0⟩ := hT0.exists_vertical (A := Iio t₀) (l := Real.exp) (σ := id)
    hρ0 hφ0 hαβ he₀.continuous he₀.injective hfib (fun t ht => ⟨Real.exp_pos t, hexp0 t ht⟩)
    fun z _ => hπe z
  have hj10 : ∀ (t : ℝ) (u : Circle),
      j1 ((Real.exp (-t) : ℂ) * ((u⁻¹ : Circle) : ℂ)) = j0 ((Real.exp t : ℂ) * (u : ℂ)) := by
    intro t u
    simp only [j0, j1]
    rw [sphereInv_coe_of_ne (haB0 (u⁻¹, -t))]
    congr 3
    rw [mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, ← Circle.coe_inv, inv_inv]
  obtain ⟨F1, hF1c, hF1b, hF1⟩ := hT1.exists_vertical (A := Ioi t₁)
    (l := fun t => Real.exp (-t)) (σ := fun u => u⁻¹)
    hρ1 hφ1 hαβ' he₀.continuous he₀.injective hfib (fun t ht => ⟨Real.exp_pos _, hexp1 t ht⟩)
    fun z _ => (hπe z).trans (hj10 _ _).symm
  obtain ⟨Φ, ε0, k0, ε1, k1, hε0, hε1, hΦ, hΦ0, hΦ1⟩ :=
    CollarVertical.exists_homeomorph (min_le_right (Real.log ρ0) t₁) hF0c hF0b hF1c hF1b
  have hεε0 : ε0 * ε0 = 1 := by rcases hε0 with rfl | rfl <;> rfl
  have hεε1 : ε1 * ε1 = 1 := by rcases hε1 with rfl | rfl <;> rfl
  let e' : (Circle × Circle) × ℝ → ↥(univ : Set Canon.SphereThree) := fun w => e₀ (Φ.symm w)
  have he' : IsOpenEmbedding e' := he₀.comp Φ.symm.isOpenEmbedding
  have hΦs : ∀ w, (Φ.symm w).1.1 = w.1.1 ∧ (Φ.symm w).2 = w.2 := fun w => by
    have h := hΦ (Φ.symm w)
    rw [Φ.apply_symm_apply] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hπe' : ∀ w, S.fibreMk (e' w) = j0 ((Real.exp w.2 : ℂ) * (w.1.1 : ℂ)) := fun w => by
    rw [hπe, (hΦs w).1, (hΦs w).2]
  obtain ⟨α₀, β₀, hα₀, hβ₀⟩ : ∃ α₀ β₀ : ℤ, α₀ = α * ε0 + q * k0 ∧ β₀ = β * ε0 + -p * k0 :=
    ⟨_, _, rfl, rfl⟩
  obtain ⟨α₁, β₁, hα₁, hβ₁⟩ : ∃ α₁ β₁ : ℤ, α₁ = α' * ε1 + q' * -k1 ∧ β₁ = β' * ε1 + -p' * -k1 :=
    ⟨_, _, rfl, rfl⟩
  have hdet0 : (q : ℤ) * β₀ + p * α₀ = ε0 := by
    subst hα₀ hβ₀; linear_combination ε0 * hαβ
  have hdet1 : (q' : ℤ) * β₁ + p' * α₁ = ε1 := by
    subst hα₁ hβ₁; linear_combination ε1 * hαβ'
  have hend0 : ∀ w, w.2 ≤ t₀ - 2 → ∃ a, e' w = φ0 a ∧ a.1 ≠ 0 ∧
      dir a.1 ^ (q : ℤ) * a.2 ^ (-p) = w.1.1 ∧ dir a.1 ^ α₀ * a.2 ^ β₀ = w.1.2 := by
    intro w hw
    obtain ⟨a, ha, ha0, hau, haF⟩ := hF0 (Φ.symm w)
      (show (Φ.symm w).2 < t₀ by rw [(hΦs w).2]; linarith)
    rw [(hΦs w).1] at hau
    have hV := hΦ0 (Φ.symm w) (by rw [(hΦs w).2]; exact hw)
    rw [Φ.apply_symm_apply, (hΦs w).1, haF] at hV
    refine ⟨a, ha, ha0, hau, ?_⟩
    rw [hV, ← show id w.1.1 = w.1.1 from rfl, ← hau, mul_zpow_mul_zpow, ← hα₀, ← hβ₀]
  have hend1 : ∀ w, t₁ + 2 ≤ w.2 → ∃ a, e' w = φ1 a ∧ a.1 ≠ 0 ∧
      dir a.1 ^ (q' : ℤ) * a.2 ^ (-p') = w.1.1⁻¹ ∧ dir a.1 ^ α₁ * a.2 ^ β₁ = w.1.2 := by
    intro w hw
    obtain ⟨a, ha, ha0, hau, haF⟩ := hF1 (Φ.symm w)
      (show t₁ < (Φ.symm w).2 by rw [(hΦs w).2]; linarith)
    rw [(hΦs w).1] at hau
    have hV := hΦ1 (Φ.symm w) (by rw [(hΦs w).2]; exact hw)
    rw [Φ.apply_symm_apply, (hΦs w).1, haF] at hV
    refine ⟨a, ha, ha0, hau, ?_⟩
    rw [hV, ← inv_inv w.1.1, ← hau, inv_zpow', mul_zpow_mul_zpow, ← hα₁, ← hβ₁]
  have hmid : ∀ x (v : ℂ), ψ (S.fibreMk x) = (v : OnePoint ℂ) → v ≠ 0 →
      ∃ w, e' w = x ∧ (Real.exp w.2 : ℂ) * (w.1.1 : ℂ) = v := by
    intro x v hx hv
    have hxb : S.fibreMk x = j0 v := by rw [← ψ.symm_apply_apply (S.fibreMk x), hx]
    have h : S.fibreMk x ∈ range aB := by
      refine ⟨(dir v, Real.log ‖v‖), ?_⟩
      simp only [aB, Real.exp_log (norm_pos_iff.2 hv), Jordan.norm_mul_dir hv, hxb]
    obtain ⟨w, rfl⟩ := hrange x h
    refine ⟨Φ w, by simp [e'], ?_⟩
    have := hπe' (Φ w)
    simp only [e', Φ.symm_apply_apply] at this
    exact hj0.injective (this.symm.trans hxb)
  let s₀ : ℝ := Real.exp (t₀ - 2)
  let s₁ : ℝ := Real.exp (-(t₁ + 2))
  have hs₀ρ : s₀ < ρ0 := hexp0 _ (by linarith)
  have hs₁ρ : s₁ < ρ1 := hexp1 _ (by linarith)
  -- the meridians are not homologous in the collar
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = q * α₁ + q' * α₀ := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = q * β₁ - p' * α₀ := ⟨_, rfl⟩
    classical
    let χ : ↥(univ : Set Canon.SphereThree) → Circle := fun x =>
      if ψ (S.fibreMk x) = ((0 : ℂ) : OnePoint ℂ) then (invFun φ0 x).2 ^ ε0
      else if ψ (S.fibreMk x) = OnePoint.infty then (invFun φ1 x).2 ^ c
      else (invFun e' x).1.1 ^ (-α₀) * (invFun e' x).1.2 ^ (q : ℤ)
    have hinvc : ∀ {Y : Type} [TopologicalSpace Y] [Nonempty Y]
        {f : Y → ↥(univ : Set Canon.SphereThree)}, IsOpenEmbedding f →
          ∀ y, ContinuousAt (invFun f) (f y) := fun hf y => by
      rw [← hf.continuousAt_iff, show invFun _ ∘ _ = id from
        funext (leftInverse_invFun hf.injective)]
      exact continuousAt_id
    have hχ0 : ∀ x (v : ℂ), ψ (S.fibreMk x) = (v : OnePoint ℂ) → ‖v‖ < s₀ →
        ∃ a, φ0 a = x ∧ χ x = a.2 ^ ε0 := by
      intro x v hx hv
      obtain ⟨a, ha, -⟩ := hT0.exists_eq_of_fibreMk_eq hρ0 hφ0 (hv.trans hs₀ρ)
        (show S.fibreMk x = j0 v by rw [← ψ.symm_apply_apply (S.fibreMk x), hx])
      refine ⟨a, ha, ?_⟩
      have hinv : invFun φ0 x = a := by rw [← ha, leftInverse_invFun hT0.isOpenEmbedding.injective]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp only [χ, if_pos hx, hinv]
      · obtain ⟨w, hw, hwv⟩ := hmid x v hx hv0
        have hwt : w.2 ≤ t₀ - 2 := by
          rw [← hwv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le] at hv
          exact (Real.exp_lt_exp.1 hv).le
        obtain ⟨b, hb, -, hbu, hbV⟩ := hend0 w hwt
        have hab : b = a := hT0.isOpenEmbedding.injective (by rw [← hb, hw, ha])
        subst hab
        simp only [χ, hx, OnePoint.coe_eq_coe, if_neg hv0, if_neg (OnePoint.coe_ne_infty v)]
        rw [← hw, leftInverse_invFun he'.injective, ← hbu, ← hbV, mul_zpow_mul_zpow,
          show (q : ℤ) * -α₀ + α₀ * q = 0 by ring,
          show -p * -α₀ + β₀ * q = ε0 by linear_combination hdet0, zpow_zero, one_mul]
    have hχ1 : ∀ x (v : ℂ), ψ (S.fibreMk x) = sphereInv (v : OnePoint ℂ) → ‖v‖ < s₁ →
        ∃ a, φ1 a = x ∧ χ x = a.2 ^ c := by
      intro x v hx hv
      obtain ⟨a, ha, -⟩ := hT1.exists_eq_of_fibreMk_eq hρ1 hφ1 (hv.trans hs₁ρ)
        (show S.fibreMk x = j1 v by rw [← ψ.symm_apply_apply (S.fibreMk x), hx])
      refine ⟨a, ha, ?_⟩
      have hinv : invFun φ1 x = a := by rw [← ha, leftInverse_invFun hT1.isOpenEmbedding.injective]
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [Canon.Models.RiemannSphereOnePoint.sphereInv_zero] at hx
        simp only [χ, hx, OnePoint.infty_ne_coe, if_false, if_true, hinv]
      · rw [sphereInv_coe_of_ne hv0] at hx
        obtain ⟨w, hw, hwv⟩ := hmid x _ hx (inv_ne_zero hv0)
        have hwt : t₁ + 2 ≤ w.2 := by
          have hn : Real.exp w.2 = ‖v‖⁻¹ := by
            rw [← norm_inv, ← hwv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le]
          have hv' : Real.exp (-w.2) < Real.exp (-(t₁ + 2)) := by
            rwa [Real.exp_neg, hn, inv_inv]
          linarith [Real.exp_lt_exp.1 hv']
        obtain ⟨b, hb, -, hbu, hbV⟩ := hend1 w hwt
        have hab : b = a := hT1.isOpenEmbedding.injective (by rw [← hb, hw, ha])
        subst hab
        simp only [χ, hx, OnePoint.coe_eq_coe, if_neg (inv_ne_zero hv0),
          if_neg (OnePoint.coe_ne_infty v⁻¹)]
        rw [← hw, leftInverse_invFun he'.injective, ← inv_inv w.1.1, inv_zpow', neg_neg, ← hbu,
          ← hbV, mul_zpow_mul_zpow, show (q' : ℤ) * α₀ + α₁ * q = 0 by
            linear_combination h0 - hd, show -p' * α₀ + β₁ * q = c by rw [hc]; ring, zpow_zero,
          one_mul]
    have hψπ : Continuous fun x => ψ (S.fibreMk x) := ψ.continuous.comp S.continuous_fibreMk
    have hχc : Continuous χ := continuous_iff_continuousAt.2 fun x => by
      by_cases h0x : ψ (S.fibreMk x) = ((0 : ℂ) : OnePoint ℂ)
      · obtain ⟨a, ha, -⟩ := hχ0 x 0 h0x (by simpa using Real.exp_pos _)
        refine ContinuousAt.congr (f := fun y => (invFun φ0 y).2 ^ ε0)
          ((continuous_snd.continuousAt.comp (ha ▸ hinvc hT0.isOpenEmbedding a)).zpow ε0) ?_
        have hW := (OnePoint.isOpenEmbedding_coe.isOpenMap _
          (Metric.isOpen_ball (x := (0 : ℂ)) (ε := s₀))).preimage hψπ
        filter_upwards [hW.mem_nhds ⟨0, Metric.mem_ball_self (Real.exp_pos _), h0x.symm⟩]
          with y ⟨v, hv, hy⟩
        obtain ⟨b, hb, hχb⟩ := hχ0 y v hy.symm (mem_ball_zero_iff.1 hv)
        rw [hχb, ← hb, leftInverse_invFun hT0.isOpenEmbedding.injective]
      by_cases h1x : ψ (S.fibreMk x) = OnePoint.infty
      · obtain ⟨a, ha, -⟩ := hχ1 x 0
          (h1x.trans Canon.Models.RiemannSphereOnePoint.sphereInv_zero.symm)
          (by simpa using Real.exp_pos _)
        refine ContinuousAt.congr (f := fun y => (invFun φ1 y).2 ^ c)
          ((continuous_snd.continuousAt.comp (ha ▸ hinvc hT1.isOpenEmbedding a)).zpow c) ?_
        have hW := ((sphereInvHomeomorph.isOpenEmbedding.comp
          OnePoint.isOpenEmbedding_coe).isOpenMap _
          (Metric.isOpen_ball (x := (0 : ℂ)) (ε := s₁))).preimage hψπ
        filter_upwards [hW.mem_nhds ⟨0, Metric.mem_ball_self (Real.exp_pos _), by
          rw [comp_apply]; exact
            Canon.Models.RiemannSphereOnePoint.sphereInv_zero.trans h1x.symm⟩] with y ⟨v, hv, hy⟩
        obtain ⟨b, hb, hχb⟩ := hχ1 y v hy.symm (mem_ball_zero_iff.1 hv)
        rw [hχb, ← hb, leftInverse_invFun hT1.isOpenEmbedding.injective]
      obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h1x
      obtain ⟨w, hw, -⟩ := hmid x v hv.symm fun h => h0x (by rw [← hv, h])
      have hi : ContinuousAt (invFun e') x := hw ▸ hinvc he' w
      refine ContinuousAt.congr
        (f := fun y => (invFun e' y).1.1 ^ (-α₀) * (invFun e' y).1.2 ^ (q : ℤ))
        (((continuous_fst.comp continuous_fst).continuousAt.comp hi).zpow _ |>.mul
          (((continuous_snd.comp continuous_fst).continuousAt.comp hi).zpow _)) ?_
      filter_upwards [(isOpen_ne.preimage hψπ).mem_nhds h0x,
        (isOpen_ne.preimage hψπ).mem_nhds h1x] with y hy0 hy1
      simp only [χ, if_neg (show ¬ ψ (S.fibreMk y) = _ from hy0),
        if_neg (show ¬ ψ (S.fibreMk y) = _ from hy1)]
    let toU := (Homeomorph.Set.univ Canon.SphereThree).symm
    have : LocallyPathConnectedSpace Canon.SphereThree :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    let x₀ := toU.symm (φ0 (0, 1))
    obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨χ ∘ toU, hχc.comp toU.continuous⟩ : C(Canon.SphereThree, Circle)) x₀ _
      (Circle.exp_arg (χ (toU x₀)))
    have hcore : ∀ w : Circle, χ (φ0 (0, w)) = w ^ ε0 := fun w => by
      have hb : ψ (S.fibreMk (φ0 (0, w))) = ((0 : ℂ) : OnePoint ℂ) := hval (by
        rw [hφ0, (tubeProj_eq_zero_iff hT0.ne_zero).2 rfl, discMap_zero])
      simp only [χ, if_pos hb, leftInverse_invFun hT0.isOpenEmbedding.injective (0, w)]
    let F : ℝ → ℝ := fun r => L (toU.symm (φ0 (0, Circle.exp r)))
    have hFc : Continuous F := L.continuous.comp (toU.symm.continuous.comp
      (hT0.isOpenEmbedding.continuous.comp (continuous_const.prodMk Circle.exp.continuous)))
    have hdeg := Circle.degree_eq_of_lift (f := ⟨fun z : Circle => z ^ ε0, continuous_zpow ε0⟩)
      (F := F) hFc (fun r => by
        change Circle.exp (L _) = _
        rw [show Circle.exp (L _) = _ from congrFun hL _]
        change χ (toU (toU.symm _)) = _
        rw [toU.apply_symm_apply, hcore]
        rfl) (t := 0) (d := 0) (by simp [F])
    rw [Circle.degree_zpow] at hdeg
    rcases hε0 with h | h <;> omega
  -- exponents of the two ends
  obtain ⟨m0, hm0⟩ : ∃ m : ℤ, m = ε0 * (q * α₁ + q' * α₀) := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ l : ℤ, l = ε0 * (p * α₁ - β₀ * q') := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m : ℤ, m = ε1 * (q' * α₀ + q * α₁) := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l : ℤ, l = ε1 * (p' * α₀ - β₁ * q) := ⟨_, rfl⟩
  have hmk0 : (q : ℤ) * l0 - p * m0 = -q' := by
    subst hl0 hm0; linear_combination (-q' : ℤ) * ε0 * hdet0 - q' * hεε0
  have hmk1 : (q' : ℤ) * l1 - p' * m1 = -q := by
    subst hl1 hm1; linear_combination (-q : ℤ) * ε1 * hdet1 - q * hεε1
  have hm0' : m0 ≠ 0 := by
    rw [hm0, ← hd]; exact mul_ne_zero (by rcases hε0 with h | h <;> omega) hd0
  have hm1' : m1 ≠ 0 := by
    rw [hm1, add_comm, ← hd]; exact mul_ne_zero (by rcases hε1 with h | h <;> omega) hd0
  obtain ⟨E0, hE0c, hE0p, hE0s, hE0i, hE0a⟩ :=
    hT0.exists_end (s₀ := s₀) hρ0 hφ0 (Real.exp_pos _).le hs₀ρ hmk0 hm0'
  obtain ⟨E1, hE1c, hE1p, hE1s, hE1i, hE1a⟩ :=
    hT1.exists_end (s₀ := s₁) hρ1 hφ1 (Real.exp_pos _).le hs₁ρ hmk1 hm1'
  have hker : ∀ x y : Circle, (y ^ m0 = 1 ∧ x = y ^ (-l0)) ↔ (x ^ m1 = 1 ∧ y = x ^ (-l1)) := by
    intro x y
    rw [← monomials_eq_one_iff hdet0 hεε0 hm0 hl0 x y,
      ← monomials_eq_one_iff hdet1 hεε1 hm1 hl1 y x,
      show y ^ (q' : ℤ) * x ^ (-(q : ℤ)) = (x ^ (q : ℤ) * y ^ (-(q' : ℤ)))⁻¹ by
        rw [mul_inv, zpow_neg, zpow_neg, inv_inv, mul_comm],
      inv_eq_one, mul_comm (y ^ α₁)]
  -- the map of the sphere
  let T : Canon.SphereThree → ℝ := fun X => Real.log (‖firstCoord X‖ / ‖secondCoord X‖)
  let uC : Canon.SphereThree → Circle := fun X =>
    dir (firstCoord X) ^ (q : ℤ) * dir (secondCoord X) ^ (-(q' : ℤ))
  let vC : Canon.SphereThree → Circle := fun X =>
    dir (firstCoord X) ^ α₀ * dir (secondCoord X) ^ α₁
  classical
  let P : Canon.SphereThree → ↥(univ : Set Canon.SphereThree) := fun X =>
    if firstCoord X = 0 then E0 (firstCoord X, secondCoord X)
    else if secondCoord X = 0 then E1 (secondCoord X, firstCoord X)
    else e' ((uC X, vC X), T X)
  have hP0 : ∀ X, secondCoord X ≠ 0 → ‖firstCoord X‖ ≤ s₀ * ‖secondCoord X‖ →
      P X = E0 (firstCoord X, secondCoord X) := by
    intro X h2 hle
    by_cases h1 : firstCoord X = 0
    · simp only [P, if_pos h1]
    simp only [P, if_neg h1, if_neg h2]
    have hs : 0 < ‖firstCoord X‖ / ‖secondCoord X‖ :=
      div_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
    have hT : T X ≤ t₀ - 2 := by
      rw [show T X = _ from rfl, Real.log_le_iff_le_exp hs]
      exact (div_le_iff₀ (norm_pos_iff.2 h2)).2 hle
    obtain ⟨a, ha, ha0, hau, haV⟩ := hend0 ((uC X, vC X), T X) hT
    obtain ⟨b, hb, hb0, hbd, hbw⟩ := hE0a (firstCoord X, secondCoord X) h1 h2 hle
    have hp := hπe' ((uC X, vC X), T X)
    rw [ha, hφ0] at hp
    have hp' := hE0p (firstCoord X, secondCoord X) h2 hle
    rw [hb, hφ0] at hp'
    have hproj : tubeProj p q a = tubeProj p q b := by
      refine (isOpenEmbedding_discMap 0 hρ0).injective
        (hj0.injective (hp.trans (hp'.trans ?_).symm))
      simp only [T, uC, Real.exp_log hs]
    rw [ha, hb, eq_of_tubeProj_eq_of_vertical hT0.ne_zero hdet0 hεε0 ha0 hb0 hproj]
    rw [haV, hbd, hbw, (monomials_end hdet0 hεε0 hm0 hl0 _ _).2]
  have hP1 : ∀ X, firstCoord X ≠ 0 → ‖secondCoord X‖ ≤ s₁ * ‖firstCoord X‖ →
      P X = E1 (secondCoord X, firstCoord X) := by
    intro X h1 hle
    by_cases h2 : secondCoord X = 0
    · simp only [P, if_neg h1, if_pos h2]
    simp only [P, if_neg h1, if_neg h2]
    have hs : 0 < ‖firstCoord X‖ / ‖secondCoord X‖ :=
      div_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
    have hT : t₁ + 2 ≤ T X := by
      have h : -T X ≤ -(t₁ + 2) := by
        rw [show -T X = Real.log (‖secondCoord X‖ / ‖firstCoord X‖) by
          rw [show T X = _ from rfl, ← Real.log_inv, inv_div],
          Real.log_le_iff_le_exp (div_pos (norm_pos_iff.2 h2) (norm_pos_iff.2 h1))]
        exact (div_le_iff₀ (norm_pos_iff.2 h1)).2 hle
      linarith
    obtain ⟨a, ha, ha0, hau, haV⟩ := hend1 ((uC X, vC X), T X) hT
    obtain ⟨b, hb, hb0, hbd, hbw⟩ := hE1a (secondCoord X, firstCoord X) h2 h1 hle
    have hp := hπe' ((uC X, vC X), T X)
    rw [ha, hφ1, ← hj10] at hp
    have hp' := hE1p (secondCoord X, firstCoord X) h1 hle
    rw [hb, hφ1] at hp'
    have hproj : tubeProj p' q' a = tubeProj p' q' b := by
      refine (isOpenEmbedding_discMap 0 hρ1).injective
        (hj1.injective (hp.trans (hp'.trans ?_).symm))
      simp only [T, uC, Real.exp_neg, Real.exp_log hs, inv_div, mul_inv, ← zpow_neg, neg_neg,
        mul_comm (dir (firstCoord X) ^ (-(q : ℤ)))]
    rw [ha, hb, eq_of_tubeProj_eq_of_vertical hT1.ne_zero hdet1 hεε1 ha0 hb0 hproj]
    rw [haV, hbd, hbw, (monomials_end hdet1 hεε1 hm1 hl1 _ _).2, mul_comm]
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun X => by
    have h12 : Continuous fun Y : Canon.SphereThree => (firstCoord Y, secondCoord Y) :=
      continuous_firstCoord.prodMk continuous_secondCoord
    have h21 : Continuous fun Y : Canon.SphereThree => (secondCoord Y, firstCoord Y) :=
      continuous_secondCoord.prodMk continuous_firstCoord
    by_cases h1 : firstCoord X = 0
    · have hW : IsOpen {Y : Canon.SphereThree | ‖firstCoord Y‖ < s₀ * ‖secondCoord Y‖} :=
        isOpen_lt continuous_firstCoord.norm (continuous_secondCoord.norm.const_mul _)
      have hX : X ∈ {Y : Canon.SphereThree | ‖firstCoord Y‖ < s₀ * ‖secondCoord Y‖} := by
        rw [mem_ofPred_eq, h1, norm_zero]
        exact mul_pos (Real.exp_pos _) (norm_pos_iff.2 (hz h1))
      have hne : ∀ Y ∈ {Y : Canon.SphereThree | ‖firstCoord Y‖ < s₀ * ‖secondCoord Y‖},
          secondCoord Y ≠ 0 := fun Y hY h => by
        rw [mem_ofPred_eq, h, norm_zero, mul_zero] at hY
        exact (norm_nonneg _).not_gt hY
      exact ((hE0c.comp h12.continuousOn fun Y hY => ⟨hne Y hY, le_of_lt hY⟩).congr
        fun Y hY => hP0 Y (hne Y hY) (le_of_lt hY)).continuousAt (hW.mem_nhds hX)
    by_cases h2 : secondCoord X = 0
    · have hW : IsOpen {Y : Canon.SphereThree | ‖secondCoord Y‖ < s₁ * ‖firstCoord Y‖} :=
        isOpen_lt continuous_secondCoord.norm (continuous_firstCoord.norm.const_mul _)
      have hX : X ∈ {Y : Canon.SphereThree | ‖secondCoord Y‖ < s₁ * ‖firstCoord Y‖} := by
        rw [mem_ofPred_eq, h2, norm_zero]
        exact mul_pos (Real.exp_pos _) (norm_pos_iff.2 h1)
      have hne : ∀ Y ∈ {Y : Canon.SphereThree | ‖secondCoord Y‖ < s₁ * ‖firstCoord Y‖},
          firstCoord Y ≠ 0 := fun Y hY h => by
        rw [mem_ofPred_eq, h, norm_zero, mul_zero] at hY
        exact (norm_nonneg _).not_gt hY
      exact ((hE1c.comp h21.continuousOn fun Y hY => ⟨hne Y hY, le_of_lt hY⟩).congr
        fun Y hY => hP1 Y (hne Y hY) (le_of_lt hY)).continuousAt (hW.mem_nhds hX)
    have hd1 : ContinuousAt (fun Y => dir (firstCoord Y)) X :=
      (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds h1)).comp
        continuous_firstCoord.continuousAt
    have hd2 : ContinuousAt (fun Y => dir (secondCoord Y)) X :=
      (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds h2)).comp
        continuous_secondCoord.continuousAt
    have hTc : ContinuousAt T X :=
      (continuous_firstCoord.norm.continuousAt.div continuous_secondCoord.norm.continuousAt
        (norm_ne_zero_iff.2 h2)).log
          (div_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))
    refine ContinuousAt.congr (f := fun Y => e' ((uC Y, vC Y), T Y))
      (he'.continuous.continuousAt.comp
        ((((hd1.zpow _).mul (hd2.zpow _)).prodMk ((hd1.zpow _).mul (hd2.zpow _))).prodMk hTc)) ?_
    filter_upwards [(isOpen_ne.preimage continuous_firstCoord).mem_nhds h1,
      (isOpen_ne.preimage continuous_secondCoord).mem_nhds h2] with Y hY1 hY2
    simp only [P, if_neg (show ¬ firstCoord Y = 0 from hY1),
      if_neg (show ¬ secondCoord Y = 0 from hY2)]
  let B : Canon.SphereThree → OnePoint ℂ := fun X =>
    if secondCoord X = 0 then OnePoint.infty
    else (((‖firstCoord X‖ / ‖secondCoord X‖ : ℝ) : ℂ) * (uC X : ℂ) : ℂ)
  have hB : ∀ X, ψ (S.fibreMk (P X)) = B X := fun X => by
    by_cases h2 : secondCoord X = 0
    · have h1 : firstCoord X ≠ 0 := fun h => hz h h2
      have hle : ‖secondCoord X‖ ≤ s₁ * ‖firstCoord X‖ := by
        rw [h2, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      simp only [B, if_pos h2]
      refine hval ?_
      rw [hP1 X h1 hle, hE1p _ h1 hle]
      simp only [j1, h2, norm_zero, zero_div, Complex.ofReal_zero, zero_mul,
        Canon.Models.RiemannSphereOnePoint.sphereInv_zero]
    simp only [B, if_neg h2]
    refine hval ?_
    by_cases h1 : firstCoord X = 0
    · have hle : ‖firstCoord X‖ ≤ s₀ * ‖secondCoord X‖ := by
        rw [h1, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      rw [hP0 X h2 hle, hE0p _ h2 hle]
    · simp only [P, if_neg h1, if_neg h2, hπe', T,
        Real.exp_log (div_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2))]
      rfl
  -- equal images of the map and of the base
  have hBeq : ∀ X Y, B X = B Y → (firstCoord X = 0 ↔ firstCoord Y = 0) ∧
      (secondCoord X = 0 ↔ secondCoord Y = 0) ∧
      ‖firstCoord Y‖ = ‖firstCoord X‖ ∧ ‖secondCoord Y‖ = ‖secondCoord X‖ ∧
      (firstCoord X ≠ 0 → secondCoord X ≠ 0 → uC X = uC Y) := by
    intro X Y h
    by_cases h2 : secondCoord X = 0
    · have h2' : secondCoord Y = 0 := by
        by_contra h'
        simp [B, h2, h'] at h
      have hn := norm_sq_coord_add X
      have hn' := norm_sq_coord_add Y
      rw [h2, norm_zero] at hn
      rw [h2', norm_zero] at hn'
      exact ⟨iff_of_false (fun h => hz h h2) fun h => hz h h2',
        iff_of_true h2 h2', (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (by linarith), by rw [h2, h2'], fun _ hne => absurd h2 hne⟩
    have h2' : secondCoord Y ≠ 0 := fun h' => by simp [B, h2, h'] at h
    simp only [B, if_neg h2, if_neg h2', OnePoint.coe_eq_coe] at h
    have hr : ‖firstCoord Y‖ / ‖secondCoord Y‖ = ‖firstCoord X‖ / ‖secondCoord X‖ := by
      simpa [Circle.norm_coe, abs_of_nonneg (div_nonneg (norm_nonneg (firstCoord Y))
        (norm_nonneg (secondCoord Y))), abs_of_nonneg (div_nonneg (norm_nonneg (firstCoord X))
        (norm_nonneg (secondCoord X)))] using (congrArg norm h).symm
    obtain ⟨hn1, hn2⟩ := norm_eq_of_ratio_eq (z := (firstCoord X, secondCoord X))
      (z' := (firstCoord Y, secondCoord Y)) (norm_sq_coord_add X) (norm_sq_coord_add Y) h2 h2' hr
    refine ⟨?_, iff_of_false h2 h2', hn1, hn2, fun h1 _ => ?_⟩
    · rw [← norm_eq_zero, ← norm_eq_zero (a := firstCoord Y)]
      exact ⟨fun h => hn1.trans h, fun h => hn1.symm.trans h⟩
    · rw [hr] at h
      exact Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
        (div_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))) h)
  have hPiff : ∀ X Y, P X = P Y ↔ ∃ η : Circle, η ^ m0 = 1 ∧
      firstCoord Y = ((η ^ (-l0) : Circle) : ℂ) * firstCoord X ∧
        secondCoord Y = (η : ℂ) * secondCoord X := by
    intro X Y
    constructor
    · intro h
      obtain ⟨hz1, hz2, hn1, hn2, hu⟩ := hBeq X Y (by rw [← hB, ← hB, h])
      by_cases h1 : firstCoord X = 0
      · have h2 := hz h1
        have hle : ∀ Z, firstCoord Z = 0 → ‖firstCoord Z‖ ≤ s₀ * ‖secondCoord Z‖ := fun Z hZ => by
          rw [hZ, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        have h2' := hz (hz1.1 h1)
        rw [hP0 X h2 (hle X h1), hP0 Y h2' (hle Y (hz1.1 h1))] at h
        exact (hE0i _ _ (norm_sq_coord_add X) (norm_sq_coord_add Y) h2 (hle X h1) h2'
          (hle Y (hz1.1 h1))).1 h
      have h1' : firstCoord Y ≠ 0 := fun h' => h1 (hz1.2 h')
      by_cases h2 : secondCoord X = 0
      · have hle : ∀ Z, secondCoord Z = 0 → ‖secondCoord Z‖ ≤ s₁ * ‖firstCoord Z‖ := fun Z hZ => by
          rw [hZ, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        rw [hP1 X h1 (hle X h2), hP1 Y h1' (hle Y (hz2.1 h2))] at h
        obtain ⟨η, hη, -, e2⟩ := (hE1i _ _ (by rw [add_comm]; exact norm_sq_coord_add X)
          (by rw [add_comm]; exact norm_sq_coord_add Y) h1 (hle X h2) h1' (hle Y (hz2.1 h2))).1 h
        obtain ⟨hy, hx⟩ := (hker η (η ^ (-l1))).2 ⟨hη, rfl⟩
        refine ⟨η ^ (-l1), hy, by rw [← hx]; exact e2, ?_⟩
        rw [h2, hz2.1 h2, mul_zero]
      have h2' : secondCoord Y ≠ 0 := fun h' => h2 (hz2.2 h')
      simp only [P, if_neg h1, if_neg h2, if_neg h1', if_neg h2'] at h
      have hv : vC X = vC Y := congrArg (fun w => w.1.2) (he'.injective h)
      obtain ⟨hy, hx⟩ := (monomials_eq_one_iff hdet0 hεε0 hm0 hl0
        (dir (firstCoord Y) / dir (firstCoord X)) (dir (secondCoord Y) / dir (secondCoord X))).1
          ⟨by rw [div_zpow, div_zpow, div_mul_div_comm, div_eq_one]; exact (hu h1 h2).symm,
            by rw [div_zpow, div_zpow, div_mul_div_comm, div_eq_one]; exact hv.symm⟩
      exact ⟨_, hy, hx ▸ eq_dir_div_mul h1 hn1, eq_dir_div_mul h2 hn2⟩
    · rintro ⟨η, hη, e1, e2⟩
      have hn1 : ‖firstCoord Y‖ = ‖firstCoord X‖ := by rw [e1, norm_mul, Circle.norm_coe, one_mul]
      have hn2 : ‖secondCoord Y‖ = ‖secondCoord X‖ := by rw [e2, norm_mul, Circle.norm_coe, one_mul]
      by_cases h1 : firstCoord X = 0
      · have h1' : firstCoord Y = 0 := by rw [e1, h1, mul_zero]
        have hle : ∀ Z, firstCoord Z = 0 → ‖firstCoord Z‖ ≤ s₀ * ‖secondCoord Z‖ := fun Z hZ => by
          rw [hZ, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        rw [hP0 X (hz h1) (hle X h1), hP0 Y (hz h1') (hle Y h1')]
        exact (hE0i _ _ (norm_sq_coord_add X) (norm_sq_coord_add Y) (hz h1) (hle X h1)
          (hz h1') (hle Y h1')).2 ⟨η, hη, e1, e2⟩
      have h1' : firstCoord Y ≠ 0 := norm_ne_zero_iff.1 (hn1 ▸ norm_ne_zero_iff.2 h1)
      by_cases h2 : secondCoord X = 0
      · have h2' : secondCoord Y = 0 := by rw [e2, h2, mul_zero]
        have hle : ∀ Z, secondCoord Z = 0 → ‖secondCoord Z‖ ≤ s₁ * ‖firstCoord Z‖ := fun Z hZ => by
          rw [hZ, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        rw [hP1 X h1 (hle X h2), hP1 Y h1' (hle Y h2')]
        obtain ⟨hx, hy⟩ := (hker (η ^ (-l0)) η).1 ⟨hη, rfl⟩
        exact (hE1i _ _ (by rw [add_comm]; exact norm_sq_coord_add X)
          (by rw [add_comm]; exact norm_sq_coord_add Y) h1 (hle X h2) h1' (hle Y h2')).2
          ⟨η ^ (-l0), hx, by rw [← hy]; exact e2, e1⟩
      have h2' : secondCoord Y ≠ 0 := norm_ne_zero_iff.1 (hn2 ▸ norm_ne_zero_iff.2 h2)
      simp only [P, if_neg h1, if_neg h2, if_neg h1', if_neg h2']
      obtain ⟨hu, hv⟩ := (monomials_eq_one_iff hdet0 hεε0 hm0 hl0 (η ^ (-l0)) η).2 ⟨hη, rfl⟩
      refine congrArg e' (Prod.ext (Prod.ext ?_ ?_) (by simp only [T, hn1, hn2]))
      · simp only [uC, e1, e2, dir_circle_mul _ h1, dir_circle_mul _ h2, mul_zpow _ (dir _),
          mul_mul_mul_comm, hu, one_mul]
      · simp only [vC, e1, e2, dir_circle_mul _ h1, dir_circle_mul _ h2, mul_zpow _ (dir _),
          mul_mul_mul_comm, hv, one_mul]
  have hPs : Surjective P := fun x => by
    have hpair : ∀ z : ℂ × ℂ, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 →
        ∃ X, firstCoord X = z.1 ∧ secondCoord X = z.2 := fun z hz =>
      ⟨ofCoords z.1 z.2 (by rwa [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]),
        firstCoord_ofCoords _ _ _, secondCoord_ofCoords _ _ _⟩
    have hx : S.fibreMk x = ψ.symm (ψ (S.fibreMk x)) := (ψ.symm_apply_apply _).symm
    induction hb : ψ (S.fibreMk x) using OnePoint.rec with
    | infty =>
      obtain ⟨z, hz, hne, hle, hEz⟩ := hE1s x 0 (by simp [s₁, (Real.exp_pos _).le]) (by
        rw [hx, hb]; simp [j1, Canon.Models.RiemannSphereOnePoint.sphereInv_zero])
      obtain ⟨X, hX1, hX2⟩ := hpair (z.2, z.1) (by rw [add_comm]; exact hz)
      refine ⟨X, ?_⟩
      rw [hP1 X (by rw [hX1]; exact hne) (by rw [hX1, hX2]; exact hle), hX1, hX2]
      exact hEz
    | coe v =>
      rcases eq_or_ne v 0 with rfl | hv
      · obtain ⟨z, hz, hne, hle, hEz⟩ := hE0s x 0 (by simp [s₀, (Real.exp_pos _).le]) (by
          rw [hx, hb])
        obtain ⟨X, hX1, hX2⟩ := hpair z hz
        refine ⟨X, ?_⟩
        rw [hP0 X (by rw [hX2]; exact hne) (by rw [hX1, hX2]; exact hle), hX1, hX2]
        exact hEz
      · obtain ⟨⟨⟨u, c⟩, t⟩, hw, -⟩ := hmid x v hb hv
        obtain ⟨y, hy⟩ := exists_zpow_eq hm0' ((u ^ (-α₀) * c ^ (q : ℤ)) ^ ε0)
        let ξ : Circle := (u ^ β₀ * c ^ p) ^ ε0 * y ^ (-l0)
        have hr : 0 < (√(1 + Real.exp t ^ 2))⁻¹ := by positivity
        obtain ⟨X, hX1, hX2⟩ := hpair
          (((Real.exp t * (√(1 + Real.exp t ^ 2))⁻¹ : ℝ) : ℂ) * (ξ : ℂ),
            (((√(1 + Real.exp t ^ 2))⁻¹ : ℝ) : ℂ) * (y : ℂ)) (by
          simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (mul_pos (Real.exp_pos t) hr).le]
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
          field_simp
          ring)
        refine ⟨X, ?_⟩
        have hd1 : dir (firstCoord X) = ξ := by
          rw [hX1]; exact Jordan.dir_ofReal_mul (mul_pos (Real.exp_pos t) hr) ξ
        have hd2 : dir (secondCoord X) = y := by rw [hX2]; exact Jordan.dir_ofReal_mul hr y
        have h1 : firstCoord X ≠ 0 := by
          rw [hX1]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos (Real.exp_pos t) hr).ne')
            (Circle.coe_ne_zero _)
        have h2 : secondCoord X ≠ 0 := by
          rw [hX2]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
        have hT : T X = t := by
          simp only [T, hX1, hX2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (Real.exp_pos t).le]
          rw [mul_div_cancel_right₀ _ hr.ne', Real.log_exp]
        obtain ⟨hu, hv'⟩ := monomials_end hdet0 hεε0 hm0 hl0 ξ y
        have hξ : ξ * y ^ l0 = (u ^ β₀ * c ^ p) ^ ε0 := by
          rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        rw [hξ, hy] at hu hv'
        simp only [P, if_neg h1, if_neg h2, hT, uC, vC, hd1, hd2, ← hu, ← hv']
        rw [← hw]
        refine congrArg e' (Prod.ext (Prod.ext ?_ ?_) rfl)
        · dsimp only
          rw [← zpow_mul, ← zpow_mul, mul_zpow_mul_zpow,
            show β₀ * (ε0 * q) + -α₀ * (ε0 * -p) = 1 by linear_combination ε0 * hdet0 + hεε0,
            show p * (ε0 * q) + q * (ε0 * -p) = 0 by ring, zpow_one, zpow_zero, mul_one]
        · dsimp only
          rw [← zpow_mul, ← zpow_mul, mul_zpow_mul_zpow,
            show β₀ * (ε0 * α₀) + -α₀ * (ε0 * β₀) = 0 by ring,
            show p * (ε0 * α₀) + q * (ε0 * β₀) = 1 by linear_combination ε0 * hdet0 + hεε0,
            zpow_one, zpow_zero, one_mul]
  have hfree : ∀ η : Circle, η ^ m0 = 1 → η ^ (-l0) = 1 → η = 1 := fun η h h' => by
    obtain ⟨-, hy⟩ := (hker (η ^ (-l0)) η).1 ⟨h, rfl⟩
    rw [hy, h', one_zpow]
  have hPi : Injective P := injective_of_cyclic_fibres hPc hPs hm0' hfree hPiff
  -- the meridians meet once
  have hroot : ∀ η : Circle, η ^ m0 = 1 → η = 1 := fun η hη => by
    have hc : Complex.normSq (0 : ℂ) + Complex.normSq 1 = 1 := by simp
    have hc' : Complex.normSq (0 : ℂ) + Complex.normSq (η : ℂ) = 1 := by simp
    have h : ofCoords 0 1 hc = ofCoords 0 η hc' :=
      hPi ((hPiff _ _).2 ⟨η, hη, by simp, by simp⟩)
    exact Circle.coe_injective (by simpa using (congrArg secondCoord h).symm)
  have hm01 : m0.natAbs = 1 := by
    rw [← ncard_zpow_eq_one hm0', ncard_eq_one]
    exact ⟨1, Subset.antisymm (fun η hη => hroot η hη) fun η hη => by
      rw [mem_singleton_iff.1 hη]; exact one_zpow _⟩
  have hcop : IsCoprime (q' : ℤ) q := by
    refine ⟨m0 * ε0 * α₀, m0 * ε0 * α₁, ?_⟩
    have hsq : m0 * m0 = 1 := by
      rw [← Int.natAbs_mul_self, hm01]; rfl
    linear_combination hsq - m0 * hm0
  let hP : Canon.SphereThree ≃ₜ Canon.SphereThree :=
    (hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hPs⟩)).trans
      (Homeomorph.Set.univ Canon.SphereThree)
  refine ⟨q', q, hcop, Int.natCast_ne_zero.2 hT1.ne_zero, Int.natCast_ne_zero.2 hT0.ne_zero,
    hP.symm, fun x y => ?_⟩
  obtain ⟨X, rfl⟩ := hP.surjective x
  obtain ⟨Y, rfl⟩ := hP.surjective y
  rw [hP.symm_apply_apply, hP.symm_apply_apply]
  have hsame : S.SameFibre (hP X) (hP Y) ↔ B X = B Y := by
    rw [← hB, ← hB, ψ.injective.eq_iff, S.fibreMk_eq_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨trivial, trivial, h⟩⟩
  rw [hsame]
  constructor
  · intro h
    obtain ⟨hz1, hz2, hn1, hn2, hu⟩ := hBeq X Y h
    by_cases h1 : firstCoord X = 0
    · obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 hT0.ne_zero)
        (dir (secondCoord Y) / dir (secondCoord X))
      exact ⟨θ, by rw [h1, hz1.1 h1, mul_zero],
        by rw [hθ]; exact eq_dir_div_mul (hz h1) hn2⟩
    by_cases h2 : secondCoord X = 0
    · obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 hT1.ne_zero)
        (dir (firstCoord Y) / dir (firstCoord X))
      exact ⟨θ, by rw [hθ]; exact eq_dir_div_mul h1 hn1, by rw [h2, hz2.1 h2, mul_zero]⟩
    obtain ⟨θ, hθ1, hθ2⟩ := exists_eq_zpow_and_eq_zpow hcop
      (x := dir (firstCoord Y) / dir (firstCoord X))
      (y := dir (secondCoord Y) / dir (secondCoord X)) (by
        rw [div_zpow, div_zpow, div_eq_div_iff_mul_eq_mul]
        have := hu h1 h2
        simp only [uC, zpow_neg, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at this
        rw [this.symm, mul_comm])
    exact ⟨θ, hθ1 ▸ eq_dir_div_mul h1 hn1, hθ2 ▸ eq_dir_div_mul h2 hn2⟩
  · rintro ⟨θ, e1, e2⟩
    by_cases h2 : secondCoord X = 0
    · simp [B, h2, e2]
    have h2' : secondCoord Y ≠ 0 := e2 ▸ mul_ne_zero (Circle.coe_ne_zero _) h2
    simp only [B, if_neg h2, if_neg h2']
    rw [e1, e2, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
    by_cases h1 : firstCoord X = 0
    · simp [h1]
    congr 3
    simp only [uC, e1, e2, dir_circle_mul _ h1, dir_circle_mul _ h2]
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, mul_comm (q : ℤ),
      neg_mul, add_neg_cancel, zpow_zero, one_mul]

end SeifertFibration

end Manifold3
