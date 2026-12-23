/-
From a system of a point to a system of a crossing, and maps without differentials.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedRelation
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Mathlib.Tactic

/-!
# From a point to a crossing

A representative over a crossing that splits off the point has an operator that commutes with
translations, so every system orients it positively when it is invertible, and a border of the
point has on both sides the sign of the determinant of its matrix.  So every system of a point
is carried to every system of a crossing, with any signs at the point.  Without differentials an
induced map is not zero when a generator goes to a chain that is not zero.

## Main results

* `FarFloer.ContactIndependence.carriesOrientation_crossing`: from a point to a crossing.
* `FarFloer.ContactIndependence.ne_zero_of_inducesOnHomology`: maps that are not zero.
-/

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (eq_noBorder noBorder)
open HeegaardFloer.PointOrientation (nullOperator nullSign operator_eq isFraming_iff m_eq_n
  nullSign_mul_relSign transportSign_null eq_zero_form nullSign_eq_sign_det)

noncomputable section

namespace FarFloer.ContactIndependence

open Matrix in
/-- A border with zero vectors and forms frames a bijective map when its matrix is invertible, and
then has the sign of the determinant against the empty border. -/
theorem relSign_noBorder_matrix {d k : ℕ} {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hlin : IsLinearMap ℝ fun v : Orientation.sectionSubmodule d => D v)
    (A : Matrix (Fin k) (Fin k) ℝ)
    (hb : Border.IsFraming (⟨k, k, fun _ => 0, fun _ => 0, A⟩ : StripBorder d) D (stripSections d)
      (stripTargets d) (stripForms d)) :
    (noBorder d).IsFraming D (stripSections d) (stripTargets d) (stripForms d) ∧
      relSign D (stripSections d) (stripTargets d) (stripForms d) (noBorder d)
        (⟨k, k, fun _ => 0, fun _ => 0, A⟩ : StripBorder d) = (SignType.sign A.det : ℤ) := by
  set b : StripBorder d := ⟨k, k, fun _ => 0, fun _ => 0, A⟩
  obtain ⟨-, -, -, -, hsol⟩ := hb
  have hA : Function.Bijective A.mulVec := by
    refine ⟨fun p q hpq => ?_, fun y => ?_⟩
    · obtain ⟨x, -, hu⟩ := hsol 0 (Orientation.targetSubmodule d).zero_mem (A.mulVec p)
      have key : ∀ v, A.mulVec v = A.mulVec p → ((0, v) : _ × _) = x := fun v hv =>
        hu _ ⟨(Orientation.sectionSubmodule d).zero_mem, by
          refine Prod.ext ?_ ?_
          · show D 0 + ∑ j : Fin k, v j • (0 : ℝ × ℝ → Fin d → ℂ) = 0
            rw [show D 0 = 0 from hlin.map_zero]
            simp
          · show (0 : Fin k → ℝ) + A.mulVec v = A.mulVec p
            rw [zero_add, hv]⟩
      exact (Prod.ext_iff.1 ((key p rfl).trans (key q hpq.symm).symm)).2
    · obtain ⟨x, ⟨-, hx⟩, -⟩ := hsol 0 (Orientation.targetSubmodule d).zero_mem y
      exact ⟨x.2, (zero_add _).symm.trans (congrArg Prod.snd hx)⟩
  have he : (noBorder d).IsFraming D (stripSections d) (stripTargets d) (stripForms d) := by
    refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun g hg y => ?_⟩
    obtain ⟨x, ⟨hx, hxe⟩, hu⟩ := hsol g hg 0
    have hxD : D x.1 = g := by
      have h1 : D x.1 + ∑ j : Fin k, x.2 j • (0 : ℝ × ℝ → Fin d → ℂ) = g := congrArg Prod.fst hxe
      simpa using h1
    refine ⟨(x.1, Fin.elim0), ⟨hx, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun z hz => ?_⟩
    · show D x.1 + ∑ j : Fin 0, _ = g
      simp [hxD]
    · have h1 : D z.1 + ∑ j : Fin 0, _ = g := congrArg Prod.fst hz.2
      have h2 := hu (z.1, x.2) ⟨hz.1, Prod.ext
        (by
          show D z.1 + ∑ j : Fin k, x.2 j • (0 : ℝ × ℝ → Fin d → ℂ) = g
          simpa using h1) ((congrArg Prod.snd hxe : _))⟩
      exact Prod.ext (Prod.ext_iff.1 h2).1 (funext fun i => i.elim0)
  refine ⟨he, ?_⟩
  have hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d) :=
    ⟨fun _ => (Orientation.targetSubmodule d).zero_mem, fun _ =>
      ⟨(0, 0), 0, ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, rfl⟩,
      fun _ _ _ _ => (add_zero _).symm, fun c _ _ => (smul_zero c).symm, hsol⟩
  have hU : IsUnit A := mulVec_injective_iff_isUnit.1 hA.1
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hU
  refine (relSign_eq (U0 := Orientation.sectionSubmodule d) (T0 := Orientation.targetSubmodule d)
    hlin he hb (μ := k) (ν := k) (a := k) (b := 0) (Nat.zero_add k).symm (Nat.zero_add k).symm
    rfl rfl).trans ?_
  congr 1
  have hQe : ∀ u, (noBorder d).padQ k u = 0 := fun u => funext fun i => by
    simp [Border.padQ, noBorder, Border.n]
  have hMe : (noBorder d).padM k k = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [Border.padM, noBorder, Border.n, Border.m, Matrix.one_apply, Fin.ext_iff]
  have hMb : b.padM k k = A := by
    ext i j
    simp [Border.padM, b, Border.n, Border.m, Border.M]
  have hQb : ∀ u, b.padQ k u = 0 := fun u => funext fun i => by
    simp [Border.padQ, b, Border.n, Border.Q]
  have hψb : ∀ j, b.padψ k j = 0 := fun j => by
    simp [Border.padψ, b, Border.m, Border.ψ]
  have hψe : ∀ j, (noBorder d).padψ k j = 0 := fun j => by
    simp [Border.padψ, noBorder, Border.m]
  have hsol' : ∀ w : (ℝ × ℝ → Fin d → ℂ) × (Fin k → ℝ), w.1 ∈ Orientation.targetSubmodule d →
      (Border.solve D (Orientation.sectionSubmodule d : Set _) (b.padψ k) (b.padQ k) A w).2 =
        A⁻¹.mulVec w.2 := by
    intro w hw
    have hx : ∃ x : (ℝ × ℝ → Fin d → ℂ) × (Fin k → ℝ),
        x.1 ∈ (Orientation.sectionSubmodule d : Set _) ∧
        Border.extend D (b.padψ k) (b.padQ k) A x = w := by
      obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hsol w.1 hw 0
      refine ⟨(x.1, A⁻¹.mulVec w.2), hx1, Prod.ext ?_
        (by simp [Border.extend, hQb, mulVec_mulVec, mul_nonsing_inv A hdet])⟩
      have h1 : D x.1 + ∑ j : Fin k, x.2 j • (0 : ℝ × ℝ → Fin d → ℂ) = w.1 := congrArg Prod.fst hx2
      simpa [Border.extend, hψb] using h1
    conv_rhs => rw [← (Classical.epsilon_spec hx).2]
    simp [Border.solve, Border.extend, hQb, mulVec_mulVec, nonsing_inv_mul A hdet]
  have hcm : Border.compMatrix D (Orientation.sectionSubmodule d : Set _) ((noBorder d).padψ k)
      (b.padψ k) ((noBorder d).padQ k) (b.padQ k) 1 A = fromBlocks 1 A⁻¹ 0 A⁻¹ := by
    have h0 := (Orientation.targetSubmodule d).zero_mem
    ext (l | l) (j | j)
    · simp [Border.compMatrix, hsol', hψe, hψb, Matrix.one_apply]
    · simp [Border.compMatrix, hsol', h0, mulVec_single, Matrix.one_apply]
    · simp [Border.compMatrix, hsol', hψe, hψb, hQe, hQb]
    · have hinv : (A *ᵥ A⁻¹.col j) l = (1 : Matrix (Fin k) (Fin k) ℝ) l j :=
        congrFun (congrFun (mul_nonsing_inv A hdet) l) j
      simp [Border.compMatrix, hsol', h0, hQe, hQb, sub_mulVec, hinv, Matrix.one_apply]
  rw [hMe, hMb, hcm, det_fromBlocks_zero₂₁, det_one, one_mul, det_nonsing_inv]
  rcases lt_or_gt_of_ne hdet.ne_zero with h | h
  · rw [sign_neg h, sign_neg (by simpa using inv_lt_zero.2 h)]
  · rw [sign_pos h, sign_pos (by simpa using inv_pos.2 h)]

section Crossing

variable {X₀ : Type*} [TopologicalSpace X₀] [ChartedSpace (Fin 0 → ℂ) X₀]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X₀] [Subsingleton X₀]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X₀)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X)} {Tα₀ Tβ₀ : Set X₀} {Tα Tβ : Set X}

/-- **From a point to a crossing.**  For the complex structure every system of a point is carried
to every system of a crossing, with one sign at the point. -/
theorem carriesOrientation_crossing (o : CoherentOrientation 𝒥₀ Tα₀ Tβ₀)
    (o' : CoherentOrientation 𝒥 Tα Tβ) (U : Set X₀) (F : X₀ → X)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X₀} (hJ₀ : J₀ ∈ 𝒥₀)
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X} (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J)
    (hI : ∀ (s : ℝ) (y : X) (v : Fin 1 → ℂ), (show Fin 1 → ℂ from J s y v) = Complex.I • v)
    (ε : ↥(Tα₀ ∩ Tβ₀) → ℤˣ) : CarriesOrientation U F (fun _ => J₀) J o o' ε := by
  refine ⟨hJ₀, hJ, fun x y x' y' hx hy φ φ' e r r' f b σ _ hr' him hsp hf hσ hb => ?_⟩
  obtain rfl : x = y := Subtype.ext (Subsingleton.elim _ _)
  obtain rfl : x' = y' := Subtype.ext (hx.symm.trans hy)
  have hmap : ∀ p ∈ HeegaardFloer.strip, r'.map p = (x' : X) := fun p hp =>
    (him p hp).2.1.trans ((congrArg F (Subsingleton.elim _ _)).trans hx)
  rw [operator_eq] at hf
  simp only [operator_eq] at hσ
  rw [PointStrips.sign_point o φ hJ₀ r hf, TransportSign.eq_sign hσ (transportSign_null hf),
    Int.units_mul_self, Units.val_one, one_mul]
  have hz : ∀ v : Fin 0 → ℂ, extendCoord e v = 0 := fun v => funext fun i =>
    Function.extend_apply' v (0 : Fin 1 → ℂ) i fun ⟨k, _⟩ => k.elim0
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have hext : extendBorder e (⟨m, n, ψ, Q, A⟩ : StripBorder 0) =
      (⟨m, n, fun _ => 0, fun ξ => Q (restrictCoord e ∘ ξ), A⟩ : StripBorder 1) := by
    show (⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), A⟩ :
      StripBorder 1) = _
    rw [show (fun j => extendCoord e ∘ ψ j) = fun _ => 0 from
      funext fun j => funext fun p => hz _]
  rw [hext] at hb ⊢
  have hQ : ∀ i, ∀ u, Q u i = 0 := fun i u => by
    obtain ⟨p, ℓ, -, h⟩ := hb.2.1 i
    have h1 : ∀ ξ : ℝ × ℝ → Fin 1 → ℂ, Q (restrictCoord e ∘ ξ) i = ℓ (ξ p) := congrFun h
    rw [Subsingleton.elim u (restrictCoord e ∘ (0 : ℝ × ℝ → Fin 1 → ℂ)), h1]
    exact map_zero ℓ
  have hQ0 : (fun ξ : ℝ × ℝ → Fin 1 → ℂ => Q (restrictCoord e ∘ ξ)) = fun _ => 0 :=
    funext fun ξ => funext fun i => hQ i _
  rw [hQ0] at hb ⊢
  have hlin := FloerAnalysis.Orientation.isLinearMap_operator r' J
  obtain rfl : m = n := by
    obtain ⟨x₁, -, hu⟩ := hb.2.2.2.2 0 (FloerAnalysis.Orientation.targetSubmodule 1).zero_mem 0
    have hAi : Function.Injective A.mulVecLin := fun p q hpq => by
      have key : ∀ v, A.mulVec v = 0 → ((0, v) : _ × _) = x₁ := fun v hv =>
        hu _ ⟨(FloerAnalysis.Orientation.sectionSubmodule 1).zero_mem, Prod.ext
          (by
            show r'.operator J 0 + ∑ j : Fin m, v j • (0 : ℝ × ℝ → Fin 1 → ℂ) = 0
            rw [show r'.operator J 0 = 0 from hlin.map_zero]
            simp)
          (by
            show (0 : Fin n → ℝ) + A.mulVec v = 0
            rw [zero_add, hv])⟩
      have h := (key (p - q) (by
        rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hpq)).trans (key 0 (Matrix.mulVec_zero A)).symm
      exact sub_eq_zero.1 (Prod.ext_iff.1 h).2
    have hAs : Function.Surjective A.mulVecLin := fun y => by
      obtain ⟨x₂, ⟨-, hx₂⟩, -⟩ :=
        hb.2.2.2.2 0 (FloerAnalysis.Orientation.targetSubmodule 1).zero_mem y
      exact ⟨x₂.2, (zero_add _).symm.trans (congrArg Prod.snd hx₂)⟩
    simpa using (LinearEquiv.ofBijective A.mulVecLin ⟨hAi, hAs⟩).finrank_eq
  obtain ⟨he, hrel⟩ := relSign_noBorder_matrix hlin A hb
  have hnull : Border.IsFraming (⟨m, m, ψ, Q, A⟩ : StripBorder 0) nullOperator (stripSections 0)
      (stripTargets 0) (stripForms 0) := by
    refine (isFraming_iff _).2 ⟨fun i => ⟨(0, 0), 0, ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩,
      funext fun u => hQ i u⟩, ?_⟩
    have hdet : A.det ≠ 0 := fun h0 => by
      have hne : relSign (r'.operator J) (stripSections 1) (stripTargets 1) (stripForms 1)
          (noBorder 1) (⟨m, m, fun _ => 0, fun _ => 0, A⟩ : StripBorder 1) ≠ 0 :=
        relSign_ne_zero (U0 := FloerAnalysis.Orientation.sectionSubmodule 1)
          (T0 := FloerAnalysis.Orientation.targetSubmodule 1) hlin he hb (by
            show 0 + m = m + 0
            omega)
      rw [hrel, h0, sign_zero] at hne
      exact hne rfl
    have hu := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)
    exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩
  rw [o'.sign_mul_relSign φ' J r' (noBorder 1) _ hJ hr' he hb, hrel,
    sign_noBorder_of_shift o' hJ hac hI hr' hmap
      (fun ξ hξ => hsp.2.2 ξ hξ (Subsingleton.elim _ _)) he,
    one_mul, mul_comm, ← nullSign_mul_relSign hf hnull]
  exact (nullSign_eq_sign_det ψ Q A hnull).symm

end Crossing

section Maps

variable {G G' : Type*} {L : Set ℤ}

/-- Without differentials a map that moves some generator to a chain that is not zero induces a
map that is not zero. -/
theorem ne_zero_of_inducesOnHomology {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) (hc' : ∀ x y n, c' x y n = 0)
    {ψ : (G × L →₀ ℤ) →ₗ[ℤ] (G' × L →₀ ℤ)}
    {m : levelHomology c L →ₗ[ℤ[X]] levelHomology c' L} (hm : InducesOnHomology ψ m)
    {p : G × L} (hp : ψ (Finsupp.single p 1) ≠ 0) : m ≠ 0 := fun h0 => by
  have hd : levelDifferential c L = 0 := Finsupp.lhom_ext fun q t => by
    simp [levelDifferential, hc]
  have hd' : levelDifferential c' L = 0 := Finsupp.lhom_ext fun q t => by
    simp [levelDifferential, hc']
  obtain ⟨hfv, e⟩ := hm.2.2 (Finsupp.single p 1) fun P => LinearMap.congr_fun hd _
  have e' := (Submodule.Quotient.mk_eq_zero _).1 (e.symm.trans (LinearMap.congr_fun h0 _))
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype] at e'
  erw [hd'] at e'
  simp only [LinearMap.range_zero, Submodule.bot_coe, image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, EmbeddingLike.map_eq_zero_iff] at e'
  exact hp e'

end Maps

end FarFloer.ContactIndependence

end
