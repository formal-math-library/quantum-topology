/-
Tubes across a bicollared surface that join two product ends.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.CGP.GluingExists.Blend
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Tubes across a bicollared surface

A germ of a diffeomorphism from the plane to a surface, times the bicollar, embeds space near a
line across the surface.  Two such germs at the same point with the same framing are joined by a
tube around a framed path, and two height functions by an increasing height.

## Main results

* `CGP.GluingExists.exists_height`: the height of a tube.
* `CGP.GluingExists.exists_tube`: the disc coordinates of a tube and its neighbourhood.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

/-- An increasing height which is the reversed height of a top end below and the height of a
bottom end above, in the coordinates of a stack of three diagrams. -/
theorem exists_height {ηF ηG : ℝ} {κF κG : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ContDiffOn ℝ ∞ κF (nearLevel true ηF))
    (hF' : ∀ z ∈ nearLevel true ηF, 0 < -(outward true * deriv κF z))
    (hF0 : ∀ e > 0, ∃ z ∈ nearLevel true ηF, κF z < e) (hFε : ∃ z ∈ nearLevel true ηF, ε < κF z)
    (hG : ContDiffOn ℝ ∞ κG (nearLevel false ηG))
    (hG' : ∀ z ∈ nearLevel false ηG, 0 < -(outward false * deriv κG z))
    (hG0 : ∀ e > 0, ∃ z ∈ nearLevel false ηG, κG z < e)
    (hGε : ∃ z ∈ nearLevel false ηG, ε < κG z) :
    ∃ (l : ℝ → ℝ) (a₀ τ₀ τ₃ b₀ : ℝ), ContDiff ℝ ∞ l ∧ (∀ z, 0 < deriv l z) ∧
      a₀ < τ₀ ∧ τ₀ < 1 / 4 ∧ 1 / 2 < τ₃ ∧ τ₃ < b₀ ∧ l τ₀ < -ε ∧ ε < l τ₃ ∧
      (∀ z ∈ Ioo a₀ (1 / 4), 4 * z ∈ nearLevel true ηF) ∧
      (∀ z ∈ Ioo (1 / 2) b₀, 2 * z - 1 ∈ nearLevel false ηG) ∧
      (∀ z ∈ Ioo a₀ b₀, l z < -ε → z < 1 / 4) ∧ (∀ z ∈ Ioo a₀ b₀, ε < l z → 1 / 2 < z) ∧
      (∀ z ∈ Ioo a₀ (1 / 4), (l z < -ε ∨ ε < κF (4 * z)) → l z = -κF (4 * z)) ∧
      ∀ z ∈ Ioo (1 / 2) b₀, (ε < l z ∨ ε < κG (2 * z - 1)) → l z = κG (2 * z - 1) := by
  have hanti : StrictAntiOn κF (nearLevel true ηF) :=
    strictAntiOn_of_deriv_neg (convex_nearLevel _ _) hF.continuousOn fun z hz => by
      simpa [outward] using hF' z (interior_subset hz)
  have hmono : StrictMonoOn κG (nearLevel false ηG) :=
    strictMonoOn_of_deriv_pos (convex_nearLevel _ _) hG.continuousOn fun z hz => by
      simpa [outward] using hG' z (interior_subset hz)
  have hpick : ∀ {top : Bool} {η : ℝ} {κ : ℝ → ℝ}, ContDiffOn ℝ ∞ κ (nearLevel top η) →
      (∀ e > 0, ∃ z ∈ nearLevel top η, κ z < e) → (∃ z ∈ nearLevel top η, ε < κ z) →
      ∃ z₁ ∈ nearLevel top η, ∃ z₂ ∈ nearLevel top η, ∃ z₃ ∈ nearLevel top η,
        ε < κ z₂ ∧ κ z₂ < κ z₁ ∧ κ z₃ = ε / 2 := by
    intro top η κ hκ h0 ⟨z₁, hz₁, h1⟩
    obtain ⟨z₄, hz₄, h4⟩ := h0 (ε / 2) (half_pos hε)
    obtain ⟨z₂, hz₂, h2⟩ := (convex_nearLevel top η).isPreconnected.intermediate_value hz₄ hz₁
      hκ.continuousOn (show (ε + κ z₁) / 2 ∈ Icc (κ z₄) (κ z₁) from ⟨by linarith, by linarith⟩)
    obtain ⟨z₃, hz₃, h3⟩ := (convex_nearLevel top η).isPreconnected.intermediate_value hz₄ hz₁
      hκ.continuousOn (show ε / 2 ∈ Icc (κ z₄) (κ z₁) from ⟨h4.le, by linarith⟩)
    exact ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, by linarith, by linarith, h3⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hxε, hx12, hx3⟩ := hpick hF hF0 hFε
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hyε, hy12, hy3⟩ := hpick hG hG0 hGε
  have hlt1 : x₁ < x₂ := (hanti.lt_iff_gt hx₂ hx₁).1 hx12
  have hlt2 : x₂ < x₃ := (hanti.lt_iff_gt hx₃ hx₂).1 (by linarith)
  have hlt3 : y₂ < y₁ := (hmono.lt_iff_lt hy₂ hy₁).1 hy12
  have hlt4 : y₃ < y₂ := (hmono.lt_iff_lt hy₃ hy₂).1 (by linarith)
  have mF : ∀ t, x₁ ≤ t → t < 1 → t ∈ nearLevel true ηF := fun t h1 h2 => by
    obtain ⟨h3, -, h4⟩ := mem_nearLevel_iff.1 hx₁
    exact mem_nearLevel_iff.2 ⟨h3.trans_le h1, h2, lt_of_lt_of_le h4 h1⟩
  have mG : ∀ t, 0 < t → t ≤ y₁ → t ∈ nearLevel false ηG := fun t h1 h2 => by
    obtain ⟨-, h3, h4⟩ := mem_nearLevel_iff.1 hy₁
    exact mem_nearLevel_iff.2 ⟨h1, h2.trans_lt h3, lt_of_le_of_lt h2 h4⟩
  obtain ⟨-, hx31, -⟩ := mem_nearLevel_iff.1 hx₃
  obtain ⟨hy30, -, -⟩ := mem_nearLevel_iff.1 hy₃
  obtain ⟨hy10, hy11, hy1η⟩ := mem_nearLevel_iff.1 hy₁
  obtain ⟨hx10, hx11, hx1η⟩ := mem_nearLevel_iff.1 hx₁
  -- intervals on which the two pieces are defined
  obtain ⟨p, hp0, hp, hpm⟩ : ∃ p, 0 < p ∧ p < x₁ ∧ ∀ t ∈ Ioo p 1, t ∈ nearLevel true ηF := by
    obtain ⟨t, ht, h⟩ := exists_between (max_lt hx10 (show 1 - ηF < x₁ from hx1η))
    exact ⟨t, (le_max_left _ _).trans_lt ht, h, fun u hu => mem_nearLevel_iff.2
      ⟨((le_max_left _ _).trans_lt ht).trans hu.1, hu.2,
        ((le_max_right _ _).trans_lt ht).trans hu.1⟩⟩
  obtain ⟨q', hq', hq1, hqm⟩ : ∃ q', y₁ < q' ∧ q' < 1 ∧ ∀ t ∈ Ioo 0 q',
      t ∈ nearLevel false ηG := by
    obtain ⟨t, h, ht⟩ := exists_between (lt_min hy11 (show y₁ < ηG from hy1η))
    exact ⟨t, h, ht.trans_le (min_le_left _ _), fun u hu => mem_nearLevel_iff.2
      ⟨hu.1, hu.2.trans (ht.trans_le (min_le_left _ _)),
        hu.2.trans (ht.trans_le (min_le_right _ _))⟩⟩
  have hfd : ∀ z ∈ Ioo (p / 4) (1 / 4), 4 * z ∈ nearLevel true ηF := fun z hz =>
    hpm _ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hgd : ∀ z ∈ Ioo (1 / 2) ((1 + q') / 2), 2 * z - 1 ∈ nearLevel false ηG := fun z hz =>
    hqm _ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hderiv : ∀ {top : Bool} {η : ℝ} {κ : ℝ → ℝ} {c d z : ℝ},
      ContDiffOn ℝ ∞ κ (nearLevel top η) → c * z + d ∈ nearLevel top η →
      HasDerivAt (fun t => κ (c * t + d)) (c * deriv κ (c * z + d)) z := by
    intro top η κ c d z hκ hz
    have h1 := ((hκ.contDiffAt ((isOpen_nearLevel top η).mem_nhds hz)).differentiableAt
      (by simp)).hasDerivAt.comp z (((hasDerivAt_id z).const_mul c).add_const d)
    rw [mul_one, mul_comm] at h1
    exact h1
  obtain ⟨l, hl, hl', hlF, hlG⟩ := Real.exists_increasing_join
    (f := fun t => -κF (4 * t + 0)) (g := fun t => κG (2 * t + -1))
    (p := p / 4) (q := 1 / 4) (p' := 1 / 2) (q' := (1 + q') / 2)
    (a₀ := x₁ / 4) (a := x₃ / 4) (b := (1 + y₃) / 2) (b₀ := (1 + y₁) / 2)
    ((hF.comp (by fun_prop) fun t ht => by simpa using hfd t ht).neg)
    (fun t ht => by
      have ht' : 4 * t + 0 ∈ nearLevel true ηF := by simpa using hfd t ht
      have h := hF' _ ht'
      rw [deriv.fun_neg, (hderiv hF ht').deriv]
      simp [outward] at h ⊢
      linarith)
    (hG.comp (by fun_prop) fun t ht => by simpa [sub_eq_add_neg] using hgd t ht)
    (fun t ht => by
      have ht' : 2 * t + -1 ∈ nearLevel false ηG := by
        simpa [sub_eq_add_neg] using hgd t ht
      have h := hG' _ ht'
      rw [(hderiv hG ht').deriv]
      simp [outward] at h ⊢
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by
      rw [show 4 * (x₃ / 4) + 0 = x₃ by ring, show 2 * ((1 + y₃) / 2) + -1 = y₃ by ring, hx3,
        hy3]
      linarith)
  have hlm : StrictMono l := strictMono_of_deriv_pos hl'
  have hla : l (x₃ / 4) = -(ε / 2) := by
    rw [hlF _ ⟨by linarith, le_rfl⟩]
    rw [show 4 * (x₃ / 4) + 0 = x₃ by ring, hx3]
  have hlb : l ((1 + y₃) / 2) = ε / 2 := by
    rw [hlG _ ⟨le_rfl, by linarith⟩]
    rw [show 2 * ((1 + y₃) / 2) + -1 = y₃ by ring, hy3]
  refine ⟨l, x₁ / 4, x₂ / 4, (1 + y₂) / 2, (1 + y₁) / 2, hl, hl', by linarith, by linarith,
    by linarith, by linarith, ?_, ?_, fun z hz => hfd z ⟨by linarith [hz.1], hz.2⟩,
    fun z hz => hgd z ⟨hz.1, by linarith [hz.2]⟩, fun z _ h => ?_, fun z _ h => ?_,
    fun z hz h => ?_, fun z hz h => ?_⟩
  · rw [hlF _ ⟨by linarith, by linarith⟩]
    rw [show 4 * (x₂ / 4) + 0 = x₂ by ring]
    linarith
  · rw [hlG _ ⟨by linarith, by linarith⟩]
    rw [show 2 * ((1 + y₂) / 2) + -1 = y₂ by ring]
    exact hyε
  · have := hlm.lt_iff_lt.1 (show l z < l (x₃ / 4) by linarith)
    linarith
  · have := hlm.lt_iff_lt.1 (show l ((1 + y₃) / 2) < l z by linarith)
    linarith
  · have hz3 : z ≤ x₃ / 4 := by
      rcases h with h | h
      · exact (hlm.lt_iff_lt.1 (show l z < l (x₃ / 4) by linarith)).le
      · have h4 := (hanti.lt_iff_gt hx₃ (mF (4 * z) (by linarith [hz.1]) (by linarith [hz.2]))).1
          (show κF x₃ < κF (4 * z) by linarith)
        linarith
    simpa using hlF z ⟨hz.1.le, hz3⟩
  · have hz3 : (1 + y₃) / 2 ≤ z := by
      rcases h with h | h
      · exact (hlm.lt_iff_lt.1 (show l ((1 + y₃) / 2) < l z by linarith)).le
      · have h4 := (hmono.lt_iff_lt hy₃
          (mG (2 * z - 1) (by linarith [hz.1]) (by linarith [hz.2]))).1
          (show κG y₃ < κG (2 * z - 1) by linarith)
        linarith
    simpa [sub_eq_add_neg] using hlG z ⟨hz3, hz.2.le⟩

variable {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {Ψ : ℝ × F.carrier → X}

/-- Space near a line across a bicollared surface: a germ of the plane times the bicollar. -/
def lift (Ψ : ℝ × F.carrier → X) (g : ℝ × ℝ → F.carrier) (x : ℝ × ℝ × ℝ) : X :=
  Ψ (x.2.2, g (x.1, x.2.1))

/-- Space as the line times the plane, height first. -/
def spaceSplit : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × (ℝ × ℝ) where
  toFun x := (x.2.2, (x.1, x.2.1))
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    (show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 by fun_prop).contMDiff.prodMk
      (show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop).contMDiff
  contMDiff_invFun :=
    ((show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 by fun_prop).contMDiff.comp
        contMDiff_snd).prodMk_space
      (((show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 by fun_prop).contMDiff.comp
        contMDiff_snd).prodMk_space contMDiff_fst)

variable {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → F.carrier} {a : ℝ × ℝ}
  (hΨ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ Ψ)
  (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U) (haU : a ∈ U)
  (hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a))

include hU hg haU hbij in
/-- A germ with bijective differential is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_germ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g a :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds haU) fun _ hy => hg.contMDiffAt (hU.mem_nhds hy)) hbij

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
include hΨ hU hg haU hbij in
/-- A lift is a local diffeomorphism over the point of its germ. -/
theorem isLocalDiffeomorphAt_lift (s : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (lift Ψ g) (a.1, a.2, s) :=
  IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ (spaceSplit.isLocalDiffeomorph (a.1, a.2, s))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
        (isLocalDiffeomorphAt_germ hU hg haU hbij)))
    (hΨ _)

include hΨ hU hg haU hbij in
/-- A lift that preserves orientation at one height does so at every height. -/
theorem preservesAt_lift {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {s₀ : ℝ}
    (h₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ g) (a.1, a.2, s₀)) (s : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ g) (a.1, a.2, s) := by
  set oE := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
  have hc : Continuous fun t : ℝ => ((a.1, a.2, t) : ℝ × ℝ × ℝ) := by fun_prop
  have hopen : ∀ o' : Manifold.Orientation (𝓡∂ (2 + 1)) X,
      IsOpen {t : ℝ | oE.PreservesAt o' (lift Ψ g) (a.1, a.2, t)} := fun o' =>
    isOpen_iff_mem_nhds.2 fun t ht => hc.continuousAt.eventually
      (ht.eventually ((isLocalDiffeomorphAt_lift hΨ hU hg haU hbij t).contMDiffAt.of_le
        (by simp)))
  have hor : ∀ t, oE.PreservesAt o (lift Ψ g) (a.1, a.2, t) ∨
      oE.PreservesAt (-o) (lift Ψ g) (a.1, a.2, t) := fun t =>
    Manifold.Orientation.preservesAt_or_neg oE o
      ((isLocalDiffeomorphAt_lift hΨ hU hg haU hbij t).mfderivToContinuousLinearEquiv
        (by simp)).bijective
  have hclosed : IsClosed {t : ℝ | oE.PreservesAt o (lift Ψ g) (a.1, a.2, t)} := by
    rw [← isOpen_compl_iff]
    convert hopen (-o) using 1
    ext t
    exact ⟨fun h => (hor t).resolve_left h, fun h h' => h'.not_neg h⟩
  rcases isClopen_iff.1 ⟨hclosed, hopen o⟩ with h | h
  · exact absurd h₀ (Set.eq_empty_iff_forall_notMem.1 h s₀)
  · exact Set.eq_univ_iff_forall.1 h s

/-- A derivative that sends horizontal vectors to horizontal ones preserves the orientation of
space when its horizontal area and its vertical component are positive. -/
theorem preservesAt_of_area_pos {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    {A₁ A₂ : ℝ × ℝ} (h₁ : fderiv ℝ T x (1, 0, 0) = (A₁.1, A₁.2, 0))
    (h₂ : fderiv ℝ T x (0, 1, 0) = (A₂.1, A₂.2, 0)) (hA : 0 < area A₁ A₂)
    (h₃ : 0 < (fderiv ℝ T x (0, 0, 1)).2.2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T x := by
  refine preservesAt_space_of_det3_pos (lt_of_lt_of_eq (mul_pos hA h₃) ?_)
  rw [h₁, h₂]
  simp only [det3, area]
  ring

/-- A map of space of the shape plane times line that preserves orientation has positive area in
the plane. -/
theorem area_pos_of_preservesAt {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    {A₁ A₂ : ℝ × ℝ} (h₁ : fderiv ℝ T x (1, 0, 0) = (A₁.1, A₁.2, 0))
    (h₂ : fderiv ℝ T x (0, 1, 0) = (A₂.1, A₂.2, 0))
    (h₃ : fderiv ℝ T x (0, 0, 1) = (0, 0, 1))
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T x) :
    0 < area A₁ A₂ := by
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) T x
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ T x ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have hdet : (Module.Basis.ofEquivFun spaceCoord).det
      (fun i => fderiv ℝ T x ((Module.Basis.ofEquivFun spaceCoord) i)) = area A₁ A₂ := by
    rw [det_spaceBasis, spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2, h₁, h₂,
      h₃]
    simp [det3, area]
  rcases lt_trichotomy (area A₁ A₂) 0 with hlt | heq | hgt
  · refine absurd (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space
      finrank_space (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord)
      rfl rfl ?_) h.not_neg
    exact lt_of_eq_of_lt ((congrArg _ hfun).trans hdet) hlt
  · exfalso
    obtain ⟨L, hL, -⟩ := h
    have hunit : IsUnit ((Module.Basis.ofEquivFun spaceCoord).det
        fun i => L ((Module.Basis.ofEquivFun spaceCoord) i)) :=
      Module.Basis.isUnit_det _ ((Module.Basis.ofEquivFun spaceCoord).map L)
    refine hunit.ne_zero (Eq.trans ?_ (hdet.trans heq))
    exact congrArg _ ((funext fun i => hL _).trans hfun)
  · exact hgt

variable {U' : Set (ℝ × ℝ)} {g' : ℝ × ℝ → F.carrier} {a' v v' : ℝ × ℝ}

include hΨ hU hg haU hbij in
/-- **A tube between two germs.** -/
theorem exists_tube (hU' : IsOpen U') (hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g' U')
    (haU' : a' ∈ U') (hbij' : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g' a'))
    (hga : g' a' = g a)
    (hv : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g' a' v' : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v)
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {s s' : ℝ}
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ g) (a.1, a.2, s))
    (ho' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ g') (a'.1, a'.2, s'))
    {γ ν : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hν0 : ∀ z, ν z ≠ 0)
    {b c : ℝ} (hbc : b < c) (hlow : ∀ z ≤ b, γ z = a ∧ ν z = v)
    (hhigh : ∀ z, c ≤ z → γ z = a' ∧ ν z = v')
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl' : ∀ z, 0 < deriv l z) :
    ∃ (A : ℝ × ℝ × ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)), IsOpen V ∧
      (∀ z, ((γ z).1, (γ z).2, z) ∈ V) ∧ ContDiffOn ℝ ∞ A V ∧
      (∀ x ∈ V, (x.2.2 ≤ b → A x = (x.1, x.2.1)) ∧
        (c ≤ x.2.2 → (x.1, x.2.1) ∈ U' ∧ g (A x) = g' (x.1, x.2.1)) ∧ A x ∈ U) ∧
      (∀ z, A ((γ z).1, (γ z).2, z) = a ∧
        fderiv ℝ A ((γ z).1, (γ z).2, z) ((ν z).1, (ν z).2, 0) = v) ∧
      ∀ x ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (fun x => Ψ (l x.2.2, g (A x))) x ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
          (fun x => Ψ (l x.2.2, g (A x))) x := by
  obtain ⟨Φ, haΦ, hΦ⟩ := isLocalDiffeomorphAt_germ hU hg haU hbij
  -- the change of the germ
  set h : ℝ × ℝ → ℝ × ℝ := Φ.symm ∘ g'
  set O : Set (ℝ × ℝ) := U' ∩ g' ⁻¹' Φ.target
  have hO : IsOpen O := hg'.continuousOn.isOpen_inter_preimage hU' Φ.open_target
  have hga' : g' a' = Φ a := hga.trans (hΦ haΦ)
  have ha'O : a' ∈ O := ⟨haU', show g' a' ∈ Φ.target by rw [hga']; exact Φ.map_source haΦ⟩
  have hgh : ∀ q ∈ O, g (h q) = g' q := fun q hq =>
    (hΦ (Φ.map_target hq.2)).trans (Φ.right_inv hq.2)
  have hha : h a' = a := (congrArg Φ.symm hga').trans (Φ.left_inv haΦ)
  have hh : ContDiffOn ℝ ∞ h O :=
    contMDiffOn_iff_contDiffOn.1 (Φ.contMDiffOn_invFun.comp (hg'.mono inter_subset_left)
      fun q hq => hq.2)
  have hha' : h a' ∈ U := hha ▸ haU
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a :=
    (hg.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp)
  have hhd : DifferentiableAt ℝ h a' :=
    (hh.contDiffAt (hO.mem_nhds ha'O)).differentiableAt (by simp)
  have hgh' : g ∘ h =ᶠ[𝓝 a'] g' := eventually_of_mem (hO.mem_nhds ha'O) hgh
  have hchain : ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g' a' w : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a (fderiv ℝ h a' w) := fun w => by
    have e := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2) a'
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (h a') by rw [hha]; exact hgd)
      hhd.mdifferentiableAt
    rw [hgh'.mfderiv_eq, mfderiv_eq_fderiv] at e
    have e' := DFunLike.congr_fun e w
    rw [hha] at e'
    exact e'
  have hhv : fderiv ℝ h a' v' = v := hbij.1 ((hchain v').symm.trans hv)
  -- it preserves the orientation of the plane
  have hdet : 0 < area (fderiv ℝ h a' (1, 0)) (fderiv ℝ h a' (0, 1)) := by
    set H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
      ((h (x.1, x.2.1)).1, (h (x.1, x.2.1)).2, x.2.2)
    set π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hπ
    set x₀ : ℝ × ℝ × ℝ := (a'.1, a'.2, s') with hx₀
    have hπd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => h (x.1, x.2.1))
        ((fderiv ℝ h a').comp π) x₀ :=
      (show HasFDerivAt h (fderiv ℝ h a') (π x₀) from hhd.hasFDerivAt).comp x₀ π.hasFDerivAt
    have hH : HasFDerivAt H _ x₀ :=
      hπd.fst.prodMk (hπd.snd.prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).comp x₀ hasFDerivAt_snd))
    have hHx : H x₀ = (a.1, a.2, s') := by simp [H, hx₀, hha]
    have hP := preservesAt_lift hΨ hU hg haU hbij ho s'
    rw [← hHx] at hP
    have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (lift Ψ g) (H x₀) := by
      rw [hHx]
      exact (isLocalDiffeomorphAt_lift hΨ hU hg haU hbij s').mdifferentiableAt (by simp)
    have hHd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) H x₀ :=
      hH.differentiableAt.mdifferentiableAt
    have hcomp : lift Ψ g ∘ H =ᶠ[𝓝 x₀] lift Ψ g' := by
      filter_upwards [(π.continuous.continuousAt (x := x₀)).preimage_mem_nhds
        (hO.mem_nhds (show π x₀ ∈ O from ha'O))] with x hx
      exact congrArg (fun y => Ψ (x.2.2, y)) (hgh _ hx)
    rcases Manifold.Orientation.preservesAt_or_neg
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (f := H) (x := x₀) (by
        have h1 := (isLocalDiffeomorphAt_lift hΨ hU' hg' haU' hbij'
          s').mfderivToContinuousLinearEquiv (by simp) |>.injective
        set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) H x₀
        suffices hinj : Function.Injective L from
          (show Function.Bijective L from ⟨hinj,
            (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩)
        intro p q hpq
        refine h1 ?_
        show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (lift Ψ g') x₀ p =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (lift Ψ g') x₀ q
        rw [← hcomp.mfderiv_eq, mfderiv_comp x₀ hPd hHd]
        exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (lift Ψ g) (H x₀)) hpq) with hp | hn
    · refine area_pos_of_preservesAt (T := H) (x := x₀) ?_ ?_ ?_ hp <;>
        simp [hH.fderiv, hπ, Prod.mk_zero_zero]
    · exact absurd ((hP.neg_neg.comp hn hPd hHd).congr_of_eventuallyEq hcomp)
        (preservesAt_lift hΨ hU' hg' haU' hbij' ho' s').not_neg
  obtain ⟨A, D, hD, hcore, hAs, hAa, hAv, hAdet, hAb, hAc⟩ :=
    exists_blend hγ hν hν0 hO ha'O hh hha hhv hdet hbc hlow hhigh
  -- the neighbourhood
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ((A x).1, (A x).2, l x.2.2)
  have hTs : ContDiffOn ℝ ∞ T D :=
    hAs.fst.prodMk (hAs.snd.prodMk (hl.comp (by fun_prop)).contDiffOn)
  set Q : Set (ℝ × ℝ × ℝ) := {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun x => Ψ (l x.2.2, g (A x))) x ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (fun x => Ψ (l x.2.2, g (A x))) x}
  set Dc : Set (ℝ × ℝ × ℝ) := D ∩ A ⁻¹' (U ∩ Φ.source) ∩
    {x | c ≤ x.2.2 → (x.1, x.2.1) ∈ O}
  have hQ : ∀ z, Q ∈ 𝓝 (((γ z).1, (γ z).2, z) : ℝ × ℝ × ℝ) := by
    intro z
    set x : ℝ × ℝ × ℝ := ((γ z).1, (γ z).2, z)
    have hAd : DifferentiableAt ℝ A x :=
      (hAs.contDiffAt (hD.mem_nhds (hcore z))).differentiableAt (by simp)
    have hld : DifferentiableAt ℝ l z := hl.differentiable (by simp) z
    have hT : HasFDerivAt T _ x :=
      hAd.hasFDerivAt.fst.prodMk (hAd.hasFDerivAt.snd.prodMk
        (hld.hasDerivAt.hasFDerivAt.comp x ((hasFDerivAt_snd (𝕜 := ℝ)).comp x hasFDerivAt_snd)))
    have hTx : T x = (a.1, a.2, l z) := by simp [T, x, hAa]
    have hTp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T x := by
      refine preservesAt_of_area_pos (A₁ := fderiv ℝ A x (1, 0, 0))
        (A₂ := fderiv ℝ A x (0, 1, 0)) ?_ ?_ (hAdet z) ?_ <;>
        simp [hT.fderiv, hl' z, x]
    have hTsm : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ T y :=
      eventually_of_mem (hD.mem_nhds (hcore z)) fun y hy =>
        (hTs.contDiffAt (hD.mem_nhds hy)).contMDiffAt
    have hTl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ T x := by
      obtain ⟨L, hL, -⟩ := id hTp
      exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint hTsm (by
          rw [show ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) T x : _ → _)) = L from
            funext fun w => (hL w).symm]
          exact L.bijective)
    have hP := isLocalDiffeomorphAt_lift hΨ hU hg haU hbij (l z)
    have hPp := preservesAt_lift hΨ hU hg haU hbij ho (l z)
    rw [← hTx] at hP hPp
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun x => Ψ (l x.2.2, g (A x))) x := IsLocalDiffeomorphAt.comp _ _ hTl hP
    have hpres : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
        (fun x => Ψ (l x.2.2, g (A x))) x :=
      hPp.comp hTp (hP.mdifferentiableAt (by simp)) hT.differentiableAt.mdifferentiableAt
    obtain ⟨Φ', hxΦ', hΦ'⟩ := id hcomp
    filter_upwards [Φ'.open_source.mem_nhds hxΦ',
      hpres.eventually (hcomp.contMDiffAt.of_le (by simp))] with y hy hy'
    exact ⟨⟨Φ', hy, hΦ'⟩, hy'⟩
  have hDc : ∀ z, Dc ∈ 𝓝 (((γ z).1, (γ z).2, z) : ℝ × ℝ × ℝ) := by
    intro z
    refine inter_mem (inter_mem (hD.mem_nhds (hcore z))
      ((hAs.continuousOn.continuousAt (hD.mem_nhds (hcore z))).preimage_mem_nhds
        (inter_mem (hU.mem_nhds ?_) (Φ.open_source.mem_nhds ?_)))) ?_
    · rw [hAa]; exact haU
    · rw [hAa]; exact haΦ
    · rcases lt_or_ge z c with hz | hz
      · filter_upwards [(show Continuous fun x : ℝ × ℝ × ℝ => x.2.2 by fun_prop).continuousAt
          |>.preimage_mem_nhds (Iio_mem_nhds hz)] with x hx h'
        exact absurd h' (not_le.2 hx)
      · filter_upwards [(show Continuous fun x : ℝ × ℝ × ℝ => ((x.1, x.2.1) : ℝ × ℝ) by
          fun_prop).continuousAt.preimage_mem_nhds (hO.mem_nhds (show ((γ z).1, (γ z).2) ∈ O by
            rw [(hhigh z hz).1]; exact ha'O))] with x hx _
        exact hx
  refine ⟨A, interior (Dc ∩ Q), isOpen_interior,
    fun z => mem_interior_iff_mem_nhds.2 (inter_mem (hDc z) (hQ z)),
    hAs.mono (interior_subset.trans fun x hx => hx.1.1.1),
    fun x hx => ?_, fun z => ⟨hAa z, hAv z⟩, fun x hx => (interior_subset hx).2⟩
  obtain ⟨⟨⟨-, hxA⟩, hxc⟩, -⟩ := interior_subset hx
  exact ⟨hAb x, fun hc => ⟨(hxc hc).1, by rw [hAc x hc]; exact hgh _ (hxc hc)⟩, hxA.1⟩

end CGP.GluingExists
