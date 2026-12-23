/-
Twists of the standard surface.
-/
import Canon.Bridge.Proofs.Surface.ModelCurves
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopDetection
import Canon.Surface.Wajnryb.Proofs.Relations.Formulas
import Canon.Surface.Wajnryb.Proofs.Relations.FreeHomotopy
import Canon.Surface.Wajnryb.Proofs.Twists

/-!
# Twists of the standard surface

## Main results

* `Canon.StandardSurface.closedOriented`: the standard surface with the orientation of its collar.
* `Canon.StandardSurface.loopAut`: a diffeomorphism fixing the base point on the loops.
* `Surface.IsLeftDehnTwist.of_isotopic`: a twist about a curve is one about every isotopic curve.
* `Canon.StandardSurface.exists_roundTwist`, `Canon.StandardSurface.exists_ovalTwist`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.HandlebodyDensity

namespace Surface

/-- A twist about a curve is one about every isotopic curve. -/
theorem IsLeftDehnTwist.of_isotopic {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {c c' : Set S} {φ : HomeoMod o (∅ : Set S)}
    (h : IsLeftDehnTwist o c φ) (hcc' : IsotopicWithCompactSupport c c') :
    IsLeftDehnTwist o c' φ := by
  obtain ⟨G, hG, hG0, -, hG1⟩ := hcc'
  set γ : homeoGroup o (∅ : Set S) :=
    ⟨G 1, mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_family hG hG0)⟩
  have hγ : (QuotientGroup.mk γ : HomeoMod o (∅ : Set S)) = 1 :=
    (HomeoMod.mk_eq_mk_of_family (f := (1 : homeoGroup o (∅ : Set S))) (f' := γ) hG hG0
      fun z => rfl).symm
  have h' := h.conj γ
  rw [hγ, one_mul, inv_one, mul_one] at h'
  exact hG1 ▸ h'

end Surface

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation)

variable {g i j k : ℕ}

variable (g) in
/-- The standard surface with the orientation of its collar. -/
def closedOriented : _root_.Surface.ClosedOriented (Surface g) g where
  orientation := leftOrientation g
  isOfType := _root_.Surface.isOfType_of_homeomorph_standard
    (_root_.Surface.nonempty_homeomorph_closedModel_standard g).some

variable (g) in
/-- The loops of the standard surface. -/
abbrev LoopGroup : Type := FundamentalGroup (Surface g) (base g)

/-- The map of loops at a fixed point as a change of base point after the map. -/
theorem mapOfEq_eq {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x : X} (h : f x = x)
    (u : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f h u = FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl x).cast h rfl) (FundamentalGroup.map f x u) := by
  have key : ∀ (y : X) (h : f x = y), FundamentalGroup.mapOfEq f h u =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl)
        (FundamentalGroup.map f x u) := by
    rintro _ rfl
    simp [FundamentalGroup.mapOfEq, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  exact key x h

/-- The action of a diffeomorphism fixing the base point is bijective. -/
theorem bijective_loopAction (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g) :
    Bijective (loopAction φ hb) := by
  have h : ⇑(loopAction φ hb) = ⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl (base g)).cast hb rfl)) ∘
      FundamentalGroup.map (φ.toHomeomorph : C(Surface g, Surface g)) (base g) :=
    funext (mapOfEq_eq _ hb)
  rw [h]
  exact (MulEquiv.bijective _).comp
    (FundamentalGroup.map_homeomorph_bijective φ.toHomeomorph (base g))

/-- A diffeomorphism fixing the base point on the loops. -/
def loopAut (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g) :
    MulAut (LoopGroup g) :=
  MulEquiv.ofBijective (loopAction φ hb) (bijective_loopAction φ hb)

/-- The value of the automorphism. -/
theorem loopAut_apply (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g)
    (γ : LoopGroup g) : loopAut φ hb γ = loopAction φ hb γ := rfl

/-- A homeomorphism equal to the diffeomorphism induces its automorphism. -/
theorem induces_loopAut {F : Surface g ≃ₜ Surface g} {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g}
    (hF : ∀ p, F p = φ p) (hb : φ (base g) = base g) :
    F.Induces (MonoidHom.id (LoopGroup g)) (loopAut φ hb) := by
  obtain rfl : F = φ.toHomeomorph := Homeomorph.ext hF
  exact ⟨(Path.refl (base g)).cast hb rfl, fun z => mapOfEq_eq _ hb z⟩

/-- The middle of a round band is the curve of the upper sheet round the holes. -/
theorem range_rangeCurve (h : i < j) (hj : j ≤ g) :
    (rangeCurve g h hj).range = roundCircle g i j := by
  have key : ∀ t, rangeCurve g h hj t = holesBand g i j (1 / 2 - t, 0) := fun t => by
    refine isEmbedding_incl.injective ?_
    rw [incl_rangeCurve h hj, incl_holesBand h hj]
    have hc : Real.cos (2 * Real.pi * (1 / 2 - t)) = -Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.cos_pi_sub]
    have hs : Real.sin (2 * Real.pi * (1 / 2 - t)) = Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]
    simp only [rangePoint, rangePlane, roundPlane, roundRadius_zero, hc, hs]
    ring_nf
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (key t).symm⟩)
    (range_subset_iff.2 fun x => ⟨1 / 2 - x, ?_⟩)
  rw [key, show (1 : ℝ) / 2 - (1 / 2 - x) = x by ring]

/-- The circle round one hole is isotopic to its rim. -/
theorem isotopic_roundCircle_rimCircle (hk : k < g) :
    _root_.Surface.IsotopicWithCompactSupport (roundCircle g k (k + 1)) (rimCircle g k) := by
  obtain ⟨a, ha, hincl⟩ := exists_holeCircle (g := g) hk
  have hL : holeAt g k = some ⟨k, hk⟩ := dif_pos hk
  have hrange : a.range = rimCircle g k := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun p hp => ?_
    · refine ⟨by rw [hincl]; simp, ?_⟩
      rw [hL, hincl]
      simp [factor]
    · have hf := hp.2
      rw [hL] at hf
      simp [factor, sub_eq_zero] at hf
      set u : ℂ := ⟨incl p 0 - 3 * ((k : ℝ) + 1), incl p 1⟩
      obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = ⟨u, mem_sphere_zero_iff_norm.2 (by
          rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
          simp only [u]
          linarith)⟩ :=
        ⟨Complex.arg u / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
          exact Circle.exp_arg ⟨_, _⟩⟩
      have hcs := congrArg (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) ht
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Prod.mk.injEq, u] at hcs
      refine ⟨t, isEmbedding_incl.injective ?_⟩
      rw [hincl, hcs.1, hcs.2]
      ext l
      fin_cases l <;> simp [hp.1]
  obtain ⟨W, hW⟩ := exists_upperHom g
  have hu : ((prefixProd (loops g).x k)⁻¹ * prefixProd (loops g).x (k + 1))⁻¹ =
      (upperLoop g k)⁻¹ := by
    rw [prefixProd_succ, inv_mul_cancel_left]
    rfl
  have hne : (upperLoop g k)⁻¹ ≠ 1 := fun h => by
    have := (hW ⟨k, hk⟩).1
    rw [show (loops g).x k = upperLoop g k from rfl, inv_eq_one.1 h, map_one] at this
    exact FreeGroup.of_ne_one _ this.symm
  have h := loopRepresents_rangeCurve (g := g) (Nat.lt_succ_self k) (by omega)
  rw [hu] at h
  rw [← range_rangeCurve (Nat.lt_succ_self k) (by omega), ← hrange]
  exact _root_.Surface.isotopicWithCompactSupport_of_loopRepresents (leftOrientation g) _ a h ha
    (.inl (IsConj.refl _)) hne

/-- **The twist round consecutive holes.** A homeomorphism in the class of the left-handed twist
about the round circle, with its values on the loops. -/
theorem exists_roundTwist (h : i < j) (hj : j ≤ g) :
    ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g i j) (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a ∧
      (∀ l, a ((loops g).x l) = if i ≤ l ∧ l < j then
          ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)⁻¹ * (loops g).x l *
            ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)
        else (loops g).x l) ∧
      ∀ l, a ((loops g).s l) = if i ≤ l ∧ l < j then
          (loops g).s l * ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)
        else (loops g).s l := by
  obtain ⟨G, hG, hG0, hG1⟩ := exists_family_holesBand h hj 1
  have he := isAnnularBand_holesBand (g := g) h hj
  set f := toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1))
  set γ : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
    ⟨G 1, _root_.Surface.mem_homeoGroup_empty
      (Manifold.Orientation.homeomorphPreserves_of_family hG hG0)⟩
  have hF : ∀ p, ((γ * f : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))) :
      Surface g ≃ₜ Surface g) p = twist g h hj 1 p := fun p => hG1 p
  refine ⟨γ * f, loopAut (twist g h hj 1) (twist_base h hj 1), ?_, induces_loopAut hF _,
    fun l => ?_, fun l => ?_⟩
  · have hcls : (QuotientGroup.mk f : _root_.Surface.HomeoMod (leftOrientation g)
        (∅ : Set (Surface g))) = QuotientGroup.mk (γ * f) :=
      _root_.Surface.HomeoMod.mk_eq_mk_of_family hG hG0 fun p => rfl
    rw [← hcls]
    exact isLeftDehnTwist_bandTwist he (isOrientationPreserving_holesBand h hj)
  · rw [loopAut_apply, loopAction_twist_x]
    simp only [zpow_neg, zpow_one]
  · rw [loopAut_apply, loopAction_twist_s]
    simp only [zpow_one]

/-- **The twist over a gap.** A homeomorphism in the class of the left-handed twist about the oval
over a gap, with its values on the loops. -/
theorem exists_ovalTwist (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (gapOval g k) (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a ∧
      (∀ l, a ((loops g).x l) =
        if l + 1 = k then (loops g).x l * (((loops g).s (k - 1))⁻¹ * (loops g).s k)
        else if l = k then (((loops g).s (k - 1))⁻¹ * (loops g).s k)⁻¹ * (loops g).x l
        else (loops g).x l) ∧
      ∀ l, a ((loops g).s l) = (loops g).s l := by
  obtain ⟨e, he, hpos, -, hcore, hn⟩ := exists_gapTwist hk hk0
  obtain ⟨hb, hs, hx⟩ := hn (-1)
  refine ⟨toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1)),
    loopAut (bandTwist he (-1)) hb, ?_, induces_loopAut (fun _ => rfl) hb, fun l => ?_, hs⟩
  · rw [show gapOval g k = range fun u : ℝ => e (u, 0) from hcore.symm]
    exact isLeftDehnTwist_bandTwist he hpos
  · rw [loopAut_apply, hx]
    simp only [neg_neg, zpow_one, zpow_neg]

end Canon.StandardSurface

end
