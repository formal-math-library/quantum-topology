/-
The turns along the first circle of the loops in the one-holed torus under left-handed twists.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Images
import Canon.Lemmas.Topology.AnnulusInTorus
import Canon.Lemmas.Topology.CircleFibre
import Canon.Surface.Primitive

/-!
# Turns under twists

The turns of a loop along the first circle are unchanged by a twist about a curve all of whose
loops have no turns: along the band of the twist the first coordinate lifts to the line, so the
twist moves it by a real function.  A loop in the boundary has no turns.

## Main definitions

* `BordismPresentation.OneHoledTorus.turns`: the number of turns along the first circle.

## Main results

* `BordismPresentation.OneHoledTorus.turns_eq_zero_of_coboundAnnulus`.
* `BordismPresentation.OneHoledTorus.exists_band`: a left-handed twist is isotopic to the twist
  of a band around its curve.
* `BordismPresentation.OneHoledTorus.turns_twist`.
-/

open scoped Manifold ContDiff
open Set Function Surface

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The first coordinate in the torus. -/
def firstCoord : C(Body, Circle) :=
  ContinuousMap.fst.comp inclusion

/-- The number of turns of a loop along the first circle. -/
def turns (γ : C(Circle, Body)) : ℤ :=
  Circle.degree (firstCoord.comp γ)

/-- The turns are the first entry of the class in the torus. -/
theorem turns_eq (γ : C(Circle, Body)) : turns γ = torusClass γ 0 :=
  rfl

/-- Loops homotopic in the surface have the same turns. -/
theorem turns_eq_of_homotopic {γ γ' : C(Circle, Body)} (h : γ.Homotopic γ') : turns γ = turns γ' :=
  Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h)

/-- A loop in the boundary does not turn along the first circle. -/
theorem turns_eq_zero_of_boundary {γ : C(Circle, Body)}
    (h : ∀ z, γ z ∈ (𝓡∂ 2).boundary Body) : turns γ = 0 := by
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_ne (firstCoord.comp γ) negOne fun z e => by
    have hc : γ z ∈ curve := congrArg (fun u : Circle => (u : ℂ)) e
    exact disjoint_left.1 disjoint_curve hc (h z)
  rw [turns, show firstCoord.comp γ = ⟨fun z => Circle.exp (L z), by fun_prop⟩ from
    ContinuousMap.ext fun z => (hL z).symm]
  exact Circle.degree_exp_comp L

/-- A loop in a curve which cobounds an annulus with a boundary circle does not turn along the
first circle. -/
theorem turns_eq_zero_of_coboundAnnulus {c d : Set Body} (hd : IsBoundaryCircle (𝓡∂ 2) d)
    (hcd : CoboundAnnulus c d) {δ : C(Circle, Body)} (hδ : range δ ⊆ c) : turns δ = 0 := by
  obtain ⟨f, hf, h0, h1⟩ := hcd
  obtain ⟨x, -, rfl⟩ := hd
  have hmem : ∀ z, δ z ∈ range f := fun z => by
    obtain ⟨p, -, hp⟩ := h0.symm.subset (hδ (mem_range_self z))
    exact ⟨p, hp⟩
  let u : C(Circle, Circle) :=
    ⟨fun z => (hf.toHomeomorph.symm ⟨δ z, hmem z⟩).1, by fun_prop⟩
  have hu : ∀ z, f (u z, 0) = δ z := fun z => by
    obtain ⟨p, hp, e⟩ := h0.symm.subset (hδ (mem_range_self z))
    have hp' : hf.toHomeomorph.symm ⟨δ z, hmem z⟩ = p :=
      hf.toHomeomorph.symm_apply_eq.2 (Subtype.ext e.symm)
    show f ((hf.toHomeomorph.symm ⟨δ z, hmem z⟩).1, 0) = δ z
    rw [hp', ← e]
    exact congrArg f (Prod.ext rfl hp.symm)
  have hF : δ.Homotopic ⟨fun z => f (u z, 1),
      hf.continuous.comp (u.continuous.prodMk continuous_const)⟩ :=
    ⟨⟨⟨fun q : unitInterval × Circle => f (u q.2, q.1),
      hf.continuous.comp ((u.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
      fun z => hu z, fun _ => rfl⟩⟩
  rw [turns_eq_of_homotopic hF]
  exact turns_eq_zero_of_boundary fun z => connectedComponentIn_subset _ _
    (h1.subset (mem_image_of_mem f (show (u z, (1 : unitInterval)) ∈ {p | p.2 = 1} from rfl)))

/-- A left-handed twist about `c` is isotopic to the map which is the twist of a band around
`c` by minus one turn and the identity outside. -/
theorem exists_band {c : Set Body} {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation c (HomeoMod.mk t)) :
    ∃ (b : C(Circle × Icc (0 : ℝ) 1, Body)) (m : Body ≃ₜ Body), Topology.IsEmbedding b ∧
      b '' {p | (p.2 : ℝ) = 1 / 2} = c ∧
      (∀ p, m (b p) = b (AnnulusTwist.twist ((-1 : ℤ) : ℝ) p)) ∧
      (∀ x ∉ range b, m x = x) ∧
      ((t : Body ≃ₜ Body) : C(Body, Body)).Homotopic (m : C(Body, Body)) := by
  obtain ⟨h, f, f', c₀, hff, hpos, hhc, hmk⟩ := ht
  obtain ⟨e, fe, hemb, hsm, -, -, hcore, hfe, hfo, hmkfe⟩ := hpos
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := orientation) (∅ : Set Body))
  have hiso : (QuotientGroup.mk (i fe) : HomeoMod orientation (∅ : Set Body)) =
      (QuotientGroup.mk f)⁻¹ := by
    have hf : i f'⁻¹ = f⁻¹ := by
      rw [map_inv]
      exact congrArg _ (Subtype.ext hff)
    rw [← QuotientGroup.mk_inv, ← hf]
    refine HomeoMod.mk_eq_mk_iff.2 ?_
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hmkfe))
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun u => (hF u).imp fun _ hk =>
      ⟨diffeoGroup_le_homeoGroup (o := orientation) ∅ hk.1, hk.2⟩⟩
  set m := h * (i fe)⁻¹ * h⁻¹ with hm
  have htm : (QuotientGroup.mk t : HomeoMod orientation (∅ : Set Body)) = QuotientGroup.mk m := by
    refine Eq.trans hmk.symm ?_
    rw [hm, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv _ (i fe), hiso, inv_inv]
  obtain ⟨F⟩ := HomeoMod.mk_eq_mk_iff.1 htm
  refine ⟨⟨fun p => (h : Body ≃ₜ Body) (e p), (h : Body ≃ₜ Body).continuous.comp hsm.continuous⟩,
    (m : Body ≃ₜ Body), (h : Body ≃ₜ Body).isEmbedding.comp hemb, ?_, fun p => ?_, fun x hx => ?_,
    ⟨F.toHomotopy⟩⟩
  · rw [← hhc, ← hcore, image_image]
    rfl
  · show (h : Body ≃ₜ Body) ((fe : Body ≃ₜ Body).symm
      ((h : Body ≃ₜ Body).symm ((h : Body ≃ₜ Body) (e p)))) = (h : Body ≃ₜ Body) (e _)
    rw [Homeomorph.symm_apply_apply]
    refine congrArg _ ?_
    rw [Homeomorph.symm_apply_eq, hfe, ← Homeomorph.mul_apply, ← AnnulusTwist.twist_add,
      show (1 : ℝ) + ((-1 : ℤ) : ℝ) = 0 by norm_num, AnnulusTwist.twist_zero,
      Homeomorph.one_apply]
  · show (h : Body ≃ₜ Body) ((fe : Body ≃ₜ Body).symm ((h : Body ≃ₜ Body).symm x)) = x
    have hn : (h : Body ≃ₜ Body).symm x ∉ range e := fun ⟨p, hp⟩ =>
      hx ⟨p, show (h : Body ≃ₜ Body) (e p) = x by rw [hp, Homeomorph.apply_symm_apply]⟩
    rw [(fe : Body ≃ₜ Body).symm_apply_eq.2 (hfo _ hn).symm, Homeomorph.apply_symm_apply]

/-- A map supported in a band on whose middle circle the first coordinate does not turn keeps
the turns of every loop. -/
theorem turns_comp_of_supported {b : C(Circle × Icc (0 : ℝ) 1, Body)}
    (hb : Topology.IsEmbedding b) {τ : C(Circle × Icc (0 : ℝ) 1, Circle × Icc (0 : ℝ) 1)}
    {g : C(Body, Body)} (hg : ∀ p, g (b p) = b (τ p)) (hg' : ∀ x ∉ range b, g x = x)
    (hcore : turns (b.comp ⟨fun z => (z, Torus.half), by fun_prop⟩) = 0) (γ : C(Circle, Body)) :
    turns (g.comp γ) = turns γ := by
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hcore
  have hφ' : ∀ z, firstCoord (b (z, Torus.half)) = Circle.exp (φ z) := fun z => hφ z
  let f : C(Circle × Icc (0 : ℝ) 1, Circle) :=
    ⟨fun p => firstCoord (b p) / Circle.exp (φ p.1), by fun_prop⟩
  obtain ⟨Y, hY, -⟩ := Torus.exists_lift_of_core f fun z => by simp [f, hφ']
  -- along the band the first coordinate lifts
  let L : C(Circle × Icc (0 : ℝ) 1, ℝ) := ⟨fun p => Y p + φ p.1, by fun_prop⟩
  have hL : ∀ p, Circle.exp (L p) = firstCoord (b p) := fun p => by
    show Circle.exp (Y p + φ p.1) = _
    rw [Circle.exp_add, hY]
    exact div_mul_cancel _ _
  have hR : IsClosed (range b) := (isCompact_range b.continuous).isClosed
  classical
  let D : Body → ℝ := fun x =>
    if hx : x ∈ range b then L (τ (hb.toHomeomorph.symm ⟨x, hx⟩)) - L (hb.toHomeomorph.symm ⟨x, hx⟩)
    else 0
  have hDb : ∀ p, D (b p) = L (τ p) - L p := fun p => by
    show dite _ _ _ = _
    rw [dif_pos (mem_range_self p),
      show hb.toHomeomorph.symm ⟨b p, mem_range_self p⟩ = p from
        hb.toHomeomorph.symm_apply_apply p]
  have hout : ∀ x ∈ closure (range b)ᶜ, D x = 0 := by
    intro x hx
    by_cases hxb : x ∈ range b
    · obtain ⟨p, rfl⟩ := hxb
      have hfix : g (b p) = b p :=
        closure_minimal (fun y hy => hg' y hy) (isClosed_eq g.continuous continuous_id) hx
      rw [hDb, hb.injective ((hg p).symm.trans hfix), sub_self]
    · exact dif_neg hxb
  have hDc : Continuous D := by
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set Body) = range b ∪ closure (range b)ᶜ from (eq_univ_of_forall fun x =>
      (Classical.em (x ∈ range b)).imp_right fun h => subset_closure h).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hout) hR isClosed_closure
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun x : range b =>
      L (τ (hb.toHomeomorph.symm x)) - L (hb.toHomeomorph.symm x)) (by fun_prop) fun x => ?_
    show _ = dite _ _ _
    rw [dif_pos x.2]
  have hD : ∀ x, firstCoord (g x) = firstCoord x * Circle.exp (D x) := fun x => by
    by_cases hxb : x ∈ range b
    · obtain ⟨p, rfl⟩ := hxb
      rw [hDb, hg, Circle.exp_sub, hL, hL]
      exact (mul_div_cancel _ _).symm
    · rw [hg' x hxb, hout x (subset_closure hxb)]
      simp
  refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q : unitInterval × Circle =>
    firstCoord (γ q.2) * Circle.exp ((q.1 : ℝ) * D (γ q.2)), by fun_prop⟩,
    fun z => ?_, fun z => ?_⟩⟩).symm
  · simp
  · simp [hD]

/-- A twist turns the loop along the middle of its band into a homotopic one. -/
theorem homotopic_twist_core (b : C(Circle × Icc (0 : ℝ) 1, Body)) {m : Body ≃ₜ Body}
    (hm : ∀ p, m (b p) = b (AnnulusTwist.twist ((-1 : ℤ) : ℝ) p)) :
    (((m : C(Body, Body))).comp (b.comp ⟨fun z => (z, Torus.half), by fun_prop⟩)).Homotopic
      (b.comp ⟨fun z => (z, Torus.half), by fun_prop⟩) := by
  have hc : Continuous fun q : unitInterval × Circle =>
      b (AnnulusTwist.twist (((-1 : ℤ) : ℝ) * (1 - (q.1 : ℝ))) (q.2, Torus.half)) := by
    have hprof := AnnulusTwist.contDiff_profile.continuous
    simp only [AnnulusTwist.twist_apply]
    fun_prop
  refine ⟨⟨⟨_, hc⟩, fun z => ?_, fun z => ?_⟩⟩
  · simp only [Icc.coe_zero, sub_zero, mul_one]
    exact (hm _).symm
  · simp [AnnulusTwist.twist_zero]

/-- A left-handed twist about a curve keeps the turns of every loop, when the loops in the curve
do not turn along the first circle, or when those in its image do not. -/
theorem turns_twist {c : Set Body} {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation c (HomeoMod.mk t))
    (hc : (∀ δ : C(Circle, Body), range δ ⊆ c → turns δ = 0) ∨
      ∀ δ : C(Circle, Body), range δ ⊆ (t : Body ≃ₜ Body) '' c → turns δ = 0)
    (γ : C(Circle, Body)) :
    turns (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) = turns γ := by
  obtain ⟨b, m, hb, hcore, hm, hm', hhom⟩ := exists_band ht
  have hsub : range (b.comp ⟨fun z => (z, Torus.half), by fun_prop⟩) ⊆ c := by
    rintro _ ⟨z, rfl⟩
    exact hcore ▸ ⟨(z, Torus.half), Torus.coe_half, rfl⟩
  have h0 : turns (b.comp ⟨fun z => (z, Torus.half), by fun_prop⟩) = 0 := by
    rcases hc with hc | hc
    · exact hc _ hsub
    refine (turns_eq_of_homotopic ((hhom.comp (ContinuousMap.Homotopic.refl _)).trans
      (homotopic_twist_core b hm))).symm.trans (hc _ ?_)
    rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem _ (hsub (mem_range_self z))
  rw [turns_eq_of_homotopic (hhom.comp (ContinuousMap.Homotopic.refl γ))]
  exact turns_comp_of_supported hb (τ := ⟨_, (AnnulusTwist.twist _).continuous⟩)
    (g := (m : C(Body, Body))) hm hm' h0 γ

end BordismPresentation.OneHoledTorus
