import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.MeetOpen
import Mathlib.Algebra.Category.Ring.FilteredColimits

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

open Spa

/-- Refinement transitivity, the denominators: `r'.s = p.s * (c * c')`. -/
theorem refine_trans_s (p r r' : RationalPresentation A) (c c' : A) (hc : r.s = p.s * c)
    (hc' : r'.s = r.s * c') : r'.s = p.s * (c * c') := by
  rw [hc', hc, mul_assoc]

/-- Refinement transitivity, the numerators: `t * (c * c') ∈ r'.T` for `t ∈ p.T`. -/
theorem refine_trans_T (p r r' : RationalPresentation A) (c c' : A)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) (hT' : ∀ t ∈ r.T, t * c' ∈ r'.T) :
    ∀ t ∈ p.T, t * (c * c') ∈ r'.T := fun t ht => by
  rw [← mul_assoc]
  exact hT' _ (hT t ht)

/-- The meet of three `(p ∧ p') ∧ q`, the openness of each meet ideal being H3. -/
def meet3 [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    RationalPresentation A :=
  meet (meet p p' (H_meet_isOpen_holds P p p')) q
    (H_meet_isOpen_holds P (meet p p' (H_meet_isOpen_holds P p p')) q)

/-- `(p ∧ p') ∧ q` refines `p`: the denominator. -/
theorem meet3_s_left [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    (meet3 P p p' q).s = p.s * (p'.s * q.s) :=
  refine_trans_s p _ _ p'.s q.s (meet_s_left p p' _) (meet_s_left _ q _)

/-- `(p ∧ p') ∧ q` refines `p`: the numerators. -/
theorem meet3_T_left [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    ∀ t ∈ p.T, t * (p'.s * q.s) ∈ (meet3 P p p' q).T :=
  refine_trans_T p _ _ p'.s q.s (meet_left_mem p p' _) (meet_left_mem _ q _)

/-- `(p ∧ p') ∧ q` refines `p'`: the denominator. -/
theorem meet3_s_right [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    (meet3 P p p' q).s = p'.s * (p.s * q.s) :=
  refine_trans_s p' _ _ p.s q.s (meet_s_right p p' _) (meet_s_left _ q _)

/-- `(p ∧ p') ∧ q` refines `p'`: the numerators. -/
theorem meet3_T_right [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    ∀ t ∈ p'.T, t * (p.s * q.s) ∈ (meet3 P p p' q).T :=
  refine_trans_T p' _ _ p.s q.s (meet_right_mem p p' _) (meet_left_mem _ q _)

/-- `U((p ∧ p') ∧ q) = (U(p) ∩ U(p')) ∩ U(q)` (H4 twice). -/
theorem rationalOpen_meet3 [DecidableEq A] (P : HuberPair A) (p p' q : RationalPresentation A) :
    rationalOpen P (meet3 P p p' q).T (meet3 P p p' q).s =
      (rationalOpen P p.T p.s ∩ rationalOpen P p'.T p'.s) ∩ rationalOpen P q.T q.s :=
  (rationalOpen_meet P _ q _).trans
    (congrArg (· ∩ rationalOpen P q.T q.s) (rationalOpen_meet P p p' _))

/-- Along a refinement `r` of `p` inside `W`, `ψ̂_r(f_r) = ψ̂_p(f_p)`: the section compatibility
gives `φ(f_p) = f_r` and H10 gives `ψ̂_r ∘ φ = ψ̂_p`. -/
theorem psiHat_section_refine {P : HuberPair A} (x : Spa P) {W : Set (Spa P)}
    (f : structureSections P W) (p r : RationalPresentation A)
    (hpW : rationalOpen P p.T p.s ⊆ W) (hrW : rationalOpen P r.T r.s ⊆ W) (c : A)
    (hc : r.s = p.s * c) (hT : ∀ t ∈ p.T, t * c ∈ r.T) (h10 : H_psiHat_refine x p r c hc hT)
    (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs))
    (hs' : IsUnit (toK x r.s)) (hψ' : Continuous (psi x r hs')) :
    psiHat x r hs' hψ' (f.1 ⟨r, hrW⟩) = psiHat x p hs hψ (f.1 ⟨p, hpW⟩) := by
  rw [← section_refine P f ⟨p, hpW⟩ ⟨r, hrW⟩ c hc hT]
  exact RingHom.congr_fun (h10 hs hs' hψ hψ') _

/-- Equal germs (through `forget₂ TopCommRingCat CommRingCat`) have a common open `V ∋ x` on
whose rational charts the two sections agree. -/
theorem germ_eq_charts {P : HuberPair A} (x : Spa P) (W W' : Opens (TopCat.of (Spa P)))
    (hx : x ∈ W) (hx' : x ∈ W') (f : structureSections P W) (f' : structureSections P W')
    (h : germ W x hx f = germ W' x hx' f') :
    ∃ (V : Opens (TopCat.of (Spa P))) (_ : x ∈ V) (hVW : (V : Set (Spa P)) ⊆ W)
      (hVW' : (V : Set (Spa P)) ⊆ W'), ∀ (r : RationalPresentation A)
      (hrV : rationalOpen P r.T r.s ⊆ V),
      f.1 ⟨r, hrV.trans hVW⟩ = f'.1 ⟨r, hrV.trans hVW'⟩ := by
  obtain ⟨V, hxV, iU, iV, e⟩ := TopCat.Presheaf.germ_eq
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) x hx hx' f f' h
  have e' : structureSections.restrict P iU.le f = structureSections.restrict P iV.le f' := e
  exact ⟨V, hxV, iU.le, iV.le, fun r hrV =>
    congrArg (fun g : structureSections P V => g.1 ⟨r, hrV⟩) e'⟩

/-- (H11 as a step) holds: both representatives are read at the meet of three
`(p ∧ p') ∧ q`, with `x ∈ U(q) ⊆ V` from H6 and `V` from `germ_eq`. -/
theorem H11_step_holds (P : HuberPair A) : H11_step P := by
  classical
  intro h6 h8 h9 h10 x W W' hx hx' f f' p p' hpW hpW' hs hψ hs' hψ' hxp hxp' hgerm
  obtain ⟨V, hxV, hVW, hVW', hV⟩ := germ_eq_charts x W W' hx hx' f f' hgerm
  obtain ⟨q, hxq, hqV⟩ := h6 V V.2 x hxV
  have hU := rationalOpen_meet3 P p p' q
  have hmV : rationalOpen P (meet3 P p p' q).T (meet3 P p p' q).s ⊆ V :=
    hU ▸ Set.inter_subset_right.trans hqV
  have hxm : x ∈ rationalOpen P (meet3 P p p' q).T (meet3 P p p' q).s :=
    hU ▸ ⟨⟨hxp, hxp'⟩, hxq⟩
  have hsm := h8 x _ hxm
  have hψm := h9 x _ hxm hsm
  have hL := psiHat_section_refine x f p _ hpW (hmV.trans hVW) _ (meet3_s_left P p p' q)
    (meet3_T_left P p p' q) (h10 x _ _ _ _ _) hs hψ hsm hψm
  have hR := psiHat_section_refine x f' p' _ hpW' (hmV.trans hVW') _ (meet3_s_right P p p' q)
    (meet3_T_right P p p' q) (h10 x _ _ _ _ _) hs' hψ' hsm hψm
  rw [← hL, ← hR, hV _ hmV]

/-- (`stalkRel_iff` as a step) holds: a witness of `stalkRel` is read back on the given chart by
H11 for `f` and for `g`. -/
theorem stalkRel_iff_step_holds (P : HuberPair A) : stalkRel_iff_step P := by
  intro h11 x W hx f g p hpW hxp hs hψ
  refine ⟨fun ⟨W', hx', f', g', p', hpW', hxp', hs', hψ', hf, hg, hle⟩ => ?_,
    fun hle => ⟨W, hx, f, g, p, hpW, hxp, hs, hψ, rfl, rfl, hle⟩⟩
  rw [h11 x W' W hx' hx f' f p' p hpW' hpW hs' hψ' hs hψ hxp' hxp hf,
    h11 x W' W hx' hx g' g p' p hpW' hpW hs' hψ' hs hψ hxp' hxp hg] at hle
  exact hle

end StalkValuation
