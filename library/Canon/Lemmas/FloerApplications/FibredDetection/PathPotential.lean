/-
Potentials of cocycles modulo two, and their extension across thin sets.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Potentials of cocycles modulo two

A potential of a cocycle on a set is a function whose increments are the values on the paths in
the set.  There is one on every simply connected set, a function that is a potential near every
point of a set is one on it, and on a path connected set two potentials differ by a constant.  A
potential on a part `A` of a locally path connected set is flat at a point when near it some
potential continues it; it extends to the flat points at which `A` is dense.  Where `A` has two
path connected sides flatness is the equality of the two differences.

## Main results

* `FarFloer.FibredDetection.exists_isPotentialOn`, `isPotentialOn_of_local`
* `FarFloer.FibredDetection.exists_extension`
* `FarFloer.FibredDetection.isPotentialFlat_iff_of_sides`
-/

open Set Filter Topology unitInterval
open VanKampen (IsCocycleOn)

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X]
  {Φ : ∀ a b : X, Path a b → Multiplicative (ZMod 2)} {s A D : Set X} {G G' : X → ZMod 2}

/-- The increments of `G` are the values of `Φ` on the paths in `A`. -/
def IsPotentialOn (Φ : ∀ a b : X, Path a b → Multiplicative (ZMod 2)) (A : Set X)
    (G : X → ZMod 2) : Prop :=
  ∀ (a b : X) (p : Path a b), (∀ t, p t ∈ A) → Multiplicative.toAdd (Φ a b p) = G b - G a

/-- Near `q` the potential `G` on `A` is continued by a potential on a neighbourhood in `s`. -/
def IsPotentialFlat (Φ : ∀ a b : X, Path a b → Multiplicative (ZMod 2)) (s A : Set X)
    (G : X → ZMod 2) (q : X) : Prop :=
  ∃ D ∈ 𝓝[s] q, D ⊆ s ∧ ∃ H, IsPotentialOn Φ D H ∧ ∀ a ∈ A ∩ D, G a = H a

/-- Neighbourhoods within the set contain path connected ones. -/
def IsLocallyPathConnectedOn (s : Set X) : Prop :=
  ∀ q ∈ s, ∀ D ∈ 𝓝[s] q, ∃ E ⊆ D, E ∈ 𝓝[s] q ∧ IsPathConnected E

/-- A potential is one on every smaller set. -/
theorem IsPotentialOn.mono (hG : IsPotentialOn Φ A G) {B : Set X} (hB : B ⊆ A) :
    IsPotentialOn Φ B G := fun a b p hp => hG a b p fun t => hB (hp t)

/-- A constant added to a potential gives a potential. -/
theorem IsPotentialOn.add_const (hG : IsPotentialOn Φ A G) (c : ZMod 2) :
    IsPotentialOn Φ A fun x => G x + c := fun a b p hp => by
  rw [hG a b p hp, add_sub_add_right_eq_sub]

/-- Two potentials differ equally at joined points. -/
theorem IsPotentialOn.sub_eq (hG : IsPotentialOn Φ A G) (hG' : IsPotentialOn Φ A G') {a b : X}
    (h : JoinedIn A a b) : G a - G' a = G b - G' b := by
  have h1 := hG a b h.somePath h.somePath_mem
  rw [hG' a b h.somePath h.somePath_mem] at h1
  linear_combination h1

/-- A cocycle has a potential on a simply connected part of its domain. -/
theorem exists_isPotentialOn (hΦ : IsCocycleOn s Φ) (hD : D ⊆ s) [SimplyConnectedSpace D] :
    ∃ G, IsPotentialOn Φ D G := by
  classical
  obtain ⟨z₀⟩ : Nonempty D := inferInstance
  let g : C(D, X) := ⟨(↑), continuous_subtype_val⟩
  let e : ∀ z : D, Path z₀ z := fun z => PathConnectedSpace.somePath z₀ z
  refine ⟨fun x => if hx : x ∈ D then Multiplicative.toAdd (Φ _ _ ((e ⟨x, hx⟩).map g.continuous))
    else 0, fun a b p hp => ?_⟩
  have ha : a ∈ D := p.source ▸ hp 0
  have hb : b ∈ D := p.target ▸ hp 1
  simp only [dif_pos ha, dif_pos hb]
  let p' : Path (⟨a, ha⟩ : D) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk hp
      source' := by simp
      target' := by simp }
  have hg : ∀ z, g z ∈ s := fun z => hD z.2
  have h1 := hΦ.map_eq g hg (e ⟨b, hb⟩) ((e ⟨a, ha⟩).trans p')
  rw [hΦ.map_trans g hg, VanKampen.congr_of_forall_eq Φ (p'.map g.continuous) p fun _ => rfl]
    at h1
  rw [h1, toAdd_mul, add_sub_cancel_left]

/-- A potential near every point of a set is one on it. -/
theorem isPotentialOn_of_local (hΦ : IsCocycleOn s Φ) (hA : A ⊆ s)
    (hloc : ∀ q ∈ A, ∃ D ∈ 𝓝[A] q, IsPotentialOn Φ D G) : IsPotentialOn Φ A G := by
  intro a b p hp
  let w : I → ZMod 2 := fun t =>
    Multiplicative.toAdd (Φ _ _ (p.subpath 0 t)) - G (p t)
  have hw : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    obtain ⟨D, hD, hGD⟩ := hloc _ (hp u)
    have hpre : {t | p t ∈ D} ∈ 𝓝 u := by
      have : Tendsto p (𝓝 u) (𝓝[A] p u) :=
        tendsto_nhdsWithin_iff.2 ⟨p.continuous.tendsto u, .of_forall hp⟩
      exact this hD
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
    filter_upwards [Metric.ball_mem_nhds u hε] with t ht
    have key : ∀ x y : I, x ≤ y → dist x u < ε → dist y u < ε → w x = w y := by
      intro x y hxy hx hy
      have hIcc : ∀ z ∈ Icc x y, p z ∈ D := fun z hz => hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hx hy
        exact ⟨by linarith [hx.1, show (x : ℝ) ≤ z from hz.1],
          by linarith [hy.2, show (z : ℝ) ≤ y from hz.2]⟩)
      have h1 := hΦ.subpath_mul p (u := 0) (r := x) (v := y) nonneg' hxy fun z _ => hA (hp z)
      have h2 := hGD _ _ (p.subpath x y) (VanKampen.subpath_mem_of_le p hxy hIcc)
      simp only [w, h1, toAdd_mul, h2]
      ring
    rcases le_total t u with h | h
    · exact key t u h ht (by simpa using hε)
    · exact (key u t h (by simpa using hε) ht).symm
  have h01 : w 1 = w 0 := hw.apply_eq_of_preconnectedSpace 1 0
  have h0 : w 0 = -G a := by
    simp only [w, Path.subpath_self, hΦ.refl (hA (hp 0)), toAdd_one, p.source, zero_sub]
  have h1 : w 1 = Multiplicative.toAdd (Φ a b p) - G b := by
    simp only [w, p.target]
    rw [VanKampen.congr_of_forall_eq Φ (p.subpath 0 1) p fun x => by
      show p (Icc.convexComb 0 1 x) = p x
      rw [Icc.convexComb_zero_one]]
  rw [h0, h1] at h01
  linear_combination h01

/-- Continuations agree at a point at which the part is dense. -/
theorem eq_of_isPotentialOn_of_mem_closure (hs : IsLocallyPathConnectedOn s) {q : X} (hq : q ∈ s)
    (hcl : q ∈ closure A) (hAs : A ⊆ s) {D' : Set X} {H H' : X → ZMod 2} (hD : D ∈ 𝓝[s] q)
    (hD' : D' ∈ 𝓝[s] q) (hH : IsPotentialOn Φ D H) (hH' : IsPotentialOn Φ D' H')
    (hGH : ∀ a ∈ A ∩ D, G a = H a) (hGH' : ∀ a ∈ A ∩ D', G a = H' a) : H q = H' q := by
  obtain ⟨E, hE, hEn, hEp⟩ := hs q hq (D ∩ D') (inter_mem hD hD')
  obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hEn
  obtain ⟨a, haU, haA⟩ := mem_closure_iff_nhds.1 hcl U hU
  have haE : a ∈ E := hUE ⟨haU, hAs haA⟩
  have hqE : q ∈ E := mem_of_mem_nhdsWithin hq hEn
  have := (hH.mono (hE.trans inter_subset_left)).sub_eq (hH'.mono (hE.trans inter_subset_right))
    (hEp.joinedIn q hqE a haE)
  rw [← hGH a ⟨haA, (hE haE).1⟩, ← hGH' a ⟨haA, (hE haE).2⟩, sub_self, sub_eq_zero] at this
  exact this

/-- **Extension.** A potential on an open part extends to the points at which it is flat and the
part is dense. -/
theorem exists_extension (hΦ : IsCocycleOn s Φ) (hs : IsLocallyPathConnectedOn s) (hA : A ⊆ s)
    (hAo : ∀ a ∈ A, A ∈ 𝓝[s] a) (hG : IsPotentialOn Φ A G) {B : Set X} (hB : B ⊆ s) (hAB : A ⊆ B)
    (hflat : ∀ q ∈ B, q ∈ closure A ∧ IsPotentialFlat Φ s A G q) :
    ∃ G', IsPotentialOn Φ B G' ∧ ∀ a ∈ A, G' a = G a := by
  classical
  choose D hD hDs H hH hGH using fun q (hq : q ∈ B) => (hflat q hq).2
  let G' : X → ZMod 2 := fun q => if hq : q ∈ B then H q hq q else 0
  have hA' : ∀ a ∈ A, G' a = G a := fun a ha => by
    simp only [G', dif_pos (hAB ha)]
    exact (eq_of_isPotentialOn_of_mem_closure hs (hA ha) (subset_closure ha) hA (hD a (hAB ha))
      (hAo a ha) (hH a (hAB ha)) hG (hGH a (hAB ha)) fun x _ => rfl)
  refine ⟨G', isPotentialOn_of_local hΦ hB fun q hq => ?_, hA'⟩
  obtain ⟨U, hUo, hqU, hUD⟩ := mem_nhdsWithin.1 (hD q hq)
  have heq : ∀ x ∈ U ∩ B, G' x = H q hq x := fun x hx => by
    simp only [G', dif_pos hx.2]
    exact eq_of_isPotentialOn_of_mem_closure hs (hB hx.2) (hflat x hx.2).1 hA (hD x hx.2)
      (mem_of_superset (inter_mem_nhdsWithin s (hUo.mem_nhds hx.1)) fun y hy => hUD ⟨hy.2, hy.1⟩)
      (hH x hx.2) (hH q hq) (hGH x hx.2) (hGH q hq)
  refine ⟨U ∩ B, mem_of_superset (inter_mem_nhdsWithin B (hUo.mem_nhds hqU))
    fun y hy => ⟨hy.2, hy.1⟩, fun a b p hp => ?_⟩
  rw [heq a (p.source ▸ hp 0), heq b (p.target ▸ hp 1)]
  exact hH q hq a b p fun t => hUD ⟨(hp t).1, hB (hp t).2⟩

/-- **Two sides.** Where the part near a point falls into two path connected sides that both reach
the point, the potential is flat exactly when it differs equally from a potential there on the
two sides. -/
theorem isPotentialFlat_iff_of_sides (hs : IsLocallyPathConnectedOn s) (hAs : A ⊆ s)
    (hG : IsPotentialOn Φ A G) (hDs : D ⊆ s) {H : X → ZMod 2} (hH : IsPotentialOn Φ D H)
    {P Q : Set X} (hP : IsPathConnected P) (hQ : IsPathConnected Q) (hPA : P ⊆ A ∩ D)
    (hQA : Q ⊆ A ∩ D) (hcover : A ∩ D ⊆ P ∪ Q) {q a b : X} (hq : D ∈ 𝓝[s] q) (hqs : q ∈ s)
    (hqP : q ∈ closure P) (hqQ : q ∈ closure Q) (ha : a ∈ P) (hb : b ∈ Q) :
    IsPotentialFlat Φ s A G q ↔ G a - H a = G b - H b := by
  have hconst : ∀ {S : Set X}, IsPathConnected S → S ⊆ A ∩ D → ∀ {x y}, x ∈ S → y ∈ S →
      G x - H x = G y - H y := fun hS hSA _ _ hx hy =>
    (hG.mono (hSA.trans inter_subset_left)).sub_eq (hH.mono (hSA.trans inter_subset_right))
      (hS.joinedIn _ hx _ hy)
  constructor
  · rintro ⟨D', hD', -, H', hH', hGH'⟩
    obtain ⟨E, hE, hEn, hEp⟩ := hs q hqs (D ∩ D') (inter_mem hq hD')
    obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hEn
    obtain ⟨x, hxU, hxP⟩ := mem_closure_iff_nhds.1 hqP U hU
    obtain ⟨y, hyU, hyQ⟩ := mem_closure_iff_nhds.1 hqQ U hU
    have hxE : x ∈ E := hUE ⟨hxU, hAs (hPA hxP).1⟩
    have hyE : y ∈ E := hUE ⟨hyU, hAs (hQA hyQ).1⟩
    have := (hH'.mono (hE.trans inter_subset_right)).sub_eq (hH.mono (hE.trans inter_subset_left))
      (hEp.joinedIn x hxE y hyE)
    rw [← hGH' x ⟨(hPA hxP).1, (hE hxE).2⟩, ← hGH' y ⟨(hQA hyQ).1, (hE hyE).2⟩] at this
    rw [hconst hP hPA ha hxP, hconst hQ hQA hb hyQ, this]
  · intro hab
    refine ⟨D, hq, hDs, fun x => H x + (G a - H a), hH.add_const _, fun x hx => ?_⟩
    rcases hcover hx with h | h
    · rw [← hconst hP hPA h ha]; ring
    · rw [hab, ← hconst hQ hQA h hb]; ring

end FarFloer.FibredDetection
