/-
Open sets of times and parameters with closed sets of cut times.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Change
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Times at which families of manifolds are cut

Families of manifolds in `ℝ^r × ℝ^d × |Δ^l|_e` lie over an open set of times and parameters. In each
direction of `ℝ^d` they are cut at some times: there they submerse onto the directions of `ℝ^d` from
this one on. The cut times form intervals for the bordisms of Calaque and Scheimbauer, and they are
points for those of Lurie.

## Main definitions

* `HigherBord.CutDomain`: the open sets with their cut times.
* `HigherBord.boxDomain`: the boxes of a family of intervals.
* `HigherBord.HasEquationAt`: equations of families of manifolds that are cut in some directions.
-/

open Set Filter AdditionalLemmas.PBordSegal
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- An open set of times and parameters with a closed set of **cut times** in every direction.
Through every cut time passes a smooth function of the parameter whose values are cut times. -/
structure CutDomain (d l : ℕ) where
  base : Set ((Fin d → ℝ) × ExtSimplex l)
  isOpen_base : IsOpen base
  cut (i : Fin d) : Set (ℝ × ExtSimplex l)
  isClosed_cut (i) : IsClosed (cut i)
  exists_isSmooth (i) : ∀ p ∈ cut i, ∃ g : ExtSimplex l → ℝ, ExtSimplex.IsSmooth g ∧ g p.2 = p.1 ∧
    ∀ s, (g s, s) ∈ cut i

namespace CutDomain

variable (D : CutDomain d l)

/-- The directions from a cut one on. -/
def dirs (q : (Fin d → ℝ) × ExtSimplex l) : Set (Fin d) := {j | ∃ i ≤ j, (q.1 i, q.2) ∈ D.cut i}

/-- The directions from a cut one on are near a point among those at the point. -/
theorem eventually_dirs_subset (q : (Fin d → ℝ) × ExtSimplex l) :
    ∀ᶠ q' in 𝓝 q, D.dirs q' ⊆ D.dirs q := by
  have h (i : Fin d) : ∀ᶠ q' in 𝓝 q, (q'.1 i, q'.2) ∈ D.cut i → (q.1 i, q.2) ∈ D.cut i := by
    by_cases hq : (q.1 i, q.2) ∈ D.cut i
    · exact .of_forall fun _ _ => hq
    · have h1 : Continuous fun q : (Fin d → ℝ) × ExtSimplex l => (q.1 i, q.2) := by fun_prop
      filter_upwards [((D.isClosed_cut i).preimage h1).isOpen_compl.mem_nhds hq] with q' hq' h
      exact (hq' h).elim
  filter_upwards [eventually_all.2 h] with q' hq' j ⟨i, hi, hij⟩
  exact ⟨i, hi, hq' i hij⟩

end CutDomain

/-- The boxes of a family of intervals. They are cut over the intervals. -/
def boxDomain (I : ∀ i, IntSimplex (k i) l) : CutDomain d l where
  base := boxFamily I
  isOpen_base := isOpen_boxes I
  cut i := {p | p.1 ∈ cuts (I i) p.2}
  isClosed_cut i := by
    have h1 : {p : ℝ × ExtSimplex l | p.1 ∈ cuts (I i) p.2} =
        ⋃ c, {p | (I i).a c p.2 ≤ p.1} ∩ {p | p.1 ≤ (I i).b c p.2} := by
      ext p
      simp [cuts]
    have ha := (I i).continuous_a
    have hb := (I i).continuous_b
    exact h1 ▸ isClosed_iUnion_of_finite fun c => (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  exists_isSmooth i := by
    rintro ⟨t, s⟩ h
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨A, hA, hAa⟩ := (I i).smooth_a c
    obtain ⟨B, hB, hBb⟩ := (I i).smooth_b c
    have hlt := (I i).lt c
    -- keep the ratio in which the time divides the interval
    obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
        (I i).a c s + u * ((I i).b c s - (I i).a c s) = t := by
      have h0 := sub_pos.2 (hlt s)
      refine ⟨(t - (I i).a c s) / ((I i).b c s - (I i).a c s), ?_, ?_, ?_⟩
      · exact div_nonneg (sub_nonneg.2 hc.1) h0.le
      · exact (div_le_one h0).2 (sub_le_sub_right hc.2 _)
      · rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel]
    refine ⟨fun s => (I i).a c s + u * ((I i).b c s - (I i).a c s),
      ⟨fun s => A s + u * (B s - A s), hA.add (contDiff_const.mul (hB.sub hA)), fun s => ?_⟩, hu,
      fun s => mem_iUnion.2 ⟨c, ?_, ?_⟩⟩
    · simp only [hAa, hBb]
    · exact le_add_of_nonneg_right (mul_nonneg hu0 (sub_pos.2 (hlt s)).le)
    · linarith [mul_le_of_le_one_left (sub_pos.2 (hlt s)).le hu1]

/-- Near the point `x` the set `M` has an equation like a family of manifolds that is cut in the
directions `J`: the kernel of its derivative reaches all directions of the simplex, together with
all values of the coordinates in `J`. -/
def HasEquationAt (n : ℕ) (J : Set (Fin d)) (M : Set (Total r d l)) (x : Total r d l) : Prop :=
  ∃ (c : ℕ) (F : Ambient r d l → Fin c → ℝ), c + (n + l) = Module.finrank ℝ (Ambient r d l) ∧
    IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
    (∀ e, fderiv ℝ F x.toAmbient e = 0 → ∑ j, e.2.2 j = 0) ∧
    ∀ (t : Fin d → ℝ) (v : Fin (l + 1) → ℝ), ∑ j, v j = 0 →
      ∃ e, fderiv ℝ F x.toAmbient e = 0 ∧ e.2.2 = v ∧ ∀ j ∈ J, e.2.1 j = t j

variable {J J' : Set (Fin d)} {M N : Set (Total r d l)} {x : Total r d l}

/-- A set that is submersed like a family of manifolds has such an equation. -/
theorem hasEquationAt_of_isSubmersiveOnAt {D : CutDomain d l}
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
      x.toAmbient)
    (hcut : ∀ i, (x.2.1 i, x.2.2) ∈ D.cut i → IsSubmersiveOnAt (n + l) (Total.toAmbient '' M)
      (cutProj r d l i) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    HasEquationAt n (D.dirs x.2) M x := by
  by_cases hx : ∃ i, (x.2.1 i, x.2.2) ∈ D.cut i
  · -- the least cut coordinate bounds all the others
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {i | _} hx
    obtain ⟨-, c, F, hc, hF, h1, h2⟩ := hcut i hi
    refine ⟨c, F, hc, hF, fun e he => (mem_simplexDirection _).1 (h1 e he).2, fun t v hv => ?_⟩
    obtain ⟨e, he, hev⟩ := h2 (fun j => t j.1, v) ⟨trivial, (mem_simplexDirection _).2 hv⟩
    exact ⟨e, he, congrArg Prod.snd hev, fun j ⟨j', hj, hj'⟩ =>
      congrFun (congrArg Prod.fst hev) ⟨j, (not_lt.1 (hmin j' hj')).trans hj⟩⟩
  · obtain ⟨-, c, F, hc, hF, h1, h2⟩ := h
    refine ⟨c, F, hc, hF, fun e he => (mem_simplexDirection _).1 (h1 e he), fun t v hv => ?_⟩
    obtain ⟨e, he, hev⟩ := h2 v ((mem_simplexDirection _).2 hv)
    exact ⟨e, he, hev, fun _ ⟨j', _, hj'⟩ => (hx ⟨j', hj'⟩).elim⟩

/-- A family of bordisms has such equations. -/
theorem PBordSimplex.hasEquationAt (τ : PBordSimplex r n d k l) (hx : x ∈ τ.M) :
    HasEquationAt n ((boxDomain τ.I).dirs x.2) τ.M x :=
  hasEquationAt_of_isSubmersiveOnAt (τ.submersion x hx) fun i hi => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    exact τ.cut_submersive i j x hx hj.1 hj.2

namespace HasEquationAt

/-- With such an equation the set is submersed onto the simplex. -/
theorem isSubmersiveOnAt (h : HasEquationAt n J M x) (hx : x ∈ M) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
      x.toAmbient := by
  obtain ⟨c, F, hc, hF, h1, h2⟩ := h
  refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he => (mem_simplexDirection _).2 (h1 e he),
    fun v hv => ?_⟩
  obtain ⟨e, he, hev, -⟩ := h2 0 v ((mem_simplexDirection _).1 hv)
  exact ⟨e, he, hev⟩

/-- With such an equation the set is submersed onto the box directions from a cut one on. -/
theorem isSubmersiveOnAt_cutProj (h : HasEquationAt n J M x) (hx : x ∈ M) {i : Fin d}
    (hi : Ici i ⊆ J) : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M)
      (cutProj r d l i) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨c, F, hc, hF, h1, h2⟩ := h
  refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF,
    fun e he => ⟨trivial, (mem_simplexDirection _).2 (h1 e he)⟩, fun w hw => ?_⟩
  obtain ⟨e, he, hev, het⟩ := h2 (fun j => open scoped Classical in
    if h : i ≤ j then w.1 ⟨j, h⟩ else 0) w.2 ((mem_simplexDirection _).1 hw.2)
  exact ⟨e, he, Prod.ext (funext fun j => (het j (hi j.2)).trans (dif_pos j.2)) hev⟩

/-- Equations depend on the part of the set near the point, and on the directions of the cuts. -/
theorem congr (h : HasEquationAt n J M x) (hMN : ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ N) (hJ : J' ⊆ J) :
    HasEquationAt n J' N x := by
  obtain ⟨c, F, hc, ⟨hFs, hFx, U, hU, hxU, hMU⟩, h1, h2⟩ := h
  rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at hMN
  obtain ⟨V, hVs, hV, hxV⟩ := _root_.eventually_nhds_iff.1 hMN
  refine ⟨c, F, hc, ⟨hFs, hFx, U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩, h1, fun t v hv => ?_⟩
  · rw [← inter_assoc, ← inter_assoc, ← hMU]
    ext e
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨⟨y, hy, rfl⟩, he⟩, heV⟩
    · exact ⟨⟨⟨y, (hVs _ heV y rfl).2 hy, rfl⟩, he⟩, heV⟩
    · exact ⟨⟨⟨y, (hVs _ heV y rfl).1 hy, rfl⟩, he⟩, heV⟩
  · obtain ⟨e, he, hev, het⟩ := h2 t v hv
    exact ⟨e, he, hev, fun j hj => het j (hJ hj)⟩

end HasEquationAt

end HigherBord

end
