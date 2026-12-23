import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.FlipLift

/-!
# The cyclic order of the cusps is forced by the lifted triangulation

The cyclic order of the Farey set of a surface is no free datum beside the universal cover and
the lifted faces of an ideal triangulation: the corners of the lifted faces determine it.

A map of the cusps of a lifted triangulation to a cyclically ordered set which sends the three
cusps of every corner to three points in counterclockwise order preserves the cyclic order
(`FareySet.IdealTriangulation.IsLabelling.sbtw_map_of_forall_isCorner`).  Two lifts of one ideal
triangulation of a surface through one covering, with the cusps named by two cyclically ordered
sets, have the same corners, so that the renaming of the cusps preserves and reflects the cyclic
order (`FareySet.IdealTriangulation.sbtw_map_iff_of_hasFaceLifts`).

## Main statements

* `FareySet.IdealTriangulation.IsLabelling.sbtw_map_of_forall_isCorner`
* `FareySet.IdealTriangulation.isCorner_map_of_hasFaceLifts`
* `FareySet.IdealTriangulation.sbtw_map_iff_of_hasFaceLifts`
-/

namespace FareySet

namespace IdealTriangulation

variable {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {ι : Type*}
  {C' : Type*} [CircularOrder C'] {label : Sym2 C → Option ι}

namespace IsLabelling

/-! ### Maps that send corners to counterclockwise triples -/

/-- A map of the cusps which sends the three cusps of every corner to three points in
counterclockwise order sends a cusp between the ends of a directed edge to a point between
their images. -/
theorem sbtw_map_of_isCorner_beyond (hT : IsLabelling G label) {h : C → C'}
    (hh : ∀ a b c, IsCorner label a b c → sbtw (h a) (h b) (h c)) (v x z : C)
    (he : (label s(v, x)).isSome) (hz : sbtw v z x) : sbtw (h v) (h z) (h x) := by
  induction hN : depth label v x z using Nat.strong_induction_on generalizing v x z with
  | _ N ih =>
    obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond he hz
    have h0' : sbtw (h v) (h w) (h x) := (hh x v w hw).cyclic_left
    rcases sbtw_or_eq_or_sbtw_of_sbtw w hz with hzw | rfl | hzw
    · exact sbtw_of_sbtw_left h0'
        (ih _ (hN ▸ hT.depth_lt_left hw hzw) v w z hw.2.2.1 hzw rfl)
    · exact h0'
    · exact sbtw_of_sbtw_right h0'
        (ih _ (hN ▸ hT.depth_lt_right hw hzw) w x z hw.2.2.2 hzw rfl)

/-- A map of the cusps which sends the three cusps of every corner to three points in
counterclockwise order preserves the order of two cusps between the ends of a directed edge. -/
theorem sbtw_map_map_of_isCorner_beyond (hT : IsLabelling G label) {h : C → C'}
    (hh : ∀ a b c, IsCorner label a b c → sbtw (h a) (h b) (h c)) (v x a b : C)
    (he : (label s(v, x)).isSome) (ha : sbtw v a b) (hb : sbtw v b x) :
    sbtw (h v) (h a) (h b) := by
  induction hN : depth label v x a using Nat.strong_induction_on generalizing v x a b with
  | _ N ih =>
    obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond he hb
    have h0 : sbtw v w x := hw.1.cyclic_left
    have h0' : sbtw (h v) (h w) (h x) := (hh x v w hw).cyclic_left
    rcases arc_position h0 ha hb with ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact ih _ (hN ▸ hT.depth_lt_left hw h1) v w a b hw.2.2.1 ha h2 rfl
    · exact hT.sbtw_map_of_isCorner_beyond hh v b a hw.2.2.1 h1
    · exact sbtw_of_sbtw_of_sbtw h0' (hT.sbtw_map_of_isCorner_beyond hh v w a hw.2.2.1 h1)
        (hT.sbtw_map_of_isCorner_beyond hh w x b hw.2.2.2 h2)
    · exact sbtw_mid_of_sbtw_right h0' (hT.sbtw_map_of_isCorner_beyond hh a x b hw.2.2.2 h2)
    · have h3 : sbtw w a x := sbtw_of_sbtw_left h2 h1
      exact sbtw_of_sbtw_right_right h0'
        (ih _ (hN ▸ hT.depth_lt_right hw h3) w x a b hw.2.2.2 h1 h2 rfl)
        (hT.sbtw_map_of_isCorner_beyond hh w x b hw.2.2.2 h2)

/-- **The corners determine the cyclic order.**  A map of the cusps of a lifted triangulation to
a cyclically ordered set which sends the three cusps of every corner to three points in
counterclockwise order preserves the cyclic order. -/
theorem sbtw_map_of_forall_isCorner (hT : IsLabelling G label) {h : C → C'}
    (hh : ∀ a b c, IsCorner label a b c → sbtw (h a) (h b) (h c)) {a b c : C}
    (habc : sbtw a b c) : sbtw (h a) (h b) (h c) := by
  obtain ⟨v, x, y, hc⟩ := hT.exists_isCorner
  have he : (label s(v, x)).isSome := hc.2.1
  have he' : (label s(x, v)).isSome := by rw [Sym2.eq_swap]; exact he
  have hvx' : h v ≠ h x := by
    intro e
    have h1 := hh v x y hc
    rw [e] at h1
    exact sbtw_irrefl_left h1
  exact sbtw_map_of_arcs (hT.ne he) hvx'
    (fun z hz => hT.sbtw_map_of_isCorner_beyond hh v x z he hz)
    (fun z hz => hT.sbtw_map_of_isCorner_beyond hh x v z he' hz)
    (fun a b ha hb => hT.sbtw_map_map_of_isCorner_beyond hh v x a b he ha hb)
    (fun a b ha hb => hT.sbtw_map_map_of_isCorner_beyond hh x v a b he' ha hb) habc

/-- A map of the cusps of a lifted triangulation to a cyclically ordered set which sends the
three cusps of every corner to three points in counterclockwise order preserves and reflects the
cyclic order. -/
theorem sbtw_map_iff_of_forall_isCorner (hT : IsLabelling G label) {h : C → C'}
    (hh : ∀ a b c, IsCorner label a b c → sbtw (h a) (h b) (h c)) {a b c : C} :
    sbtw (h a) (h b) (h c) ↔ sbtw a b c := by
  refine ⟨fun hs => ?_, fun hs => hT.sbtw_map_of_forall_isCorner hh hs⟩
  have hab : a ≠ b := by
    rintro rfl
    exact sbtw_irrefl_left hs
  have hbc : b ≠ c := by
    rintro rfl
    exact sbtw_irrefl_right hs
  have hac : a ≠ c := by
    rintro rfl
    exact sbtw_irrefl_left_right hs
  rcases sbtw_or_sbtw hab hac hbc with h1 | h1
  · exact h1
  · exact absurd (hT.sbtw_map_of_forall_isCorner hh h1) (sbtw_asymm hs.cyclic_left)

end IsLabelling

/-! ### The cyclic order and the universal cover -/

section Cover

open Filter Topology Surface

variable {G : Type*} [Group G] {C : Type*} [CircularOrder C] [MulAction G C] {C' : Type*}
  [CircularOrder C'] [MulAction G C'] [IsFareyAction G C'] {ι : Type*} {S E : Type*}
  [TopologicalSpace S] [TopologicalSpace E] [MulAction G E] {p : E → S} {cusp : C → Filter E}
  {cusp' : C' → Filter E} {φ : C → C'} {label : Sym2 C → Option ι}
  {label' : Sym2 C' → Option ι} {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3} {π' : C' × C' × C' → Fin n × Fin 3}

omit [MulAction G C] in
/-- Let `label` and `label'` be lifts of the same ideal triangulation `T₀` of `S` through the
same covering `p`, with cusps indexed by two cyclically ordered sets `C` and `C'`, and let `φ`
send every point of `C` to the point of `C'` which indexes the same cusp.  Then `φ` sends the
corners of `label` to corners of `label'`: both are the triples of cusps into which the lifts of
the faces of `T₀` run, in the order of the vertices of the faces. -/
theorem isCorner_map_of_hasFaceLifts (hp : IsQuotientCoveringMap p G)
    (hdis' : ∀ c d : C', c ≠ d → Disjoint (cusp' c) (cusp' d))
    (hsmul' : ∀ (g : G) (c : C'), map (fun e : E => g • e) (cusp' c) = cusp' (g • c))
    (hφ : ∀ c : C, cusp' (φ c) = cusp c)
    (hlabel' : ∀ (g : G) (s : Sym2 C'), label' (Sym2.map (fun x => g • x) s) = label' s)
    (hsurj' : ∀ c : Fin n × Fin 3, ∃ v x y : C', IsCorner label' v x y ∧ π' (v, x, y) = c)
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp' label' T₀ π') {v x y : C}
    (h : IsCorner label v x y) : IsCorner label' (φ v) (φ x) (φ y) := by
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL v x y h
  obtain ⟨v', x', y', h', hπc⟩ := hsurj' (π (v, x, y))
  obtain ⟨L', hL'c, hL'p, hL'v, hL'x, hL'y⟩ := hL' v' x' y' h'
  rw [hπc] at hL'p hL'v hL'x hL'y
  generalize π (v, x, y) = c at hLp hLv hLx hLy hL'p hL'v hL'x hL'y
  have hpt : ∀ z, p (L z) = p (L' z) := fun z => by rw [hLp, hL'p]
  have := neBot_comap_coord c.2
  obtain ⟨z₀⟩ : Nonempty idealTriangle :=
    (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) c.2) (𝓝 (1 : ℝ))).nonempty_of_neBot
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hpt z₀)
  have hcs := hp.toContinuousConstSMul
  have key : L = fun z => g • L' z :=
    hp.isCoveringMap.eq_of_comp_eq hLc (hL'c.const_smul g)
      (funext fun z => by simp only [Function.comp_apply, hp.map_smul, hpt z]) z₀ hg.symm
  have hend : ∀ {j : Fin 3} {c : C} {c' : C'},
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (cusp c) →
      Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (cusp' c') →
      φ c = g • c' := by
    intro j c c' h1 h2
    have := neBot_comap_coord j
    by_contra hne
    have h3 : Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1))
        (cusp' (g • c')) := by
      rw [key, ← hsmul']
      exact tendsto_map.comp h2
    rw [← hφ] at h1
    exact h1.not_tendsto (hdis' _ _ hne) h3
  rw [hend hLv hL'v, hend hLx hL'x, hend hLy hL'y]
  exact isCorner_smul hlabel' g h'

/-- **The cyclic order of the cusps is forced by the universal cover and the triangulation.**
Let `label` and `label'` be lifts of the same ideal triangulation `T₀` of `S` through the same
covering `p`, with cusps indexed by two cyclically ordered sets `C` and `C'`, and let `φ` send
every point of `C` to the point of `C'` which indexes the same cusp.  Then `φ` preserves and
reflects the cyclic order. -/
theorem sbtw_map_iff_of_hasFaceLifts (hp : IsQuotientCoveringMap p G)
    (hdis' : ∀ c d : C', c ≠ d → Disjoint (cusp' c) (cusp' d))
    (hsmul' : ∀ (g : G) (c : C'), map (fun e : E => g • e) (cusp' c) = cusp' (g • c))
    (hφ : ∀ c : C, cusp' (φ c) = cusp c) (hT : IsLabelling G label)
    (hlabel' : ∀ (g : G) (s : Sym2 C'), label' (Sym2.map (fun x => g • x) s) = label' s)
    (hsurj' : ∀ c : Fin n × Fin 3, ∃ v x y : C', IsCorner label' v x y ∧ π' (v, x, y) = c)
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp' label' T₀ π')
    {a b c : C} : sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c :=
  hT.sbtw_map_iff_of_forall_isCorner fun _ _ _ h =>
    (isCorner_map_of_hasFaceLifts hp hdis' hsmul' hφ hlabel' hsurj' hL hL' h).1

end Cover

end IdealTriangulation

end FareySet
