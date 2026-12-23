/-
Homeomorphisms of labelled complexes become piecewise linear near a vertex.
-/
import Canon.Lemmas.DefectTQFT.Bord.BareEdges
import Canon.Lemmas.DefectTQFT.Bord.ConicalPL
import Canon.Lemmas.DefectTQFT.Bord.ConicalStar
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SphereIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SphereProduct
import Canon.Lemmas.DefectTQFT.Bord.Radial
import Canon.Lemmas.DefectTQFT.Bord.VertexSphere

/-!
# Homeomorphisms near a vertex

A homeomorphism of labelled complexes of dimension three that takes a vertex to a vertex becomes
piecewise linear at this vertex by an isotopy that keeps the labels: it becomes the cone on a
homeomorphism of the links, which are decorated spheres, and this one becomes piecewise linear.

## Main results

* `DefectTQFT.StratifiedComplex.exists_homeomorph_isConicalAt_of_rays`: cones near a vertex, that
  respect finitely many rays.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLAt_vertex`: piecewise linearity at a vertex.
-/

open Set Function DecompositionSpace EndProduct Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v v' : ℕ}

/-- A homeomorphism that takes a vertex to a vertex, and some of its rays to rays, becomes a cone
near the vertex and near these rays, up to the height `a`, when what is left between two cones is a
product. -/
theorem exists_homeomorph_isConicalAt_of_rays (g : P.Space ≃ₜ Q.Space)
    (hl : ∀ x, Q.labelAt (g x) = P.labelAt x) {x₀ : P.Space}
    (hx₀ : x₀.1 = Pi.single v 1) (hgx₀ : (g x₀).1 = Pi.single v' 1) {a R : I} (ha : 0 < a)
    (haR : a < R) (hR1 : R < 1) {B : Set (P.link v).Space} (hBc : IsClosed B)
    {φ₀ : (P.link v).Space → (Q.link v').Space}
    (hB : ∀ z ∈ B, (∀ t, g (rayPoint z t) = rayPoint (φ₀ z) t) ∧ IsConicalNear g v v' φ₀ z a)
    (hE : ∀ k : (P.link v).Space × Ioo (0 : ℝ) 2 → (Q.link v').Space × Ioc (0 : ℝ) 1,
      IsOpenEmbedding k → IsEndEmbedding (k ∘ inclusion) →
      (∀ q, (Q.link v').labelAt (k q).1 = (P.link v).labelAt q.1) → ∀ r ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ φ₀ '' B, ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
        (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) →
      ∃ Φ : (Q.link v').Space × I → (Q.link v').Space × Ioc (0 : ℝ) 1,
        IsProductAbove (k ∘ inclusion) univ Φ ∧
        (∀ q, (Q.link v').labelAt (Φ q).1 = (Q.link v').labelAt q.1) ∧
        ∀ x ∈ φ₀ '' B, ∀ᶠ y in 𝓝 x, ∀ t,
          (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t) :
    ∃ (T : Q.Space ≃ₜ Q.Space) (φ : (P.link v).Space ≃ₜ (Q.link v').Space) (s : ℝ), 0 < s ∧
      (∀ y : Q.Space, y.1 v' ≤ 1 - (R : ℝ) → T y = y) ∧ (∀ y, Q.labelAt (T y) = Q.labelAt y) ∧
      (∀ z, (Q.link v').labelAt (φ z) = (P.link v).labelAt z) ∧
      IsConicalAt (fun x => T (g x)) v v' s φ ∧ (∀ z ∈ B, ∀ᶠ z' in 𝓝 z, φ z' = φ₀ z') ∧
      (∀ z ∈ B, ∀ t ≤ a, IsConicalNear (fun x => T (g x)) v v' φ z t) ∧
      ∀ z ∈ B, ∀ t, a ≤ t → ∀ᶠ q in 𝓝 (φ₀ z, t), T (rayPoint q.1 q.2) = rayPoint q.1 q.2 := by
  have ha' : (0 : ℝ) < a := ha
  have haR' : (a : ℝ) < R := haR
  have hR1' : (R : ℝ) < 1 := hR1
  let b : I := ⟨(a + R) / 2, by linarith, by linarith⟩
  have hab : (a : ℝ) < b := left_lt_add_div_two.2 haR'
  have hbR : (b : ℝ) < R := add_div_two_lt_right.2 haR'
  obtain ⟨S, e, he, hSl, hS0, hSe, hSB, hSg⟩ := exists_squeeze g hx₀ hgx₀ hBc (ha'.trans hab)
    (hbR.trans hR1') (ha'.trans haR') fun z hz t ht => by
      rw [(hB z hz).1, rayPoint_apply_self]
      linarith
  have hS : ∀ z ∈ B, ∀ t, ∀ᶠ q in 𝓝 (z, t), S (rayPoint q.1 q.2) = rayPoint q.1 q.2 :=
    fun z hz t => by
      filter_upwards [(continuous_fst.tendsto (z, t)).eventually (hSB z hz)] with q hq
      exact hq _
  obtain ⟨T, φ, hT, hTl, hφl, hcon, hφ, hup⟩ := exists_homeomorph_isConicalAt (S.trans g)
    (fun x => (hl _).trans (hSl x)) hx₀ (by rwa [Homeomorph.trans_apply, hS0]) ha hab haR hR1 hSg
    (B := B) (φ₀ := φ₀) (fun z hz => ⟨fun t => by
      rw [Homeomorph.trans_apply, (hSB z hz).self_of_nhds, (hB z hz).1], by
      filter_upwards [(hB z hz).2, hS z hz a] with q h1 h2
      rw [Homeomorph.trans_apply, h2, h1]⟩) hE
  have hcon' : ∀ z (t : I), (t : ℝ) ≤ a → T (g (S (rayPoint z t))) = rayPoint (φ z) t := hcon
  refine ⟨T, φ, min a e, lt_min ha' he, hT, hTl, hφl, fun z t ht => ?_, hφ,
    fun z hz t ht => ?_, hup⟩
  · have h := hcon' z t (ht.trans (min_le_left _ _))
    rwa [hSe z t (ht.trans (min_le_right _ _))] at h
  · have h1 : ∀ᶠ q in 𝓝 (z, t), (q.2 : ℝ) ≤ a →
        T (g (rayPoint q.1 q.2)) = rayPoint (φ q.1) q.2 := by
      filter_upwards [hS z hz t] with q hq h
      have h' := hcon' q.1 q.2 h
      rwa [hq] at h'
    rcases ht.lt_or_eq with ht | rfl
    · filter_upwards [h1, (continuous_snd.tendsto (z, t)).eventually_lt_const ht] with q h2 h3
      exact h2 (le_of_lt h3)
    · have h2 : Tendsto (fun q : (P.link v).Space × I => (φ q.1, q.2)) (𝓝 (z, t))
          (𝓝 (φ₀ z, t)) := by
        rw [← (hφ z hz).self_of_nhds]
        exact (φ.continuous.prodMap continuous_id).tendsto (z, t)
      filter_upwards [h1, (hB z hz).2, h2.eventually (hup z hz t le_rfl),
        (continuous_fst.tendsto (z, t)).eventually (hφ z hz)] with q h3 h4 h5 h6
      rcases le_total (q.2 : ℝ) t with h | h
      · exact h3 h
      · rw [h4, ← h6]
        exact h5

/-- A homeomorphism that takes a vertex to a vertex takes some point of each ray to a point of a
ray. -/
theorem exists_apply_rayPoint_eq (h : P.Space ≃ₜ Q.Space) {x₀ : P.Space}
    (hx₀ : x₀.1 = Pi.single v 1) (hhx₀ : (h x₀).1 = Pi.single v' 1) (z : (P.link v).Space) :
    ∃ (t : I) (x : (Q.link v').Space) (s : I), (t ≠ 0 ∧ t ≠ 1) ∧ (s ≠ 0 ∧ s ≠ 1) ∧
      h (rayPoint z t) = rayPoint x s := by
  have h0 : rayPoint z 0 = x₀ := Subtype.ext <| by
    rw [hx₀]
    exact val_eq_single_of_apply_eq_one (by simp [rayPoint_apply_self])
  have hc : Continuous fun t : I => (h (rayPoint z t)).1 v' :=
    (continuous_apply v').comp <| continuous_subtype_val.comp <| h.continuous.comp <|
      continuous_rayPoint.comp (Continuous.prodMk_right z)
  have h1 : ∀ᶠ t : I in 𝓝 0, 0 < (h (rayPoint z t)).1 v' :=
    (hc.tendsto 0).eventually_const_lt (by simp [h0, hhx₀])
  have := nhdsGT_neBot_of_exists_gt (a := (0 : I)) ⟨1, zero_lt_one⟩
  obtain ⟨t, ht, ht0, ht1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' I))).exists
  obtain ⟨x, s, hs0, hs1, -, hx⟩ := exists_rayPoint_eq _ ht fun e => by
    have h2 : h (rayPoint z t) = h x₀ := Subtype.ext <| by
      rw [hhx₀]
      exact val_eq_single_of_apply_eq_one e
    rw [← h0, h.injective.eq_iff, rayPoint_eq_iff] at h2
    exact ht0.ne' h2.1
  exact ⟨t, x, s, ⟨ht0.ne', ht1.ne⟩, ⟨hs0, hs1⟩, hx.symm⟩

section Vertex

variable {D : DefectData.{u} 3} {P Q : StratifiedComplex D.Label 0}

/-- **Homeomorphisms near a vertex.**  An isotopy that keeps the labels makes a homeomorphism
piecewise linear at a vertex and along the halves at this vertex of the edges without walls, when it
is standard near the midpoints of these edges; it rests near the other halves. -/
theorem exists_isotopy_isPLAt_vertex (h : P.Space ≃ₜ Q.Space)
    (hl : ∀ x, Q.labelAt (h x) = P.labelAt x) {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1)
    (hhx₀ : (h x₀).1 = Pi.single v' 1) (hP : IsModelledAt D.adjacency P v)
    (hQ : IsModelledAt D.adjacency Q v')
    (hstd : ∀ z : (P.link v).Space, (P.link v).IsBareAt z →
      ∃ φ : (P.link v).Space → (Q.link v').Space, IsPLAt φ z ∧
        (∀ t, h (rayPoint z t) = rayPoint (φ z) t) ∧ IsConicalNear h v v' φ z half) :
    ∃ Φ : SupportedIsotopy Q.Space {y | 1 / 4 < y.1 v'},
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧
      Φ.slice 1 (h x₀) = h x₀ ∧ IsPLAt (fun x => Φ.slice 1 (h x)) x₀ ∧
      ∀ z : (P.link v).Space, (P.link v).IsBareAt z →
        (∀ t ≤ half, IsPLAt (fun x => Φ.slice 1 (h x)) (rayPoint z t)) ∧
        (∀ t, Φ.slice 1 (h (rayPoint z t)) = h (rayPoint z t)) ∧
        ∀ t, half ≤ t → ∀ᶠ y in 𝓝 (h (rayPoint z t)), Φ.slice 1 y = y := by
  have hh0 := half_ne_zero
  have hh1 := half_ne_one
  -- the map of the links near the points without walls
  have hne : (P.link v).Space → Nonempty (Q.link v').Space := fun z =>
    let ⟨_, x, _⟩ := exists_apply_rayPoint_eq h hx₀ hhx₀ z
    ⟨x⟩
  let φ₀ : (P.link v).Space → (Q.link v').Space := fun z =>
    @Classical.epsilon _ (hne z) fun x => h (rayPoint z half) = rayPoint x half
  have hφ₀ : ∀ z x, h (rayPoint z half) = rayPoint x half → φ₀ z = x := fun z x e => by
    have h1 := @Classical.epsilon_spec _ (fun x => h (rayPoint z half) = rayPoint x half) ⟨x, e⟩
    exact ((rayPoint_eq_iff.1 (h1.symm.trans e)).2.resolve_left hh0)
  have hB : ∀ z : (P.link v).Space, (P.link v).IsBareAt z → IsPLAt φ₀ z ∧
      (∀ t, h (rayPoint z t) = rayPoint (φ₀ z) t) ∧ IsConicalNear h v v' φ₀ z half := fun z hz => by
    obtain ⟨φ, h1, h2, h3⟩ := hstd z hz
    have h4 : ∀ᶠ z' in 𝓝 z, φ₀ z' = φ z' := by
      filter_upwards [((Continuous.prodMk_left half).tendsto z).eventually h3] with z' hz'
      exact hφ₀ _ _ hz'
    refine ⟨h1.congr_of_eventuallyEq ?_, fun t => by rw [h2, h4.self_of_nhds], ?_⟩
    · filter_upwards [h4] with z' hz'
      exact congrArg Subtype.val hz'
    · filter_upwards [h3, (continuous_fst.tendsto (z, half)).eventually h4] with q h5 h6
      rw [h5, ← h6]
  -- rays over points without walls correspond
  have hbare : ∀ z : (P.link v).Space, (P.link v).IsBareAt z → (Q.link v').IsBareAt (φ₀ z) :=
      fun z hz => by
    rw [← isBareAt_rayPoint_iff hh0 hh1, ← (hB z hz).2.1, isBareAt_apply_iff h hl]
    exact (isBareAt_rayPoint_iff hh0 hh1).2 hz
  have hbare' : ∀ x : (Q.link v').Space, (Q.link v').IsBareAt x →
      ∃ z : (P.link v).Space, (P.link v).IsBareAt z ∧ φ₀ z = x := fun x hx => by
    obtain ⟨t, z, s, ht, hs, he⟩ := exists_apply_rayPoint_eq h.symm hhx₀
      (by rwa [h.symm_apply_apply]) x
    have he' := (h.symm_apply_eq.1 he).symm
    have hz : (P.link v).IsBareAt z := by
      rw [← isBareAt_rayPoint_iff hs.1 hs.2, ← isBareAt_apply_iff h hl, he']
      exact (isBareAt_rayPoint_iff ht.1 ht.2).2 hx
    rw [(hB z hz).2.1, rayPoint_eq_iff] at he'
    exact ⟨z, hz, he'.2.resolve_left hs.1⟩
  obtain ⟨T, φ, s, hs, hT, hTl, hφl, hcon, hφ, hnear, hup⟩ :=
    exists_homeomorph_isConicalAt_of_rays h hl hx₀ hhx₀ (a := half)
    (R := ⟨3 / 4, by norm_num, by norm_num⟩) (unitInterval.pos_iff_ne_zero.2 hh0) (by
      show (1 / 2 : ℝ) < 3 / 4
      norm_num) (by
      show (3 / 4 : ℝ) < 1
      norm_num) (B := {z | (P.link v).IsBareAt z}) (finite_setOf_isBareAt _).isClosed (φ₀ := φ₀)
    (fun z hz => (hB z hz).2) fun k hk hj hkl r hr hs => by
      obtain ⟨Φ, h1, h2, h3⟩ := exists_isProductAbove_sphere (isDefectSphere_link_zero hQ)
        (isDefectSphere_link_zero hP) k hk hj hkl hr fun x hx => by
          obtain ⟨z, hz, rfl⟩ := hbare' x hx
          exact hs _ (mem_image_of_mem φ₀ hz)
      refine ⟨Φ, h1, h2, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact h3 _ (hbare z hz)
  have hφB : ∀ z : (P.link v).Space, (P.link v).IsBareAt z → φ z = φ₀ z ∧ IsPLAt φ z :=
      fun z hz => by
    refine ⟨(hφ z hz).self_of_nhds, (hB z hz).1.congr_of_eventuallyEq ?_⟩
    filter_upwards [hφ z hz] with z' hz'
    exact congrArg Subtype.val hz'
  have hR : {y : Q.Space | 1 - (3 / 4 : ℝ) < y.1 v'} = {y | 1 / 4 < y.1 v'} := by norm_num
  obtain ⟨Φ₁, hΦ₁l, hΦ₁⟩ := exists_isotopy_slice_one_eq (w := v') (R := 3 / 4) (by norm_num) T hT
    hTl (U := {y | 1 / 4 < y.1 v'}) fun y hy => hR.subset hy
  obtain ⟨H, hHl, hHrest, hHPL⟩ := exists_isotopy_isPLAt_sphere (isDefectSphere_link_zero hP)
    (isDefectSphere_link_zero hQ) φ hφl fun z hz => (hφB z hz).2
  have key := exists_isConicalAt_of_isotopy (h.trans T) hs hcon H hHl (R := 3 / 4) (by norm_num)
    (by norm_num)
  rw [hR] at key
  obtain ⟨Φ₂, s', hΦ₂l, hs', hcon₂, hfix⟩ := key
  have hΦ : ∀ y, (Φ₁.trans Φ₂).slice 1 y = Φ₂.slice 1 (T y) := fun y => by
    rw [SupportedIsotopy.trans_slice, hΦ₁]
  -- near the rays over points without walls the second isotopy rests
  have hfix' : ∀ z : (P.link v).Space, (P.link v).IsBareAt z → ∀ᶠ x in 𝓝 (φ₀ z), ∀ t,
      Φ₂.slice 1 (rayPoint x t) = rayPoint x t := fun z hz => by
    rw [← (hφB z hz).1]
    filter_upwards [hHrest z hz] with x hx
    exact hfix x hx
  have hcon' : ∀ z : (P.link v).Space, (P.link v).IsBareAt z → ∀ t ≤ half,
      IsConicalNear (fun x => (Φ₁.trans Φ₂).slice 1 (h x)) v v' φ z t := fun z hz t ht => by
    have h1 := φ.continuous.tendsto z
    rw [(hφB z hz).1] at h1
    filter_upwards [hnear z hz t ht, (h1.comp (continuous_fst.tendsto (z, t))).eventually
      (hfix' z hz)] with q h2 h3
    rw [hΦ, h2]
    exact h3 _
  -- the vertex stays
  have hfx₀ : (Φ₁.trans Φ₂).slice 1 (h x₀) = h x₀ := by
    have hray (z : (P.link v).Space) : rayPoint z 0 = x₀ := Subtype.ext <| by
      rw [hx₀]
      exact val_eq_single_of_apply_eq_one (by simp [rayPoint_apply_self])
    set y := (Φ₁.trans Φ₂).slice 1 (h x₀) with hy
    by_cases h1 : y.1 v' = 1
    · exact Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hhx₀.symm)
    rcases (y.2.1 v').eq_or_lt with h0 | h0
    · have h2 : y ∉ {y : Q.Space | 1 / 4 < y.1 v'} := fun h2 => by
        have h3 : 1 / 4 < y.1 v' := h2
        rw [← h0] at h3
        norm_num at h3
      exact ((Φ₁.trans Φ₂).slice 1).injective ((SupportedIsotopy.slice_of_notMem _ 1 h2).trans hy)
    · obtain ⟨x, -⟩ := exists_rayPoint_eq y h0 h1
      obtain ⟨-, z, -⟩ := exists_apply_rayPoint_eq h.symm hhx₀ (by rwa [h.symm_apply_apply]) x
      refine absurd ?_ h1
      have h2 : Φ₂.slice 1 (T (h (rayPoint z 0))) = _ := hcon₂ z 0 hs'.le
      rw [hy, hΦ, ← hray z, h2, rayPoint_apply_self]
      simp
  have hPLx₀ : IsPLAt (fun x => (Φ₁.trans Φ₂).slice 1 (h x)) x₀ := by
    have h1 : (fun x => (Φ₁.trans Φ₂).slice 1 (h x)) = fun x => Φ₂.slice 1 ((h.trans T) x) :=
      funext fun x => hΦ _
    have h2 := hfx₀
    rw [hΦ] at h2
    rw [h1]
    exact hcon₂.isPLAt hs' hHPL hx₀ (by rw [← hhx₀, ← h2, Homeomorph.trans_apply])
  refine ⟨Φ₁.trans Φ₂, fun t y => ?_, hfx₀, hPLx₀, fun z hz => ?_⟩
  · rw [SupportedIsotopy.trans_slice, hΦ₂l, hΦ₁l]
  · have hupt : ∀ t, half ≤ t → ∀ᶠ y in 𝓝 (h (rayPoint z t)), (Φ₁.trans Φ₂).slice 1 y = y :=
        fun t ht => by
      rw [(hB z hz).2.1]
      by_cases h1 : t = 1
      · have h2 : Continuous fun y : Q.Space => y.1 v' :=
          (continuous_apply v').comp continuous_subtype_val
        filter_upwards [(h2.tendsto _).eventually_lt_const (u := 1 / 4)
          (by norm_num [rayPoint_apply_self, h1])] with y hy
        exact SupportedIsotopy.slice_of_notMem _ _ fun h3 => hy.not_gt h3
      · rw [← map_rayPoint_nhds (fun h0 => hh0 (le_antisymm (h0 ▸ ht) unitInterval.nonneg')) h1,
          eventually_map]
        filter_upwards [hup z hz t ht, (continuous_fst.tendsto (φ₀ z, t)).eventually (hfix' z hz)]
          with q h2 h3
        rw [hΦ, h2, h3]
    refine ⟨fun t ht => ?_, fun t => ?_, hupt⟩
    · rcases eq_or_ne t 0 with rfl | h0
      · have h1 : rayPoint z 0 = x₀ := Subtype.ext <| by
          rw [hx₀]
          exact val_eq_single_of_apply_eq_one (by simp [rayPoint_apply_self])
        rwa [h1]
      · exact (hcon' z hz t ht).isPLAt (hφB z hz).2 h0 fun h1 => hh1
          (le_antisymm unitInterval.le_one' (h1 ▸ ht))
    · rcases le_total t half with ht | ht
      · have := (hcon' z hz t ht).self_of_nhds
        rw [(hφB z hz).1, ← (hB z hz).2.1] at this
        exact this
      · exact (hupt t ht).self_of_nhds

end Vertex

end DefectTQFT.StratifiedComplex
