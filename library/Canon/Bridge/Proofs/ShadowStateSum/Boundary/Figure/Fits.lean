import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Positive
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Extension

/-!
# Figures with the same cyclic orders

Two positive figures with the same incidences whose ends come in the same cyclic order around a
node are matched on this node by the cone of a map of its circle; if this holds at every node and
the figure is connected, a homeomorphism of spheres carries each band onto the band of the same
name, parameter to parameter.

Route: the sources identify such figures by their drawings; here nodes are coned and the
extension theorem of connected figures gives the sphere.

## Main results

* `Canon.ShadowRow.RibbonFigure.SameOrder`: the same cyclic order at a node;
* `Canon.ShadowRow.RibbonFigure.exists_fit`: the map of a node;
* `Canon.ShadowRow.RibbonFigure.exists_sphereHomeomorph_of_fits`: the map of spheres.
-/

open Set Metric Function
open scoped Real
open OnePoint

noncomputable section

namespace Canon.ShadowRow

/-- Between two increasing parametrisations of intervals there is an increasing transfer. -/
theorem exists_transfer {θ θ' : ℝ → ℝ} (hc : ContinuousOn θ (Icc (-1) 1))
    (hm : StrictMonoOn θ (Icc (-1) 1)) (hc' : ContinuousOn θ' (Icc (-1) 1))
    (hm' : StrictMonoOn θ' (Icc (-1) 1)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (θ (-1)) (θ 1)) ∧ StrictMonoOn f (Icc (θ (-1)) (θ 1)) ∧
      ∀ a ∈ Icc (-1 : ℝ) 1, f (θ a) = θ' a := by
  have him : Icc (θ (-1)) (θ 1) ⊆ θ '' Icc (-1) 1 := intermediate_value_Icc (by norm_num) hc
  refine ⟨θ' ∘ invFunOn θ (Icc (-1) 1), hc'.comp
    ((Jordan.continuousOn_invFunOn isCompact_Icc hc hm.injOn).mono him)
    fun t ht => invFunOn_mem (him ht), fun s hs t ht hst => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := him hs
    obtain ⟨a', ha', rfl⟩ := him ht
    simp only [comp_apply, hm.injOn.leftInvOn_invFunOn ha, hm.injOn.leftInvOn_invFunOn ha']
    exact hm' ha ha' ((hm.lt_iff_lt ha ha').1 hst)
  · simp only [comp_apply, hm.injOn.leftInvOn_invFunOn ha]

namespace RibbonFigure

variable {N B : Type*}

/-- The middle of an end segment in the chart of its node. -/
def endMid {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B) (p : B × Bool) : ℂ :=
  F.endPoint p.1 p.2 0

theorem endMid_mem {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B) (p : B × Bool) :
    F.endMid p ∈ sphere (0 : ℂ) 1 :=
  F.endPoint_mem p.1 p.2 ⟨by norm_num, by norm_num⟩

theorem endMid_inj {X : Type*} [TopologicalSpace X] {F : RibbonFigure X N B} {p q : B × Bool}
    (hn : F.ends p.1 p.2 = F.ends q.1 q.2) (h : F.endMid p = F.endMid q) : p = q := by
  obtain ⟨h1, h2, -⟩ :=
    endPoint_inj hn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
  exact Prod.ext h1 h2

/-- The ends at the node come in the same cyclic order in both figures. -/
def SameOrder (F G : RibbonFigure ℂ N B) (n : N) : Prop :=
  ∀ p q r : B × Bool, F.ends p.1 p.2 = n → F.ends q.1 q.2 = n → F.ends r.1 r.2 = n →
    (0 < turn (F.endMid p) (F.endMid q) (F.endMid r) ↔
      0 < turn (G.endMid p) (G.endMid q) (G.endMid r))

/-- An increasing angle along an end segment. -/
def IsEndLift (F : RibbonFigure ℂ N B) (p : B × Bool) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc (-1) 1) ∧ StrictMonoOn θ (Icc (-1) 1) ∧ θ 1 < θ (-1) + 2 * π ∧
    ∀ a ∈ Icc (-1 : ℝ) 1, circleMap 0 1 (θ a) = F.endPoint p.1 p.2 (endSign p.2 a)

/-- A map of the disc fitting the ends at the node in one figure to those in the other. -/
structure IsFit (F G : RibbonFigure ℂ N B) (n : N) (g : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn g (closedBall 0 1)
  injOn : InjOn g (closedBall 0 1)
  image : g '' closedBall 0 1 = closedBall 0 1
  apply_end : ∀ e b, F.ends e b = n → ∀ a ∈ Icc (-1 : ℝ) 1,
    g (F.endPoint e b a) = G.endPoint e b a
  turn_pos : ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
    0 < turn x y z → 0 < turn (g x) (g y) (g z)
  mapsTo_sphere : MapsTo g (sphere 0 1) (sphere 0 1)

variable {F G : RibbonFigure ℂ N B}

/-- The angles along two ends at one node, within one turn, the second after the first. -/
theorem exists_endLift_after (hF : F.Positive) {p₀ p : B × Bool} (hne : p ≠ p₀)
    (hn : F.ends p.1 p.2 = F.ends p₀.1 p₀.2) {θ₀ : ℝ → ℝ} (h₀ : F.IsEndLift p₀ θ₀) :
    ∃ θ, F.IsEndLift p θ ∧ θ₀ 1 < θ (-1) ∧ θ 1 < θ₀ (-1) + 2 * π := by
  obtain ⟨h₀c, h₀m, -, h₀e⟩ := h₀
  obtain ⟨θ, hθc, hθm, hθw, hθe⟩ := F.exists_endLift hF p.1 p.2
  set k := toIcoDiv Real.two_pi_pos (θ₀ (-1)) (θ (-1))
  set θ' : ℝ → ℝ := fun a => θ a - k • (2 * π)
  have hθ' : F.IsEndLift p θ' :=
    ⟨hθc.sub continuousOn_const, fun x hx y hy h => sub_lt_sub_right (hθm hx hy h) _,
      by simp only [θ']; linarith, fun a ha => by
        rw [← hθe a ha]; exact (periodic_circleMap 0 1).sub_zsmul_eq k⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hsep : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ a' ∈ Icc (-1 : ℝ) 1,
      circleMap 0 1 (θ' a) ≠ circleMap 0 1 (θ₀ a') := fun a ha a' ha' e => by
    rw [hθ'.2.2.2 a ha, h₀e a' ha'] at e
    obtain ⟨e1, e2, -⟩ := endPoint_inj hn (endSign_mem ha) (endSign_mem ha') e
    exact hne (Prod.ext e1 e2)
  have hstart : θ' (-1) ∈ Ico (θ₀ (-1)) (θ₀ (-1) + 2 * π) := by
    simp only [θ', k]
    rw [self_sub_toIcoDiv_zsmul]
    exact toIcoMod_mem_Ico _ _ _
  refine ⟨θ', hθ', lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hge => ?_⟩
  · obtain ⟨a, ha, he⟩ := intermediate_value_Icc (by norm_num) h₀c
      (⟨hstart.1, hle⟩ : θ' (-1) ∈ Icc (θ₀ (-1)) (θ₀ 1))
    exact hsep _ hm1 a ha (by rw [he])
  · obtain ⟨a, ha, he⟩ := intermediate_value_Icc (by norm_num) hθ'.1
      (⟨hstart.2.le, hge⟩ : θ₀ (-1) + 2 * π ∈ Icc (θ' (-1)) (θ' 1))
    refine hsep a ha _ hm1 ?_
    rw [he]
    exact periodic_circleMap 0 1 _

/-- **The map of a node.** Positive figures with the same ends and cyclic order at a node have a
fit there. -/
theorem exists_fit [Finite B] (hF : F.Positive) (hG : G.Positive) (he : G.ends = F.ends) {n : N}
    (hord : F.SameOrder G n) : ∃ g, F.IsFit G n g := by
  classical
  by_cases hne : ∃ p : B × Bool, F.ends p.1 p.2 = n
  swap
  · exact ⟨id, continuousOn_id, injOn_id _, image_id _, fun e b h => absurd ⟨(e, b), h⟩ hne,
      fun _ _ _ _ _ _ h => h, mapsTo_id _⟩
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨θ₀, h₀⟩ : ∃ θ, F.IsEndLift p₀ θ := F.exists_endLift hF p₀.1 p₀.2
  obtain ⟨θ₀', h₀'⟩ : ∃ θ, G.IsEndLift p₀ θ := G.exists_endLift hG p₀.1 p₀.2
  set Other : B × Bool → Prop := fun p => p ≠ p₀ ∧ F.ends p.1 p.2 = n
  have hex : ∀ p, ∃ θ, Other p → F.IsEndLift p θ ∧ θ₀ 1 < θ (-1) ∧ θ 1 < θ₀ (-1) + 2 * π := by
    intro p
    by_cases hp : Other p
    · obtain ⟨θ, hθ⟩ := exists_endLift_after hF hp.1 (hp.2.trans hp₀.symm) h₀
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨id, fun h => absurd h hp⟩
  have hex' : ∀ p, ∃ θ, Other p → G.IsEndLift p θ ∧ θ₀' 1 < θ (-1) ∧
      θ 1 < θ₀' (-1) + 2 * π := by
    intro p
    by_cases hp : Other p
    · obtain ⟨θ, hθ⟩ := exists_endLift_after hG hp.1 (by rw [he]; exact hp.2.trans hp₀.symm) h₀'
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose θ hθ using hex
  choose θ' hθ' using hex'
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨f₀, hf₀c, hf₀m, hf₀⟩ := exists_transfer h₀.1 h₀.2.1 h₀'.1 h₀'.2.1
  have hexf : ∀ p, ∃ f : ℝ → ℝ, Other p → ContinuousOn f (Icc (θ p (-1)) (θ p 1)) ∧
      StrictMonoOn f (Icc (θ p (-1)) (θ p 1)) ∧ ∀ a ∈ Icc (-1 : ℝ) 1, f (θ p a) = θ' p a := by
    intro p
    by_cases hp : Other p
    · obtain ⟨f, hf⟩ := exists_transfer (hθ p hp).1.1 (hθ p hp).1.2.1 (hθ' p hp).1.1
        (hθ' p hp).1.2.1
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose f hf using hexf
  have key : ∀ {H : RibbonFigure ℂ N B} {ψ₀ ψp ψq : ℝ → ℝ} {p q : B × Bool},
      H.ends p.1 p.2 = n → H.ends q.1 q.2 = n → p ≠ q → H.IsEndLift p₀ ψ₀ → H.IsEndLift p ψp →
      H.IsEndLift q ψq → ψ₀ 1 < ψp (-1) → ψp 1 < ψ₀ (-1) + 2 * π → ψ₀ 1 < ψq (-1) →
      ψq 1 < ψ₀ (-1) + 2 * π →
      (ψp 1 < ψq (-1) ∨ ψq 1 < ψp (-1)) ∧
        (0 < turn (H.endMid p₀) (H.endMid p) (H.endMid q) ↔ ψp 0 < ψq 0) := by
    intro H ψ₀ ψp ψq p q hp hq hpq h₀ hψp hψq a1 a2 b1 b2
    have hmid : ∀ {r : B × Bool} {ψ : ℝ → ℝ}, H.IsEndLift r ψ →
        H.endMid r = circleMap 0 1 (ψ 0) := fun {r ψ} h => by
      rw [h.2.2.2 0 h01, endSign_zero]; rfl
    refine ⟨?_, ?_⟩
    · by_contra hov
      push Not at hov
      have hp' := hψp.2.1 hm1 h1 (by norm_num)
      have hq' := hψq.2.1 hm1 h1 (by norm_num)
      obtain ⟨a, ha, hea⟩ := intermediate_value_Icc (by norm_num) hψp.1
        (⟨le_max_left _ _, max_le hp'.le hov.1⟩ :
          max (ψp (-1)) (ψq (-1)) ∈ Icc (ψp (-1)) (ψp 1))
      obtain ⟨a', ha', hea'⟩ := intermediate_value_Icc (by norm_num) hψq.1
        (⟨le_max_right _ _, max_le hov.2 hq'.le⟩ :
          max (ψp (-1)) (ψq (-1)) ∈ Icc (ψq (-1)) (ψq 1))
      have e : H.endPoint p.1 p.2 (endSign p.2 a) = H.endPoint q.1 q.2 (endSign q.2 a') := by
        rw [← hψp.2.2.2 a ha, ← hψq.2.2.2 a' ha', hea, hea']
      obtain ⟨e1, e2, -⟩ := endPoint_inj (hp.trans hq.symm) (endSign_mem ha) (endSign_mem ha') e
      exact hpq (Prod.ext e1 e2)
    · rw [hmid h₀, hmid hψp, hmid hψq, turn_circleMap_pos_iff]
      · have := h₀.2.1 h01 h1 zero_lt_one
        have := h₀.2.1 hm1 h01 (by norm_num)
        have := hψp.2.1 hm1 h01 (by norm_num)
        have := hψp.2.1 h01 h1 zero_lt_one
        constructor <;> linarith
      · have := h₀.2.1 h01 h1 zero_lt_one
        have := h₀.2.1 hm1 h01 (by norm_num)
        have := hψq.2.1 hm1 h01 (by norm_num)
        have := hψq.2.1 h01 h1 zero_lt_one
        constructor <;> linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset (B × Bool), ∀ p, p ∈ S ↔ Other p :=
    ⟨(Set.toFinite {p | Other p}).toFinset, fun p => Finite.mem_toFinset _⟩
  have hlt : ∀ p ∈ S, θ p (-1) < θ p 1 := fun p hp =>
    (hθ p ((hS p).1 hp)).1.2.1 hm1 h1 (by norm_num)
  obtain ⟨ψ, hψc, hψm, hψL, hψR, hψ⟩ := exists_strictMonoOn_arcs S (fun p => θ p (-1))
    (fun p => θ p 1) f (L := θ₀ 1) (R := θ₀ (-1) + 2 * π) (L' := θ₀' 1) (R' := θ₀' (-1) + 2 * π)
    h₀.2.2.1 h₀'.2.2.1 hlt (fun p hp => by
      have hp := (hS p).1 hp
      rw [(hf p hp).2.2 _ hm1, (hf p hp).2.2 _ h1]
      exact ⟨(hθ p hp).2.1, (hθ p hp).2.2, (hθ' p hp).2.1, (hθ' p hp).2.2⟩)
    (fun p hp => ⟨(hf p ((hS p).1 hp)).1, (hf p ((hS p).1 hp)).2.1⟩) (fun p hp q hq hpq => by
      have hp := (hS p).1 hp
      have hq := (hS q).1 hq
      obtain ⟨hd, ho⟩ := key hp.2 hq.2 hpq h₀ (hθ p hp).1 (hθ q hq).1 (hθ p hp).2.1
        (hθ p hp).2.2 (hθ q hq).2.1 (hθ q hq).2.2
      obtain ⟨hd', ho'⟩ := key (he ▸ hp.2) (he ▸ hq.2) hpq h₀' (hθ' p hp).1 (hθ' q hq).1
        (hθ' p hp).2.1 (hθ' p hp).2.2 (hθ' q hq).2.1 (hθ' q hq).2.2
      have hiff := (ho.symm.trans (hord p₀ p q hp₀ hp.2 hq.2)).trans ho'
      rw [(hf p hp).2.2 _ h1, (hf q hq).2.2 _ hm1, (hf p hp).2.2 _ hm1, (hf q hq).2.2 _ h1]
      have m1 := (hθ p hp).1.2.1
      have m2 := (hθ q hq).1.2.1
      have m3 := (hθ' p hp).1.2.1
      have m4 := (hθ' q hq).1.2.1
      have u1 := m1 hm1 h01 (by norm_num)
      have u2 := m1 h01 h1 zero_lt_one
      have u3 := m2 hm1 h01 (by norm_num)
      have u4 := m2 h01 h1 zero_lt_one
      have u5 := m3 hm1 h01 (by norm_num)
      have u6 := m3 h01 h1 zero_lt_one
      have u7 := m4 hm1 h01 (by norm_num)
      have u8 := m4 h01 h1 zero_lt_one
      rcases hd with hd | hd <;> rcases hd' with hd' | hd'
      · exact .inl ⟨hd, hd'⟩
      · exact absurd (hiff.1 (by linarith)) (by linarith)
      · exact absurd (hiff.2 (by linarith)) (by linarith)
      · exact .inr ⟨hd, hd'⟩)
  obtain ⟨φ, hφc, hφm, hφa, hφb⟩ := exists_strictMonoOn_glue (h₀.2.1 hm1 h1 (by norm_num)).le
    h₀.2.2.1.le hf₀c hψc hf₀m hψm (by rw [hf₀ 1 h1, hψL])
  have hc0 : θ₀ (-1) ≤ θ₀ 1 := (h₀.2.1 hm1 h1 (by norm_num)).le
  have hper : φ (θ₀ (-1) + 2 * π) = φ (θ₀ (-1)) + 2 * π := by
    rw [hφb ⟨h₀.2.2.1.le, le_rfl⟩, hψR, hφa ⟨le_rfl, hc0⟩, hf₀ _ hm1]
  obtain ⟨h, hhc, hhi, himg, hval, hturn⟩ := exists_circle_map hφc hφm hper
  set k := invFunOn h (sphere (0 : ℂ) 1)
  have hm : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz => himg ▸ mem_image_of_mem h hz
  have km : MapsTo k (sphere 0 1) (sphere 0 1) := fun z hz => invFunOn_mem (himg.symm ▸ hz :)
  have hkh : ∀ z ∈ sphere (0 : ℂ) 1, k (h z) = z := fun z hz => hhi.leftInvOn_invFunOn hz
  have hhk : ∀ z ∈ sphere (0 : ℂ) 1, h (k z) = z := fun z hz => invFunOn_eq (himg.symm ▸ hz :)
  refine ⟨Jordan.circleCone h, (Jordan.continuous_circleCone hhc hm).continuousOn,
    (LeftInverse.injective (Jordan.circleCone_circleCone hm hkh)).injOn,
    Subset.antisymm ?_ fun z hz => ?_, fun e b hn a ha => ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa [Jordan.norm_circleCone hm] using hz
  · exact ⟨Jordan.circleCone k z, by simpa [Jordan.norm_circleCone km] using hz,
      Jordan.circleCone_circleCone km hhk z⟩
  · rw [Jordan.circleCone_of_mem_sphere h (F.endPoint_mem e b ha)]
    have ha' := endSign_mem (b := b) ha
    by_cases hp : (e, b) = p₀
    · subst hp
      have e1 := h₀.2.2.2 _ ha'
      have e2 := h₀'.2.2.2 _ ha'
      simp only [endSign_endSign] at e1 e2
      have hmem : θ₀ (endSign b a) ∈ Icc (θ₀ (-1)) (θ₀ 1) :=
        ⟨h₀.2.1.monotoneOn hm1 ha' ha'.1, h₀.2.1.monotoneOn ha' h1 ha'.2⟩
      rw [← e1, ← e2, hval _ ⟨hmem.1, hmem.2.trans h₀.2.2.1.le⟩, hφa hmem, hf₀ _ ha']
    · have hO : Other (e, b) := ⟨hp, hn⟩
      have e1 := (hθ _ hO).1.2.2.2 _ ha'
      have e2 := (hθ' _ hO).1.2.2.2 _ ha'
      simp only [endSign_endSign] at e1 e2
      have hmem : θ (e, b) (endSign b a) ∈ Icc (θ (e, b) (-1)) (θ (e, b) 1) :=
        ⟨(hθ _ hO).1.2.1.monotoneOn hm1 ha' ha'.1, (hθ _ hO).1.2.1.monotoneOn ha' h1 ha'.2⟩
      have hmem' : θ (e, b) (endSign b a) ∈ Icc (θ₀ 1) (θ₀ (-1) + 2 * π) :=
        ⟨(hθ _ hO).2.1.le.trans hmem.1, hmem.2.trans (hθ _ hO).2.2.le⟩
      rw [← e1, ← e2, hval _ ⟨hc0.trans hmem'.1, hmem'.2⟩, hφb hmem',
        hψ _ ((hS _).2 hO) hmem, (hf _ hO).2.2 _ ha']
  · intro x hx y hy z hz hpos
    simp only [Jordan.circleCone_of_mem_sphere h, hx, hy, hz]
    exact hturn x hx y hy z hz hpos
  · intro z hz
    rw [Jordan.circleCone_of_mem_sphere h hz]
    exact hm hz

/-- A point of a node is a point of a band exactly when it is the point of an end. -/
theorem node_eq_band_iff {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B) {n : N}
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {e : B} {x : ℝ × ℝ} (hx : x ∈ bandDomain) :
    F.node n z = F.band e x ↔ ∃ b, x.1 = endTime b ∧ F.ends e b = n ∧ F.endPoint e b x.2 = z := by
  constructor
  · intro h
    obtain ⟨b, hb, hn⟩ := F.band_node e n x hx ⟨z, hz, h⟩
    refine ⟨b, hb, hn, endPoint_eq hz ?_⟩
    rw [hn, h, ← hb]
  · rintro ⟨b, hb, hn, rfl⟩
    rw [← hn, F.node_endPoint e b hx.2, ← hb]

/-- Fits at all nodes glue to an injection of the figure. -/
theorem exists_injOn_of_fits [Finite N] [Finite B] [Nonempty N] (he : G.ends = F.ends)
    {g : N → ℂ → ℂ} (hg : ∀ n, F.IsFit G n (g n)) :
    ∃ f : ℂ → ℂ, ContinuousOn f F.support ∧ InjOn f F.support ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, f (F.node n z) = G.node n (g n z)) ∧
      ∀ e, ∀ x ∈ bandDomain, f (F.band e x) = G.band e x := by
  let S := (Σ _ : N, closedBall (0 : ℂ) 1) ⊕ (Σ _ : B, bandDomain)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace bandDomain := isCompact_iff_compactSpace.1 isCompact_bandDomain
  have : Nonempty S :=
    ⟨.inl ⟨Classical.arbitrary N, ⟨0, mem_closedBall_self zero_le_one⟩⟩⟩
  set q : S → ℂ := Sum.elim (fun p => F.node p.1 (p.2 : ℂ)) fun p => F.band p.1 (p.2 : ℝ × ℝ)
  set q' : S → ℂ :=
    Sum.elim (fun p => G.node p.1 (g p.1 (p.2 : ℂ))) fun p => G.band p.1 (p.2 : ℝ × ℝ)
  have gm : ∀ n, MapsTo (g n) (closedBall 0 1) (closedBall 0 1) := fun n z hz =>
    (hg n).image ▸ mem_image_of_mem (g n) hz
  have hq : Continuous q := (continuous_sigma fun n => (F.continuousOn_node n).comp_continuous
    continuous_subtype_val fun z => z.2).sumElim (continuous_sigma fun e =>
      (F.continuousOn_band e).comp_continuous continuous_subtype_val fun x => x.2)
  have hq' : Continuous q' := (continuous_sigma fun n => ((G.continuousOn_node n).comp
    (hg n).continuousOn (gm n)).comp_continuous continuous_subtype_val fun z => z.2).sumElim
      (continuous_sigma fun e =>
        (G.continuousOn_band e).comp_continuous continuous_subtype_val fun x => x.2)
  have hmix : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ e, ∀ x ∈ bandDomain,
      (F.node n z = F.band e x ↔ G.node n (g n z) = G.band e x) := by
    intro n z hz e x hx
    rw [F.node_eq_band_iff hz hx, G.node_eq_band_iff (gm n hz) hx, he]
    refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun hn => ?_
    rw [← (hg n).apply_end e b hn _ hx.2]
    exact ((hg n).injOn.eq_iff
      (sphere_subset_closedBall (F.endPoint_mem e b hx.2)) hz).symm
  have key : ∀ a b : S, q a = q b ↔ q' a = q' b := by
    rintro (⟨n, z, hz⟩ | ⟨e, x, hx⟩) (⟨m, w, hw⟩ | ⟨f, y, hy⟩)
    · simp only [q, q', Sum.elim_inl]
      by_cases hnm : n = m
      · subst hnm
        rw [(F.injOn_node n).eq_iff hz hw, (G.injOn_node n).eq_iff (gm n hz) (gm n hw),
          (hg n).injOn.eq_iff hz hw]
      · constructor <;> intro e
        · exact absurd ⟨w, hw, e.symm⟩ (disjoint_left.1 (F.disjoint_node hnm) ⟨z, hz, rfl⟩)
        · exact absurd ⟨_, gm m hw, e.symm⟩
            (disjoint_left.1 (G.disjoint_node hnm) ⟨_, gm n hz, rfl⟩)
    · exact hmix n z hz f y hy
    · exact eq_comm.trans ((hmix m w hw e x hx).trans eq_comm)
    · simp only [q, q', Sum.elim_inr]
      by_cases hef : e = f
      · subst hef
        rw [(F.injOn_band e).eq_iff hx hy, (G.injOn_band e).eq_iff hx hy]
      · constructor <;> intro h
        · exact absurd ⟨y, hy, h.symm⟩ (disjoint_left.1 (F.disjoint_band hef) ⟨x, hx, rfl⟩)
        · exact absurd ⟨y, hy, h.symm⟩ (disjoint_left.1 (G.disjoint_band hef) ⟨x, hx, rfl⟩)
  obtain ⟨f, hfc, hfi, hf⟩ := exists_factor hq hq' key
  have hsupp : F.support ⊆ range q := by
    rintro x (hx | hx) <;> obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    · exact ⟨.inl ⟨i, ⟨y, hy⟩⟩, rfl⟩
    · exact ⟨.inr ⟨i, ⟨y, hy⟩⟩, rfl⟩
  exact ⟨f, hfc.mono hsupp, hfi.mono hsupp, fun n z hz => hf (.inl ⟨n, ⟨z, hz⟩⟩),
    fun e x hx => hf (.inr ⟨e, ⟨x, hx⟩⟩)⟩

/-- **The map of spheres.** Fits at all nodes of a connected figure extend to the sphere, carrying
each band parameter to parameter. -/
theorem exists_sphereHomeomorph_of_fits [Finite N] [Finite B] (hF : F.Connected) (n₀ : N)
    (he : G.ends = F.ends) {g : N → ℂ → ℂ} (hg : ∀ n, F.IsFit G n (g n)) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, H (F.node n z) = (G.node n (g n z) : OnePoint ℂ)) ∧
      ∀ e, ∀ x ∈ bandDomain, H (F.band e x) = (G.band e x : OnePoint ℂ) := by
  have : Nonempty N := ⟨n₀⟩
  obtain ⟨f, hc, hi, hn, hb⟩ := exists_injOn_of_fits he hg
  obtain ⟨H, hH⟩ := F.exists_sphereHomeomorph_of_injOn hF n₀ hc hi
  exact ⟨H, fun n z hz => by rw [hH _ (F.node_mem_support hz), hn n z hz],
    fun e x hx => by rw [hH _ (F.band_mem_support hx), hb e x hx]⟩

end RibbonFigure

end Canon.ShadowRow

end
