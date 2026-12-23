import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueNodes
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop

/-!
# A loop along a rectangle round a marked point

In a disc round a marked point, a small loop along the rim of a rectangle round the centre is made
of straight runs, and all vertices and points of the graph near it are known.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.isRun_rim`: the sides of the loop.
* `BordismPresentation.StringNets.IsCrossLoop.isRun_radius`: the edge from the marked point.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h g : ℂ → S} {τ r : ℝ} {y : Center C} {A : C}
  {G L : GraphData C S} {α β : ℝ}

/-- The chart of a rectangle maps combinations to combinations. -/
theorem boxMap_combination (a₁ a₂ b₁ b₂ t : ℝ) (p q : ℂ) :
    boxMap a₁ a₂ b₁ b₂ (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) =
      ((1 - t : ℝ) : ℂ) * boxMap a₁ a₂ b₁ b₂ p + (t : ℂ) * boxMap a₁ a₂ b₁ b₂ q := by
  simp only [boxMap_apply]
  apply Complex.ext <;> simp <;> ring

/-- The chart of a rectangle round the centre keeps the centre. -/
theorem boxMap_squareCentre (α β : ℝ) :
    boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) squareCentre = squareCentre := by
  rw [boxMap_apply]
  apply Complex.ext <;> simp <;> ring

/-- Two discs have the same centre if a small copy of one is a rectangle round the centre of the
other. -/
theorem apply_squareCentre_eq
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β)) :
    h squareCentre = g squareCentre := by
  have := congrFun hg squareCentre
  rw [Function.comp_apply (f := g), boxMap_squareCentre] at this
  simpa only [Function.comp_apply, AffineMap.homothety_apply_same] using this

/-- The middle of the upper side of a rectangle round the centre. -/
theorem boxMap_rim_top (α β : ℝ) :
    boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim (5 / 8)) = ⟨1 / 2, 1 / 2 + β⟩ := by
  rw [(rim_quarters _).2.2.1 (by norm_num) (by norm_num), boxMap_apply]
  apply Complex.ext <;> simp
  ring

/-- **The sides of the loop.** -/
theorem IsCrossLoop.isRun_rim (hL : IsCrossLoop h τ r y A G L) {a₁ a₂ b₁ b₂ : ℝ}
    (hg : shrunkDisc h r = g ∘ boxMap a₁ a₂ b₁ b₂) (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hno : ∀ q ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), q ∉ Ioo a b) (hτ' : b ≤ τ ∨ τ ≤ a) {p q : ℂ}
    (hp : boxMap a₁ a₂ b₁ b₂ (rim a) = p) (hq : boxMap a₁ a₂ b₁ b₂ (rim b) = q) :
    IsRun L g p q A := by
  obtain ⟨_, v, _, l, _, -, -, -, -, hhe, hon, he, -⟩ := hL.exists_loop
  have hA : L.colour l = A := by
    have := congrArg (fun x => x[1]?) he
    simp only [GraphData.ends, hhe] at this
    simpa using this
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ 0 ≤ a + m - τ ∧ b + m - τ ≤ 1 := by
    rcases hτ' with h' | h'
    · exact ⟨1, .inr rfl, by push_cast; linarith [hτ.2], by push_cast; linarith⟩
    · exact ⟨0, .inl rfl, by push_cast; linarith, by push_cast; linarith [hτ.1]⟩
  intro s u hs hsu hu
  have hI : ∀ t ∈ Icc s u, (1 - t) * a + t * b ∈ Ioo a b := fun t ht =>
    ⟨by nlinarith [hs.trans_le ht.1], by nlinarith [ht.2.trans_lt hu]⟩
  refine ⟨l, fun t => (1 - t) * a + t * b + m - τ, hA, fun t _ t' _ htt' => ?_, by fun_prop,
    fun t ht => ?_, fun t ht => ?_⟩
  · dsimp only
    nlinarith
  · have := hI t ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have h' := hI t ht
    rw [(hon _ ⟨by linarith [h'.1], by linarith [h'.2]⟩).2, hg, Function.comp_apply,
      show τ + ((1 - t) * a + t * b + m - τ) = (1 - t) * a + t * b + m by ring,
      Int.fract_add_intCast,
      Int.fract_eq_self.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩,
      rim_combination hab.le hno ⟨hs.le.trans ht.1, ht.2.trans hu.le⟩, ← hp, ← hq,
      ← boxMap_combination]
    simp [Complex.real_smul]

/-- **The loop round a rectangle**, from the middle of the upper side. -/
theorem IsCrossLoop.isRun_sides (hL : IsCrossLoop h (5 / 8) r y A G L)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β)) :
    IsRun L g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2 - α, 1 / 2 + β⟩ A ∧
      IsRun L g ⟨1 / 2 - α, 1 / 2 + β⟩ ⟨1 / 2 - α, 1 / 2 - β⟩ A ∧
      IsRun L g ⟨1 / 2 - α, 1 / 2 - β⟩ ⟨1 / 2 + α, 1 / 2 - β⟩ A ∧
      IsRun L g ⟨1 / 2 + α, 1 / 2 - β⟩ ⟨1 / 2 + α, 1 / 2 + β⟩ A ∧
      IsRun L g ⟨1 / 2 + α, 1 / 2 + β⟩ ⟨1 / 2, 1 / 2 + β⟩ A := by
  have hτ : (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hno : ∀ {a b : ℝ}, (b ≤ 1 / 4 ∨ 1 / 4 ≤ a) → (b ≤ 1 / 2 ∨ 1 / 2 ≤ a) →
      (b ≤ 3 / 4 ∨ 3 / 4 ≤ a) → ∀ q ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), q ∉ Ioo a b := by
    rintro a b h₁ h₂ h₃ q (rfl | rfl | rfl) ⟨h₄, h₅⟩
    exacts [h₁.elim h₅.not_ge h₄.not_ge, h₂.elim h₅.not_ge h₄.not_ge,
      h₃.elim h₅.not_ge h₄.not_ge]
  have h0 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim 0) =
      ⟨1 / 2 - α, 1 / 2 - β⟩ := by
    rw [(rim_quarters _).1 (by norm_num), boxMap_apply]
    apply Complex.ext <;> simp
  have h1 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim (1 / 4)) =
      ⟨1 / 2 + α, 1 / 2 - β⟩ := by
    rw [(rim_quarters _).1 le_rfl, boxMap_apply]
    apply Complex.ext <;> simp
  have h2 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim (1 / 2)) =
      ⟨1 / 2 + α, 1 / 2 + β⟩ := by
    rw [(rim_quarters _).2.1 (by norm_num) le_rfl, boxMap_apply]
    apply Complex.ext <;> norm_num
  have h3 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim (3 / 4)) =
      ⟨1 / 2 - α, 1 / 2 + β⟩ := by
    rw [(rim_quarters _).2.2.1 (by norm_num) le_rfl, boxMap_apply]
    apply Complex.ext <;> norm_num
  have h4 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim 1) =
      ⟨1 / 2 - α, 1 / 2 - β⟩ := by
    rw [(rim_quarters _).2.2.2 (by norm_num), boxMap_apply]
    apply Complex.ext <;> norm_num
  refine ⟨hL.isRun_rim hg hτ (by norm_num) (by norm_num) (by norm_num) (hno ?_ ?_ ?_)
    (.inr le_rfl) (boxMap_rim_top α β) h3, hL.isRun_rim hg hτ (by norm_num) (by norm_num) le_rfl
    (hno ?_ ?_ ?_) (.inr (by norm_num)) h3 h4, hL.isRun_rim hg hτ le_rfl (by norm_num)
    (by norm_num) (hno ?_ ?_ ?_) (.inl (by norm_num)) h0 h1, hL.isRun_rim hg hτ (by norm_num)
    (by norm_num) (by norm_num) (hno ?_ ?_ ?_) (.inl (by norm_num)) h1 h2,
    hL.isRun_rim hg hτ (by norm_num) (by norm_num) (by norm_num) (hno ?_ ?_ ?_) (.inl le_rfl) h2
      (boxMap_rim_top α β)⟩ <;> norm_num

/-- **The edge from the marked point runs to the loop.** -/
theorem IsCrossLoop.isRun_radius (hL : IsCrossLoop h τ r y A G L) {a₁ a₂ b₁ b₂ : ℝ}
    (hg : shrunkDisc h r = g ∘ boxMap a₁ a₂ b₁ b₂) {p q : ℂ}
    (hp : boxMap a₁ a₂ b₁ b₂ squareCentre = p) (hq : boxMap a₁ a₂ b₁ b₂ (rim τ) = q) :
    IsRun L g p q y.1 := by
  obtain ⟨_, v, e, _, _, -, -, -, -, hhe, hon, he, -⟩ := hL.exists_loop
  have hA : L.colour e = y.1 := by
    have := congrArg (fun x => x[0]?) he
    simp only [GraphData.ends, hhe] at this
    simpa using this
  intro s u hs _ hu
  refine ⟨e, id, hA, strictMonoOn_id, continuousOn_id, fun t ht =>
    ⟨hs.le.trans ht.1, ht.2.trans hu.le⟩, fun t ht => ?_⟩
  rw [id, (hon t ⟨hs.le.trans ht.1, ht.2.trans hu.le⟩).1, hg, Function.comp_apply, ← hp, ← hq,
    ← boxMap_combination, AffineMap.lineMap_apply_module]
  simp [Complex.real_smul]

/-- The rim of the rectangle with the half-widths `α` and `β` round the centre of the square. -/
def boxRim (α β : ℝ) : Set ℂ :=
  {w | |w.re - 1 / 2| = α ∧ |w.im - 1 / 2| ≤ β ∨ |w.im - 1 / 2| = β ∧ |w.re - 1 / 2| ≤ α}

/-- The chart of the rectangle maps the rim of the square to its rim. -/
theorem boxMap_rim_mem_boxRim (hα : 0 ≤ α) (hβ : 0 ≤ β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim t) ∈ boxRim α β := by
  have key : ∀ {γ x : ℝ}, 0 ≤ γ → x ∈ Icc (0 : ℝ) 1 →
      |1 / 2 - γ + (1 / 2 + γ - (1 / 2 - γ)) * x - 1 / 2| ≤ γ := fun {γ x} hγ hx =>
    abs_le.2 ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have h0 : ∀ {γ : ℝ}, 0 ≤ γ → |1 / 2 - γ + (1 / 2 + γ - (1 / 2 - γ)) * 0 - 1 / 2| = γ :=
    fun {γ} hγ => by rw [show 1 / 2 - γ + (1 / 2 + γ - (1 / 2 - γ)) * 0 - 1 / 2 = -γ by ring,
      abs_neg, abs_of_nonneg hγ]
  have h1 : ∀ {γ : ℝ}, 0 ≤ γ → |1 / 2 - γ + (1 / 2 + γ - (1 / 2 - γ)) * 1 - 1 / 2| = γ :=
    fun {γ} hγ => by rw [show 1 / 2 - γ + (1 / 2 + γ - (1 / 2 - γ)) * 1 - 1 / 2 = γ by ring,
      abs_of_nonneg hγ]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := rim_quarters t
  rw [boxMap_apply]
  rcases le_total t (1 / 4) with h | h
  · rw [f₁ h]
    exact .inr ⟨h0 hβ, key hα ⟨by linarith [ht.1], by linarith⟩⟩
  rcases le_total t (1 / 2) with h' | h'
  · rw [f₂ h h']
    exact .inl ⟨h1 hα, key hβ ⟨by linarith, by linarith⟩⟩
  rcases le_total t (3 / 4) with h'' | h''
  · rw [f₃ h' h'']
    exact .inr ⟨h1 hβ, key hα ⟨by linarith, by linarith⟩⟩
  · rw [f₄ h'']
    exact .inl ⟨h0 hα, key hβ ⟨by linarith [ht.2], by linarith⟩⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **The points of a graph with a loop** in the disc: those of the edge from the marked point, of
the loop and of the graph without it. -/
theorem IsCrossLoop.mem_support {G L : ColouredGraph C σ U}
    (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) (1 / 2)) {w : ℂ} (hw : w ∈ unitSquare)
    (hs : g w ∈ L.support) :
    (w.re = 1 / 2 ∧ 1 / 2 ≤ w.im) ∨ w ∈ boxRim α β ∨ g w ∈ G.support := by
  have himg := image_boxMap (a₁ := 1 / 2 - α) (a₂ := 1 / 2 + α) (b₁ := 1 / 2 - β)
    (b₂ := 1 / 2 + β) (by linarith [hα.1]) (by linarith [hβ.1])
  have hP := isPiece_box (a₁ := 1 / 2 - α) (a₂ := 1 / 2 + α) (b₁ := 1 / 2 - β) (b₂ := 1 / 2 + β)
    (by linarith [hα.2]) (by linarith [hα.2]) (by linarith [hβ.2]) (by linarith [hβ.2])
  have hbox : shrunkDisc h r '' unitSquare =
      g '' (Icc (1 / 2 - α) (1 / 2 + α) ×ℂ Icc (1 / 2 - β) (1 / 2 + β)) := by
    rw [hg, image_comp, himg]
  by_cases hK : g w ∈ shrunkDisc h r '' unitSquare
  · obtain ⟨z, hz, hzw⟩ := hL.support_subset ⟨hs, hK⟩
    have hzq : z ∈ unitSquare := by
      rcases hz with hz | ⟨t, ht, rfl⟩
      · exact isPiece_unitSquare.convex.segment_subset (by constructor <;> norm_num)
          (rim_mem ⟨by norm_num, by norm_num⟩).1 hz
      · exact (rim_mem ht).1
    rw [hg, Function.comp_apply] at hzw
    obtain rfl := hd.injOn (hP.subset (himg ▸ mem_image_of_mem _ hzq)) hw hzw
    rcases hz with hz | ⟨t, ht, rfl⟩
    · refine .inl ?_
      obtain ⟨l, hl, rfl⟩ := mem_segment_iff_exists.1 hz
      rw [(rim_quarters (5 / 8)).2.2.1 (by norm_num) (by norm_num), boxMap_apply]
      constructor
      · simp
        ring
      · simp
        nlinarith [hl.1, hβ.1]
    · exact .inr (.inl (boxMap_rim_mem_boxRim hα.1.le hβ.1.le ht))
  · exact .inr (.inr (support_sdiff_subset (hbox ▸ isClosed_image_piece hd hP) hL.agree.2
      ⟨hs, hK⟩))

omit [T2Space S] in
/-- **The vertices of a graph with a loop** in the disc: the marked point, the crossing of the loop
and the vertices of the graph without it. -/
theorem IsCrossLoop.mem_vertex {G L : ColouredGraph C σ U}
    (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) {w : ℂ} (hw : w ∈ unitSquare) (hv : g w ∈ range L.vertex) :
    w = squareCentre ∨ w = ⟨1 / 2, 1 / 2 + β⟩ ∨ g w ∈ range G.vertex := by
  obtain ⟨v, hv⟩ := hv
  by_cases hK : L.vertex v ∈ shrunkDisc h r '' unitSquare
  · obtain ⟨p, q, _, _, _, h1, h2, h3, -⟩ := hL.exists_loop
    rcases h3 v hK with rfl | rfl
    · exact .inl (hd.injOn hw (interior_subset squareCentre_mem_interior)
        (hv.symm.trans (h1.trans (apply_squareCentre_eq hg))))
    · refine .inr (.inl (hd.injOn hw ⟨by norm_num, by linarith [hβ.1], by linarith [hβ.2]⟩
        (hv.symm.trans (h2.trans ?_))))
      rw [hg, Function.comp_apply, boxMap_rim_top]
  · obtain ⟨v', hv', -⟩ := hL.agree.2.2 v hK
    exact .inr (.inr ⟨v', hv'.trans hv⟩)

end BordismPresentation.StringNets
