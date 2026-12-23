import Canon.Lemmas.BordismPresentation.StringNet.Marked.BentStar
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CornerPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FoldRest
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FoldSum
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegDisc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegRun
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LowerStrands
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameMark

/-!
# A strand slides over a marked point

With the weighted sum of the small loops round a marked point a strand that passes below the marked
point gives a local function the value of the one that is pulled across it.

## Main result

* `BordismPresentation.StringNets.IsLocalIn.exists_sum_crossLoop_eq`
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat TensorNetwork StateSum Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h g : ℂ → S} {ρ : ℝ} {y : Center C} {A Z : C} {α β : ℝ}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G L : ColouredGraph C σ U}

omit [PivotalCategoryB C] [T2Space S] in
/-- The points and the vertices of a graph in which a strand passes above a marked point. -/
theorem mem_of_isStar_above {w : Fin G.numVertices} (hd : IsEmbeddedDisc σ univ g)
    (hs : G.IsStar g (unitSquare \ {⟨1 / 2, 1 / 2⟩}) w ⟨1 / 2, 3 / 4⟩
      [⟨1 / 2, 1 / 2⟩, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩]) :
    (∀ z ∈ unitSquare, g z ∈ G.support →
      z.re = 1 / 2 ∧ 1 / 2 ≤ z.im ∨ z.im + |z.re - 1 / 2| = 3 / 4) ∧
    ∀ z ∈ unitSquare, g z ∈ range G.vertex → z = squareCentre ∨ z = ⟨1 / 2, 3 / 4⟩ := by
  have hm : (⟨1 / 2, 3 / 4⟩ : ℂ) ∈ unitSquare := ⟨by norm_num, by norm_num⟩
  refine ⟨fun z hz hzs => ?_, fun z hz ⟨w', hw'⟩ => or_iff_not_imp_left.2 fun hn => ?_⟩
  · by_cases hc : z = ⟨1 / 2, 1 / 2⟩
    · exact .inl (by rw [hc]; exact ⟨rfl, le_rfl⟩)
    rcases exists_mem_segment_of_isStar hd.injOn sdiff_subset hs (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> norm_num) ⟨hz, hc⟩ hzs with rfl | ⟨x, hx, hzx⟩
    · exact .inl ⟨rfl, by norm_num⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [segment_symm] at hzx
      exact .inl ((of_mem_vertical_segment (by norm_num) hzx).imp_right And.left)
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hzx
      refine .inr ?_
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [abs_of_nonneg (by linarith [ht.1])]
      ring
    · exact .inl ((of_mem_vertical_segment (by norm_num) hzx).imp_right fun h =>
        le_trans (by norm_num) h.1)
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hzx
      refine .inr ?_
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [abs_of_nonpos (by linarith [ht.1])]
      ring
  · exact hd.injOn hz hm (hw'.symm.trans (hs.2.2.2.2.2.1 w' (hw' ▸ mem_image_of_mem g ⟨hz, hn⟩) ▸
      hs.2.2.2.1))

omit [PivotalCategoryB C] [T2Space S] in
/-- A run in the disc above or below a rectangle occurs in every graph that agrees outside the
rectangle. -/
theorem IsRun.transfer_box (hd : IsEmbeddedDisc σ univ g) {G G' : GraphData C S} {X : C} {p q : ℂ}
    (hr : IsRun G g p q X) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hb₁ : 0 ≤ b₁)
    (hb₂ : b₂ ≤ 1) (ho : G.OccursOutside G' (g '' (Icc a₁ a₂ ×ℂ Icc b₁ b₂)))
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (hpq : p.im < b₁ ∧ q.im < b₁ ∨ b₂ ≤ p.im ∧ b₂ < q.im) : IsRun G' g p q X := by
  refine hr.transfer ho fun t ht => ?_
  rintro ⟨z, hz, hzt⟩
  obtain rfl := hd.injOn ((isPiece_box ha₁ ha₂ hb₁ hb₂).subset hz)
    (isPiece_unitSquare.convex.segment_subset hp hq
      (mem_segment_iff_exists.2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) hzt
  have h1 : b₁ ≤ _ := hz.2.1
  have h2 : _ ≤ b₂ := hz.2.2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at h1 h2
  rcases hpq with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]

/-- **A loop that a strand passes above**: its value above the marked point and the rest of the
disc. -/
theorem IsCrossLoop.hasValue_above (hL : IsCrossLoop h (5 / 8) ρ y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h ρ = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16) {w : Fin G.numVertices}
    (hs : G.IsStar g (unitSquare \ {⟨1 / 2, 1 / 2⟩}) w ⟨1 / 2, 3 / 4⟩
      [⟨1 / 2, 1 / 2⟩, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩])
    (he : G.ends w = [(y.1, false), (Z, false), (y.1, true), (Z, true)])
    (hc : G.vertexColour w ≫ castLine he = letterCrossing y (Z, false)) :
    HasValue L.toGraphData (bentDisc g) (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      (foldLegs β y.1 (A, false) (Z, false)) (doubleCrossing y (A, false) (Z, false)) ∧
        IsFoldRest L.toGraphData g β := by
  obtain ⟨hsupp, hvert⟩ := mem_of_isStar_above hd hs
  have h1 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (⟨1 / 2, x⟩ : ℂ) ∈ unitSquare := fun hx =>
    ⟨by norm_num, hx⟩
  have hP := isPiece_box (a₁ := 1 / 2 - α) (a₂ := 1 / 2 + α) (b₁ := 1 / 2 - β) (b₂ := 1 / 2 + β)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hbox : shrunkDisc h ρ '' unitSquare =
      g '' (Icc (1 / 2 - α) (1 / 2 + α) ×ℂ Icc (1 / 2 - β) (1 / 2 + β)) := by
    rw [hg, image_comp, image_boxMap (by linarith) (by linarith)]
  have hag := hL.agree
  rw [hbox] at hag
  have hr₁ : IsRun L.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 3 / 4⟩ y.1 := by
    refine ((IsRun.of_isStar_in hs (i := 0) rfl (by rw [he]; rfl)).sub (a := 4 * β) (b := 1)
      (by linarith) (by linarith) le_rfl ?_ ?_).transfer_box hd (by linarith) (by linarith)
      (by linarith) (by linarith) hag.1 (h1 ⟨by linarith, by linarith⟩) (h1 (by norm_num))
      (.inr ⟨le_rfl, by simp only; linarith⟩) <;> apply Complex.ext <;> simp <;> ring
  have hr₂ : IsRun L.toGraphData g ⟨1 / 2, 3 / 4⟩ ⟨1 / 2, 1⟩ y.1 :=
    (IsRun.of_isStar_out hs (i := 2) rfl (by rw [he]; rfl)).transfer_box hd
      (by linarith) (by linarith) (by linarith) (by linarith) hag.1 (h1 (by norm_num))
      (h1 (by norm_num)) (.inr ⟨by simp only; linarith, by simp only; linarith⟩)
  refine ⟨hasValue_doubleCrossing hβ (by linarith) (hL.hasValue_lower hd hg hβ hβα hα hr₁
    (fun z hz hzs => ?_) fun z hz hzv => ?_) ?_, hL.isFoldRest hd hg hβ hβα hα hr₂ hsupp hvert⟩
  · have h2 : z.im ≤ 5 / 8 := hz.2.2
    refine (hsupp _ (bend_mem_unitSquare le_rfl le_rfl (by linarith) (by norm_num) hz) hzs).elim
      And.left fun h3 => ?_
    simp only [sub_add_cancel] at h3
    linarith
  · have h2 : 1 / 2 + β / 2 ≤ z.im := hz.2.1
    have h3 : z.im ≤ 5 / 8 := hz.2.2
    rcases hvert _ (bend_mem_unitSquare le_rfl le_rfl (by linarith) (by norm_num) hz) hzv with
      h4 | h4 <;>
    · have h5 : z.re = 1 / 2 := congrArg Complex.re h4
      have h6 := congrArg Complex.im h4
      simp only [h5, sub_self, abs_zero, sub_zero] at h6
      linarith
  · have h2 := hasValue_bentStar hd hs (y := (y.1, false)) (a := (Z, false)) he
    rw [← hc]
    refine hasValue_of_agreeOutside (isClosed_image_piece hd hP) hag h2
      (isPiece_box le_rfl le_rfl (by norm_num) (by norm_num)) (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
    obtain rfl := hd.injOn (hP.subset hx) (bend_mem_unitSquare le_rfl le_rfl (by norm_num)
      (by norm_num) hz) hxz
    have h3 : 5 / 8 ≤ z.im := hz.2.1
    have h4 : z.im - |z.re - 1 / 2| ≤ 1 / 2 + β := hx.2.2
    have h5 : |z.re - 1 / 2| ≤ α := abs_le.2 ⟨by linarith [show 1 / 2 - α ≤ z.re from hx.1.1],
      by linarith [show z.re ≤ 1 / 2 + α from hx.1.2]⟩
    linarith

/-- **A loop joined to a strand below the marked point**: its value above the marked point and the
rest of the disc. -/
theorem IsCrossLoop.hasValue_split {Γ : ColouredGraph C σ U} {a : C × Bool} {i r : C}
    {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
    {w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]}
    (hL : IsCrossLoop h (5 / 8) ρ y i G.toGraphData L.toGraphData)
    (hΓ : IsLowerSplit Γ.toGraphData g α β a i r u w)
    (hag : L.AgreeOutside Γ.toGraphData (g '' lowerBox β)) (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h ρ = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun L.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 1⟩ y.1)
    (hs : ∀ z ∈ unitSquare, g z ∈ G.support → z.re = 1 / 2 ∧ 1 / 2 ≤ z.im ∨ z.im = 1 / 4)
    (hv : ∀ z ∈ unitSquare, g z ∈ range G.vertex → z = squareCentre) :
    HasValue Γ.toGraphData (bentDisc g) (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      (foldLegs β y.1 (r, false) a) (joinedCrossing y i u w) ∧ IsFoldRest Γ.toGraphData g β := by
  have h1 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (⟨1 / 2, x⟩ : ℂ) ∈ unitSquare := fun hx =>
    ⟨by norm_num, hx⟩
  have hP := isPiece_box (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 1 / 2 - β / 2) le_rfl le_rfl le_rfl
    (by linarith)
  have hK := isClosed_image_piece hd hP
  have hout : ∀ {z}, z ∈ unitSquare \ lowerBox β → g z ∉ g '' lowerBox β := fun {z} hz hm => by
    obtain ⟨x, hx, hxz⟩ := hm
    exact hz.2 (hd.injOn (hP.subset hx) hz.1 hxz ▸ hx)
  have htr : ∀ {p q : ℂ} {X : C}, IsRun L.toGraphData g p q X → p ∈ unitSquare → q ∈ unitSquare →
      1 / 2 ≤ p.im → 1 / 2 ≤ q.im → IsRun Γ.toGraphData g p q X := fun hr hp hq h2 h3 =>
    hr.transfer_box hd le_rfl le_rfl le_rfl (by linarith) hag.1 hp hq
      (.inr ⟨by linarith, by linarith⟩)
  obtain ⟨hr₁, -, -, -, hr₂⟩ := hL.isRun_sides hg
  have hsΓ : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ Γ.support →
      z.re = 1 / 2 ∧ 1 / 2 ≤ z.im ∨ z ∈ boxRim α β := fun z hz hzs => by
    rcases hL.mem_support hd hg ⟨by linarith, by linarith⟩ ⟨hβ, by linarith⟩ hz.1
      (support_sdiff_subset hK hag.2 ⟨hzs, hout hz⟩) with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · exact .inl ((hs z hz.1 h2).resolve_right fun h3 => hz.2 ⟨hz.1.1, hz.1.2.1, by
        simp only [h3]
        linarith⟩)
  have hvΓ : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range Γ.vertex →
      z = squareCentre ∨ z = ⟨1 / 2, 1 / 2 + β⟩ := fun z hz ⟨v, hv'⟩ => by
    obtain ⟨v', hv'', -⟩ := hag.2.2 v (hv' ▸ hout hz)
    rcases hL.mem_vertex hd hg ⟨hβ.le, by linarith⟩ hz.1 ⟨v', hv''.trans hv'⟩ with h2 | h2 | h2
    exacts [.inl h2, .inr h2, .inl (hv z hz.1 h2)]
  have hre : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range Γ.vertex → z.re = 1 / 2 := by
    intro z hz hzv
    rcases hvΓ z hz hzv with rfl | rfl <;> rfl
  have hs' : (⟨1 / 2, 1 / 2 + β⟩ : ℂ) ∈ unitSquare := h1 ⟨by linarith, by linarith⟩
  have hbend : ∀ {z : ℂ},
      z ∈ Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8) →
        (⟨z.re, z.im - |z.re - 1 / 2|⟩ : ℂ) ∈ unitSquare ∧ 1 / 2 ≤ z.im - |z.re - 1 / 2| :=
    fun {z} hz => by
      have h2 : |z.re - 1 / 2| ≤ β / 2 := abs_le.2
        ⟨by linarith [show 1 / 2 - β / 2 ≤ z.re from hz.1.1],
          by linarith [show z.re ≤ 1 / 2 + β / 2 from hz.1.2]⟩
      exact ⟨bend_mem_unitSquare (by linarith) (by linarith) (by linarith) (by norm_num) hz,
        by linarith [show 1 / 2 + β / 2 ≤ z.im from hz.2.1]⟩
  refine ⟨hasValue_joinedCrossing hβ (by linarith) ?_ (hΓ.hasValue_right hd hβ hβα hα
    (htr hr₂ ?_ hs' ?_ ?_) (fun z hz hzs => (hsΓ z hz hzs).imp_left And.left) hre)
    (hΓ.hasValue_left hd hβ hβα hα (htr hr₁ hs' ?_ ?_ ?_)
      (fun z hz hzs => (hsΓ z hz hzs).imp_left And.left) hre),
    hΓ.isFoldRest hd hβ hβα hα (htr (hL.isRun_radius hg (boxMap_squareCentre α β)
      (boxMap_rim_top α β)) (h1 (by norm_num)) hs' ?_ ?_) (htr hrun hs' (h1 (by norm_num)) ?_ ?_) ?_
      hsΓ hvΓ⟩
  · refine hasValue_of_agreeOutside hK hag (hL.hasValue_middle hd hg hβ hβα hα hrun
      (fun z hz hzs => ?_) fun z hz hzv => ?_) (isPiece_box (by linarith) (by linarith)
        (by linarith) (by norm_num)) (disjoint_left.2 ?_)
    · refine (hs _ (hbend hz).1 hzs).elim And.left fun h2 => ?_
      simp only at h2
      linarith [(hbend hz).2]
    · have h2 := hv _ (hbend hz).1 hzv
      have h3 : z.re = 1 / 2 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      have h5 : 1 / 2 + β / 2 ≤ z.im := hz.2.1
      simp only [h3, sub_self, abs_zero, sub_zero] at h4
      linarith
    · rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
      obtain rfl := hd.injOn (hP.subset hx) (hbend hz).1 hxz
      linarith [(hbend hz).2, show z.im - |z.re - 1 / 2| ≤ 1 / 2 - β / 2 from hx.2.2]
  any_goals first | exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
    by simp only; linarith⟩ | (simp only; linarith)
  · obtain ⟨p, -, -, -, -, hp, -⟩ := hL.exists_loop
    have h2 := hp.trans (apply_squareCentre_eq hg)
    obtain ⟨v, hv', -⟩ := hag.1.2 p (h2 ▸ hout ⟨h1 (by norm_num), fun h3 => by
      linarith [show (1 / 2 : ℝ) ≤ 1 / 2 - β / 2 from h3.2.2]⟩)
    exact ⟨v, hv'.trans h2⟩

end Values

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S}
  {I : Type*} {v : I → ℝ → S} {V : I → C} {M : Type*} [AddCommGroup M] [Module k M]
  {f : ColouredGraph C σ univ → M}

/-- **A strand slides over a marked point** with the weighted sum of the small loops round it. -/
theorem IsLocalIn.exists_sum_crossLoop_eq [IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Pᶜ f) {i₀ : I} {y : Center C} (hy : V i₀ = y.1) {G G' : MarkedGraph σ P v V}
    (hG : IsPullAcross σ P y (v i₀ 0) G.1.toGraphData G'.1.toGraphData) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ univ g ∧ g squareCentre = v i₀ 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), v i₀ t ∈ g '' segment ℝ squareCentre ⟨1 / 2, 1⟩) ∧
      ∀ {h : ℂ → S} {ρ α β : ℝ},
        shrunkDisc h ρ = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) →
        0 < β → 4 * β ≤ α → α ≤ 1 / 16 → ∀ L L' : SimpleClass C → MarkedGraph σ P v V,
        (∀ i, IsCrossLoop h (5 / 8) ρ y i.out G.1.toGraphData (L i).1.toGraphData) →
        (∀ i, IsCrossLoop h (5 / 8) ρ y i.out G'.1.toGraphData (L' i).1.toGraphData) →
        ∑ i, PivotalCategoryB.scalarDim k i.out • f (L i).1 =
          ∑ i, PivotalCategoryB.scalarDim k i.out • f (L' i).1 := by
  classical
  obtain ⟨g, Z, hd, hgp, hgP, hag, hvG, hsG, ⟨e, φ, he, hmono, hcont, hmaps, hedge⟩, w, hstar,
    hends, hcol⟩ := hG
  have hK : IsClosed (segment ℝ (⟨0, 1 / 4⟩ : ℂ) ⟨1, 1 / 4⟩) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hKs : segment ℝ (⟨0, 1 / 4⟩ : ℂ) ⟨1, 1 / 4⟩ ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset (by constructor <;> norm_num)
      (by constructor <;> norm_num)
  have hdis : Disjoint (segment ℝ (⟨0, 1 / 4⟩ : ℂ) ⟨1, 1 / 4⟩)
      (segment ℝ squareCentre ⟨1 / 2, 1⟩) := disjoint_left.2 fun z hz hz' => by
      linarith [(of_mem_horizontal_segment zero_le_one hz).1,
        (of_mem_vertical_segment (by norm_num) hz').2.1]
  have hleg : IsRun G.1.toGraphData g squareCentre ⟨1 / 2, 1⟩ y.1 := hy ▸ G.2.isRun_leg hd hgp hK
    hKs hdis hvG hsG
  refine ⟨g, hd, hgp, G.2.eventually_mem_leg hd hgp hK hKs
    (fun h => disjoint_left.1 hdis h (left_mem_segment ..)) hsG,
    fun {h ρ α β} hg hβ hβα hα L L' hL hL' => ?_⟩
  have hc : squareCentre ∈ unitSquare := interior_subset squareCentre_mem_interior
  have hs : ∀ z ∈ unitSquare, g z ∈ G.1.support → z.re = 1 / 2 ∧ 1 / 2 ≤ z.im ∨ z.im = 1 / 4 := by
    intro z hz hzs
    obtain ⟨z', hz', hzz⟩ := hsG ⟨hzs, mem_image_of_mem g hz⟩
    rcases hz' with h | h
    · obtain rfl := hd.injOn (isPiece_unitSquare.convex.segment_subset hc
        (by constructor <;> norm_num) h) hz hzz
      exact .inl ((of_mem_vertical_segment (by norm_num) h).imp_right And.left)
    · obtain rfl := hd.injOn (hKs h) hz hzz
      exact .inr (of_mem_horizontal_segment zero_le_one h).1
  have hv : ∀ z ∈ unitSquare, g z ∈ range G.1.vertex → z = squareCentre := fun z hz ⟨p, hp⟩ =>
    hd.injOn hz hc (hp.symm.trans ((hvG p (hp ▸ mem_image_of_mem g hz)).trans hgp.symm))
  have hstrand : IsRun G.1.toGraphData g ⟨1, 1 / 4⟩ ⟨0, 1 / 4⟩ Z := fun s u hs _ hu => by
    have hsu := Icc_subset_Icc hs.le hu.le
    refine ⟨e, φ, he, hmono.mono hsu, hcont.mono hsu, hmaps.mono_left hsu, fun t ht => ?_⟩
    rw [hedge t (hsu ht), ← horizontal_combination]
    simp
  have hbox : shrunkDisc h ρ '' unitSquare =
      g '' (Icc (1 / 2 - α) (1 / 2 + α) ×ℂ Icc (1 / 2 - β) (1 / 2 + β)) := by
    rw [hg, image_comp, image_boxMap (by linarith) (by linarith)]
  have hagL := fun i => hbox ▸ (hL i).agree
  have hsub : shrunkDisc h ρ '' unitSquare ⊆ g '' unitSquare := hbox ▸ image_mono (isPiece_box
    (by linarith) (by linarith) (by linarith) (by linarith)).subset
  have hlow : lowerBox β ⊆ unitSquare :=
    (isPiece_box le_rfl le_rfl le_rfl (by linarith)).subset
  have hZ : ∀ i, IsRun (L i).1.toGraphData g ⟨1, 1 / 4⟩ ⟨0, 1 / 4⟩ Z := fun i =>
    hstrand.transfer_box hd (by linarith) (by linarith) (by linarith) (by linarith) (hagL i).1
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (.inl ⟨by simp only; linarith, by simp only; linarith⟩)
  have hup : ∀ i, IsRun (L i).1.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 1⟩ y.1 := fun i => by
    refine (hleg.sub (a := 2 * β) (b := 1) (by linarith) (by linarith) le_rfl ?_ ?_).transfer_box hd
      (by linarith) (by linarith) (by linarith) (by linarith) (hagL i).1
      ⟨by norm_num, by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (.inr ⟨le_rfl, by simp only; linarith⟩) <;> apply Complex.ext <;> simp <;> ring
  choose x x' hx using fun (i r : SimpleClass C) =>
    exists_isDualPair_scalarTraceForm k ‹IsFusion k C› (lineObj [(Z, false), (i.out, true)])
      (lineObj [(r.out, true)])
  have hx' := fun i r => _root_.StringNet.isDualPair_tracePairing_symm k (hx i r)
  have hgP' : g '' unitSquare ∩ P ⊆ {g squareCentre} := hgP.subset.trans (by rw [← hgp])
  choose Γ hΓ hΓs using fun i : SimpleClass C => hf.exists_lowerSplits (subset_univ _) hd hgP' hβ
    (by linarith) (by linarith) (L i).1 (Z, false) i.out
    ((hL i).hasValue_below hd hg hβ hβα hα (hZ i) hs hv) (x i) (x' i) (hx' i)
  obtain ⟨E, hE, -, himg, hdE⟩ := exists_bentChart hd hgP' zero_lt_one
    (show 1 / 2 + β / 2 < 7 / 8 by linarith) le_rfl le_rfl (by linarith) (by norm_num)
  have key : ∀ r, f (L' r).1 = ∑ i, PivotalCategoryB.scalarDim k i.out • ∑ t, f (Γ i r t) := by
    intro r
    obtain ⟨hv₁, hr₁⟩ := (hL' r).hasValue_above hd hg hβ hβα hα hstar hends hcol
    have h2 := fun i t => (hL i).hasValue_split (hΓ i r t).2 (hΓ i r t).1 hd hg hβ hβα hα (hup i) hs
      hv
    rw [← himg] at hv₁ h2
    refine hf.eq_sum_joinedCrossing hE hdE hv₁ (fun i => x i r) (fun i => x' i r)
      (fun i => hx' i r) (fun i t => agreeOutside_of_isFoldRest hd hβ hE (hdE.mono (subset_univ _))
        himg hv₁ (h2 i t).1 ?_ hr₁ (h2 i t).2 fun p p' hp hp' => ?_) fun i t => (h2 i t).1
    · have h3 := agreeOutside_mono hsub (hL' r).agree
      exact AgreeOutside.trans ⟨h3.2, h3.1⟩ (AgreeOutside.trans ⟨hag.2, hag.1⟩ (AgreeOutside.trans
        (agreeOutside_mono hsub (hL i).agree) (agreeOutside_mono (image_mono hlow) (hΓ i r t).1)))
    · obtain ⟨q, -, hq, -⟩ := (L i).2.leg i₀
      refine ((L' r).2.sameStar (L i).2 i₀ (hp.trans hgp) hq).trans (SameStar.of_agreeOutside _
        (hΓ i r t).1 (hq.trans (hgp.symm.trans hp'.symm)) ?_)
      rintro ⟨z, hz, hzq⟩
      obtain rfl := hd.injOn (hlow hz) hc (hzq.trans (hq.trans hgp.symm))
      linarith [show (1 / 2 : ℝ) ≤ 1 / 2 - β / 2 from hz.2.2]
  simp only [hΓs, key, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun t _ => smul_comm ..

end BordismPresentation.StringNets
