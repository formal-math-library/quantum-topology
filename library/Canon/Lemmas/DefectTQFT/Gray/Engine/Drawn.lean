/-
Bordisms drawn in space with prescribed ends.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Gray.Engine.CompChart
import Canon.Lemmas.DefectTQFT.Gray.Engine.ProductChart
import Canon.Lemmas.DefectTQFT.Bord.Staircase

/-!
# Bordisms drawn with prescribed ends

A bordism is drawn in a drawing with given places for its two ends when a chart carries every
point of an end to its place. Bordisms drawn in one drawing with the same places are equal as
morphisms. The composite is drawn in the union of the two drawings and a
shell between them, the disjoint union in the disjoint union, and renumbering an end only renames
its places.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.SpaceChart.SitsThrough`, `DefectTQFT.Prebordism.IsDrawn`.
* `DefectTQFT.DefectBordism.toHom_eq_of_isDrawn`.
* `DefectTQFT.Prebordism.IsDrawn.comp`,
  `DefectTQFT.Prebordism.IsDrawn.tensor`, `DefectTQFT.Prebordism.IsDrawn.twistIn`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*}

/-- A point has the same image under a marking of the vertices of its simplex as under one of all
vertices. -/
theorem markPoint_support (P : StratifiedComplex L c) (m : ℕ → ℕ) (x : P.Space) :
    markPoint m (P.support x.1) x.1 = markPoint m P.vertexFinset x.1 := by
  funext p
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    fun v hv hv' => by_contra fun h => hv' (Finset.mem_filter.2
      ⟨(ne_zero_iff_mem_support x v).1 h, (Finset.mem_filter.1 hv).2⟩)

/-- The marked points of a simplex are the images of the points of the complex. -/
theorem exists_point_markPoint {P : StratifiedComplex L c} {s : Finset ℕ} (hs : s ∈ P.faces)
    {w : ℕ → ℝ} (h0 : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ s, w v = 1) :
    ∃ x : P.Space, P.support x.1 ⊆ s ∧
      ∀ m : ℕ → ℕ, markPoint m P.vertexFinset x.1 = markPoint m s w := by
  classical
  refine ⟨⟨fun v => if v ∈ s then w v else 0, mem_points_of_mem_faces hs
    (fun v => by split_ifs <;> first | exact h0 v | exact le_rfl) (fun v hv => if_neg hv)
    ((Finset.sum_congr rfl fun v hv => if_pos hv).trans h1)⟩, fun v hv => ?_, fun m => ?_⟩
  · have h := (ne_zero_iff_mem_support _ v).2 hv
    by_contra hvs
    exact h (if_neg hvs)
  funext p
  rw [markPoint, markPoint]
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (subset_vertexFinset hs))
    fun v hv hv' => if_neg fun hvs => hv' (Finset.mem_filter.2 ⟨hvs, (Finset.mem_filter.1 hv).2⟩)
    ).symm.trans (Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).1)

/-- Complexes renamed onto the even and onto the odd numbers share no simplex. -/
theorem meetAlong_two (P Q : StratifiedComplex L c) :
    MeetAlong (P.map (2 * ·)) (Q.map (2 * · + 1)) (∅ : Set (Finset ℕ)) id := by
  have hn : ∀ s ∈ (P.map (2 * ·)).faces, s ∉ (Q.map (2 * · + 1)).faces := by
    intro s hs hs'
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    exact Set.disjoint_left.1 (disjoint_map_two P Q) (mem_vertices_of_mem hs hv)
      (mem_vertices_of_mem hs' hv)
  exact ⟨fun s hs hs' => absurd hs' (hn s hs), fun s hs hs' => absurd hs' (hn s hs),
    fun s hs hs' => absurd hs'.mem_faces (hn s hs.mem_faces)⟩

variable {M : StratifiedComplex L c'} {P : StratifiedComplex L c} {X : Set (ι → ℝ)}
  {lab : (ι → ℝ) → Option (Σ i, L i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}

/-- The chart puts the point `x` of the complex `M`, marked into `P` by `m`, at `ρ x`. -/
def SpaceChart.SitsThrough (C : SpaceChart P X lab vol) (M : StratifiedComplex L c') (m : ℕ → ℕ)
    (ρ : M.Space → ι → ℝ) : Prop :=
  ∀ (x : M.Space) (y : P.Space), y.1 = markPoint m M.vertexFinset x.1 →
    (C.toHomeomorph y).1 = ρ x

end StratifiedComplex

open StratifiedComplex

namespace Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P : DefectObj D} {ι : Type*} [Fintype ι]
  {lab : (ι → ℝ) → Option (Σ i, D.Label i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}
  {X X₁ X₂ X₃ : Set (ι → ℝ)} {W : Prebordism M N}

/-- A chart carries the bordism onto the drawing and its two ends to the places `ρ` and `σ`. -/
def IsDrawn (W : Prebordism M N) (X : Set (ι → ℝ)) (lab : (ι → ℝ) → Option (Σ i, D.Label i))
    (vol : ∀ k, (Fin k → ι → ℝ) → ℝ) (ρ : M.complex.Space → ι → ℝ)
    (σ : N.complex.Space → ι → ℝ) : Prop :=
  ∃ C : SpaceChart W.complex X lab vol,
    C.SitsThrough M.complex W.inMap ρ ∧ C.SitsThrough N.complex W.outMap σ

/-- Every point of the incoming end is a point of the bordism. -/
theorem HasEnds.exists_inPoint (hW : W.HasEnds) (x : M.complex.Space) :
    ∃ y : W.complex.Space, y.1 = markPoint W.inMap M.complex.vertexFinset x.1 :=
  ⟨⟨markPoint W.inMap M.complex.vertexFinset x.1, by
    rw [← markPoint_support M.complex W.inMap x]
    exact markPoint_mem_points (image_in_mem_faces hW x.2.2.2.1)
      (hW.injOn_in.mono (coe_subset_vertices x.2.2.2.1)) x.2.1
      (sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl)⟩, rfl⟩

/-- Every point of the outgoing end is a point of the bordism. -/
theorem HasEnds.exists_outPoint (hW : W.HasEnds) (x : N.complex.Space) :
    ∃ y : W.complex.Space, y.1 = markPoint W.outMap N.complex.vertexFinset x.1 :=
  ⟨⟨markPoint W.outMap N.complex.vertexFinset x.1, by
    rw [← markPoint_support N.complex W.outMap x]
    exact markPoint_mem_points (image_out_mem_faces hW x.2.2.2.1)
      (hW.injOn_out.mono (coe_subset_vertices x.2.2.2.1)) x.2.1
      (sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl)⟩, rfl⟩

/-- Drawings with the same places of the ends give bordisms isomorphic relative to their ends. -/
theorem IsDrawn.isoRelEnds {W' : Prebordism M N} {ρ : M.complex.Space → ι → ℝ}
    {σ : N.complex.Space → ι → ℝ} (hW : W.HasEnds) (hW' : W'.HasEnds)
    (h : W.IsDrawn X lab vol ρ σ) (h' : W'.IsDrawn X lab vol ρ σ) : W.IsoRelEnds W' := by
  obtain ⟨C, hi, ho⟩ := h
  obtain ⟨C', hi', ho'⟩ := h'
  refine isoRelEnds_of_charts C C' (fun s hs w h0 h1 => ?_) fun s hs w h0 h1 => ?_
  · obtain ⟨x, -, hx⟩ := exists_point_markPoint hs h0 h1
    obtain ⟨y, hy⟩ := hW.exists_inPoint x
    obtain ⟨y', hy'⟩ := hW'.exists_inPoint x
    exact ⟨y, y', hy.trans (hx _), hy'.trans (hx _), (hi x y hy).trans (hi' x y' hy').symm⟩
  · obtain ⟨x, -, hx⟩ := exists_point_markPoint hs h0 h1
    obtain ⟨y, hy⟩ := hW.exists_outPoint x
    obtain ⟨y', hy'⟩ := hW'.exists_outPoint x
    exact ⟨y, y', hy.trans (hx _), hy'.trans (hx _), (ho x y hy).trans (ho' x y' hy').symm⟩

omit [Fintype ι] in
/-- The renumbering cylinder is absorbed by reading the incoming end through the renumbering. -/
theorem IsDrawn.twistIn {ρ : N.complex.Space → ι → ℝ} {σ : P.complex.Space → ι → ℝ}
    {V : Prebordism N P} (h : V.IsDrawn X lab vol ρ σ) {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    {ρ' : M.complex.Space → ι → ℝ}
    (hρ : ∀ (x : M.complex.Space) (z : N.complex.Space),
      z.1 = markPoint f M.complex.vertexFinset x.1 → ρ z = ρ' x) :
    (V.twistIn M f).IsDrawn X lab vol ρ' σ := by
  obtain ⟨C, hi, ho⟩ := h
  refine ⟨C, fun x y hy => ?_, ho⟩
  have hz : markPoint f M.complex.vertexFinset x.1 ∈ N.complex.points :=
    hN ▸ (pushPoint hf x).2
  rw [← hρ x ⟨_, hz⟩ rfl]
  refine hi ⟨_, hz⟩ y (hy.trans ?_)
  rw [markPoint_markPoint fun v hv _ => ?_]
  · rfl
  · rw [hN, vertexFinset_map hf]
    exact Finset.mem_image_of_mem f hv

/-- The cylinder has a chart in the image of the product of a drawing of the object with an
interval, each of its levels at a height of the interval. -/
theorem exists_cylinder_chart {κ : Type*} [Fintype κ] {Y : Set (κ → ℝ)}
    {labY : (κ → ℝ) → Option (Σ i, D.Label i)} {volY : ∀ k, (Fin k → κ → ℝ) → ℝ}
    (C : SpaceChart M.complex Y labY volY) {a b : ℝ} (hab : a < b)
    (G : (κ → ℝ) × ℝ → ι → ℝ) (G' : (ι → ℝ) → (κ → ℝ) × ℝ) (hG : IsPiecewiseAffine G)
    (hG' : IsPiecewiseAffine G') (hinv : ∀ z ∈ Y ×ˢ Icc a b, G' (G z) = z)
    (hlab : ∀ z ∈ Y ×ˢ Icc a b, lab (G z) = labY z.1)
    (hvol : IsVolume (G '' (Y ×ˢ Icc a b)) lab vol)
    (hpos : ∀ (σ : Σ i, D.Label i) (k : ℕ) (y : Fin (k + 1) → κ → ℝ) (t t' : ℝ), a ≤ t → t < t' →
      t' ≤ b →
      (∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ l, 0 < w l) →
        ∑ l, w l • y l ∈ Y ∧ labY (∑ l, w l • y l) = some σ) →
      (∀ w ∈ stdSimplex ℝ (Fin (k + 2)),
        G (∑ l, w l • (Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (κ → ℝ) × ℝ) l) =
          ∑ l, w l • G ((Fin.snoc (fun l => (y l, t)) (y 0, t') :
            Fin (k + 2) → (κ → ℝ) × ℝ) l)) →
      volY (k + 1) y ≠ 0 →
      0 < volY (k + 1) y * vol (k + 2) fun l =>
        G ((Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (κ → ℝ) × ℝ) l)) :
    ∃ C' : SpaceChart (prism M.complex) (G '' (Y ×ˢ Icc a b)) lab vol, ∀ j ≤ 2,
      ∀ (x : M.complex.Space) (y : (prism M.complex).Space),
        y.1 = markPoint (3 * · + j) M.complex.vertexFinset x.1 →
          (C'.toHomeomorph y).1 = G ((C.toHomeomorph x).1, a + (j : ℕ) * ((b - a) / 2)) := by
  classical
  have hP := isProduct_prism (M := M.complex) hab
  obtain ⟨C', hC'⟩ := SpaceChart.exists_product hP C G G' hG hG' hinv hlab hvol hpos
  have key : ∀ (e : ℕ → ℕ) (r : ℝ), (∀ v ∈ M.complex.vertices, e v ∈ (prism M.complex).vertices ∧
      prismPlace a b (e v) = (Pi.single v 1, r)) → Set.InjOn e M.complex.vertices →
      ∀ (x : M.complex.Space) (y : (prism M.complex).Space),
        y.1 = markPoint e M.complex.vertexFinset x.1 →
          (C'.toHomeomorph y).1 = G ((C.toHomeomorph x).1, r) := by
    intro e r he hinj x y hy
    have hev : evalAt (prism M.complex) (prismPlace a b) y = (x.1, r) := by
      rw [evalAt, ← Finset.sum_subset (s₁ := M.complex.vertexFinset.image e)
        (fun p hp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
          exact mem_vertexFinset.2 (he v (mem_vertexFinset.1 hv)).1)
        (fun p _ hp => by rw [hy, markPoint_eq_zero hp, zero_smul]),
        Finset.sum_image fun v hv v' hv' h =>
          hinj (mem_vertexFinset.1 hv) (mem_vertexFinset.1 hv') h]
      refine (Finset.sum_congr rfl fun v hv => show y.1 (e v) • prismPlace a b (e v) =
        x.1 v • ((Pi.single v 1 : ℕ → ℝ), r) by
          rw [hy, markPoint_apply hinj hv, (he v (mem_vertexFinset.1 hv)).2]).trans ?_
      refine Prod.ext (funext fun u => ?_) ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs with h
        · rfl
        · exact (x.2.2.1 u h).symm
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_mul, x.2.2.2.2, one_mul]
    rw [hC' y x (by rw [hev]), hev]
  refine ⟨C', fun j hj x y hy => key (3 * · + j) _ (fun v hv => ?_) ?_ x y hy⟩
  · have h : (3 * v + j) / 3 = v := by omega
    exact ⟨mem_vertices_prism.2 (by rwa [h]),
      by simp [prismPlace, h, show (3 * v + j) % 3 = j by omega]⟩
  · exact fun u _ v _ e => by simpa using e

omit [Fintype ι] in
/-- The composite is drawn in the union of the two drawings and of a shell between them. -/
theorem IsDrawn.comp {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds)
    {ρ : M.complex.Space → ι → ℝ} {κ κ' : N.complex.Space → ι → ℝ} {σ : P.complex.Space → ι → ℝ}
    (hv₁ : IsVolume X₁ lab vol) (hv₂ : IsVolume X₂ lab vol) (hv₃ : IsVolume X₃ lab vol)
    (h₁ : W.IsDrawn X₁ lab vol ρ κ) (h₂ : (cylinder N).IsDrawn X₂ lab vol κ κ')
    (h₃ : V.IsDrawn X₃ lab vol κ' σ) (meet₁ : X₁ ∩ X₂ ⊆ range κ) (meet₂ : X₂ ∩ X₃ ⊆ range κ')
    (apart : Disjoint X₁ X₃) :
    (W.comp V).IsDrawn (X₁ ∪ X₂ ∪ X₃) lab vol ρ σ := by
  classical
  obtain ⟨CW, hρ, hκ⟩ := h₁
  obtain ⟨CN, hl, hh⟩ := h₂
  obtain ⟨CV, hκ', hσ⟩ := h₃
  have hcyl := hasEnds_cylinder N
  have at_end : ∀ (m : ℕ → ℕ) (y : (prism N.complex).Space) (x : N.complex.Space),
      (∀ z : (prism N.complex).Space, z.1 = markPoint m N.complex.vertexFinset x.1 →
        (CN.toHomeomorph z).1 = (CN.toHomeomorph y).1) →
      (∃ z : (prism N.complex).Space, z.1 = markPoint m N.complex.vertexFinset x.1) →
      ∃ s ∈ N.complex.faces, ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧
        y.1 = markPoint m s w := by
    rintro m y x h ⟨z, hz⟩
    refine ⟨_, x.2.2.2.1, x.1, x.2.1, sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl, ?_⟩
    rw [markPoint_support, ← hz, ← CN.toHomeomorph.injective (Subtype.ext (h z hz))]
  obtain ⟨C, g₁, g₃⟩ := exists_comp_chart hW hV CW CN CV hv₁ hv₂ hv₃
    (fun s hs w h0 h1 x y hx hy => by
      obtain ⟨z, -, hz⟩ := exists_point_markPoint hs h0 h1
      exact (hκ z x (hx.trans (hz _).symm)).trans (hl z y (hy.trans (hz _).symm)).symm)
    (fun s hs w h0 h1 y x hy hx => by
      obtain ⟨z, -, hz⟩ := exists_point_markPoint hs h0 h1
      exact (hh z y (hy.trans (hz _).symm)).trans (hκ' z x (hx.trans (hz _).symm)).symm)
    (fun y hy => by
      obtain ⟨x, hx⟩ := meet₁ ⟨hy, (CN.toHomeomorph y).2⟩
      exact at_end _ y x (fun z hz => (hl x z hz).trans hx) (hcyl.exists_inPoint x))
    (fun y hy => by
      obtain ⟨x, hx⟩ := meet₂ ⟨(CN.toHomeomorph y).2, hy⟩
      exact at_end _ y x (fun z hz => (hh x z hz).trans hx) (hcyl.exists_outPoint x))
    apart
  refine ⟨C, fun x y hy => ?_, fun x y hy => ?_⟩
  · obtain ⟨x', hx'⟩ := hW.exists_inPoint x
    rw [g₁ W.inMap _ x.1 x' y hx' hy fun p hp => ?_]
    · exact hρ x x' hx'
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      exact subset_vertexFinset (image_in_mem_faces hW
        (show ({v} : Finset ℕ) ∈ M.complex.faces from mem_vertexFinset.1 hv))
        (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))
  · obtain ⟨x', hx'⟩ := hV.exists_outPoint x
    rw [g₃ V.outMap _ x.1 x' y hx' hy fun p hp => ?_]
    · exact hσ x x' hx'
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      exact subset_vertexFinset (image_out_mem_faces hV
        (show ({v} : Finset ℕ) ∈ P.complex.faces from mem_vertexFinset.1 hv))
        (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))

omit [Fintype ι] in
/-- The disjoint union is drawn in two disjoint drawings, every end with the places of its
summands. -/
theorem IsDrawn.tensor {V : Prebordism M' N'} (hW : W.HasEnds) (hV : V.HasEnds) {Y : Set (ι → ℝ)}
    (hv₁ : IsVolume X lab vol) (hv₂ : IsVolume Y lab vol)
    {ρ : M.complex.Space → ι → ℝ} {σ : N.complex.Space → ι → ℝ}
    {ρ' : M'.complex.Space → ι → ℝ} {σ' : N'.complex.Space → ι → ℝ}
    (h₁ : W.IsDrawn X lab vol ρ σ) (h₂ : V.IsDrawn Y lab vol ρ' σ') (hXY : Disjoint X Y)
    {R : (M.tensor M').complex.Space → ι → ℝ} {S : (N.tensor N').complex.Space → ι → ℝ}
    (hR₁ : ∀ (x : M.complex.Space) (z : (M.tensor M').complex.Space),
      z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 → R z = ρ x)
    (hR₂ : ∀ (x : M'.complex.Space) (z : (M.tensor M').complex.Space),
      z.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 → R z = ρ' x)
    (hS₁ : ∀ (x : N.complex.Space) (z : (N.tensor N').complex.Space),
      z.1 = markPoint (2 * ·) N.complex.vertexFinset x.1 → S z = σ x)
    (hS₂ : ∀ (x : N'.complex.Space) (z : (N.tensor N').complex.Space),
      z.1 = markPoint (2 * · + 1) N'.complex.vertexFinset x.1 → S z = σ' x) :
    (W.tensor V).IsDrawn (X ∪ Y) lab vol R S := by
  classical
  obtain ⟨CW, hρ, hσ⟩ := h₁
  obtain ⟨CV, hρ', hσ'⟩ := h₂
  obtain ⟨C₁, hC₁⟩ := CW.exists_map hv₁ (injOn_two_mul _)
  obtain ⟨C₂, hC₂⟩ := CV.exists_map hv₂ (injOn_two_mul_add_one _)
  have hm := meetAlong_two W.complex V.complex
  obtain ⟨C, g₁, g₂⟩ := C₁.exists_union hm C₂ (fun _ ht => absurd ht (Set.notMem_empty _))
    fun y z h => absurd (h ▸ (C₂.toHomeomorph z).2)
      (Set.disjoint_left.1 hXY (C₁.toHomeomorph y).2)
  -- a point of a summand of an end sits where the chart of the part puts it
  have left : ∀ {A A' : DefectObj D} (m : ℕ → ℕ) (m' : ℕ → ℕ)
      (_ : ∀ v, m (2 * v) = 2 * m' v) (x : A.complex.Space)
      (z : (A.tensor A').complex.Space) (y : (W.tensor V).complex.Space) (y₀ : W.complex.Space),
      z.1 = markPoint (2 * ·) A.complex.vertexFinset x.1 →
      y.1 = markPoint m (A.tensor A').complex.vertexFinset z.1 →
      y₀.1 = markPoint m' A.complex.vertexFinset x.1 →
      A.complex.vertexFinset.image m' ⊆ W.complex.vertexFinset →
      (C.toHomeomorph y).1 = (CW.toHomeomorph y₀).1 := by
    intro A A' m m' hm' x z y y₀ hz hy hy₀ hsub
    have hzy : y.1 = markPoint ((2 * ·) ∘ m') A.complex.vertexFinset x.1 := by
      rw [hy, hz, markPoint_markPoint fun v hv _ => mem_vertexFinset.2 ?_]
      · exact markPoint_congr (fun v _ => hm' v) _
      · exact mem_vertices_of_mem ((Set.ext_iff.1 (faces_union _ _) _).2 (Or.inl
          ((mem_faces_map (injOn_two_mul _)).2 ⟨{v}, mem_vertexFinset.1 hv, rfl⟩)))
          (Finset.mem_image_of_mem (fun u => 2 * u) (Finset.mem_singleton_self v))
    have hpush : (pushPoint (injOn_two_mul _) y₀).1 = y.1 := by
      show markPoint (2 * ·) W.complex.vertexFinset y₀.1 = y.1
      rw [hzy, hy₀, markPoint_markPoint fun v hv _ => hsub (Finset.mem_image_of_mem m' hv)]
    exact (g₁ y _ hpush.symm).trans
      (hC₁ m' _ x.1 y₀ _ hy₀ (hpush.trans hzy) hsub)
  have right : ∀ {A A' : DefectObj D} (m : ℕ → ℕ) (m' : ℕ → ℕ)
      (_ : ∀ v, m (2 * v + 1) = 2 * m' v + 1) (x : A'.complex.Space)
      (z : (A.tensor A').complex.Space) (y : (W.tensor V).complex.Space) (y₀ : V.complex.Space),
      z.1 = markPoint (2 * · + 1) A'.complex.vertexFinset x.1 →
      y.1 = markPoint m (A.tensor A').complex.vertexFinset z.1 →
      y₀.1 = markPoint m' A'.complex.vertexFinset x.1 →
      A'.complex.vertexFinset.image m' ⊆ V.complex.vertexFinset →
      (C.toHomeomorph y).1 = (CV.toHomeomorph y₀).1 := by
    intro A A' m m' hm' x z y y₀ hz hy hy₀ hsub
    have hzy : y.1 = markPoint ((2 * · + 1) ∘ m') A'.complex.vertexFinset x.1 := by
      rw [hy, hz, markPoint_markPoint fun v hv _ => mem_vertexFinset.2 ?_]
      · exact markPoint_congr (fun v _ => hm' v) _
      · exact mem_vertices_of_mem ((Set.ext_iff.1 (faces_union _ _) _).2 (Or.inr
          ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨{v}, mem_vertexFinset.1 hv, rfl⟩)))
          (Finset.mem_image_of_mem (fun u => 2 * u + 1) (Finset.mem_singleton_self v))
    have hpush : (pushPoint (injOn_two_mul_add_one _) y₀).1 = y.1 := by
      show markPoint (2 * · + 1) V.complex.vertexFinset y₀.1 = y.1
      rw [hzy, hy₀, markPoint_markPoint fun v hv _ => hsub (Finset.mem_image_of_mem m' hv)]
    exact (g₂ y _ hpush.symm).trans
      (hC₂ m' _ x.1 y₀ _ hy₀ (hpush.trans hzy) hsub)
  have image_sub : ∀ {A : DefectObj D} {K : StratifiedComplex D.Label 0} {m : ℕ → ℕ},
      (∀ s ∈ A.complex.faces, s.image m ∈ K.faces) →
      A.complex.vertexFinset.image m ⊆ K.vertexFinset := by
    intro A K m h p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact subset_vertexFinset (h {v} (mem_vertexFinset.1 hv))
      (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))
  have cases : ∀ (A A' : DefectObj D) (z : (A.tensor A').complex.Space),
      (∃ x : A.complex.Space, z.1 = markPoint (2 * ·) A.complex.vertexFinset x.1) ∨
      ∃ x : A'.complex.Space, z.1 = markPoint (2 * · + 1) A'.complex.vertexFinset x.1 := by
    intro A A' z
    have hm := meetAlong_two A.complex A'.complex
    rcases exists_point_of_cover (Sub.union_left _ _) (Sub.union_right hm.label_eq hm.orient_eq)
      (faces_union _ _).subset z with ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨x, rfl⟩ := pushPoint_surjective (injOn_two_mul _) u
      exact Or.inl ⟨x, (congrArg Subtype.val hu).symm⟩
    · obtain ⟨x, rfl⟩ := pushPoint_surjective (injOn_two_mul_add_one _) u
      exact Or.inr ⟨x, (congrArg Subtype.val hu).symm⟩
  refine ⟨C, fun z y hy => ?_, fun z y hy => ?_⟩
  · rcases cases M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · obtain ⟨y₀, hy₀⟩ := hW.exists_inPoint x
      rw [hR₁ x z hx, ← hρ x y₀ hy₀]
      exact left _ W.inMap (fun v => by simp [tensor_inMap]) x z y y₀ hx hy hy₀
        (image_sub fun s hs => image_in_mem_faces hW hs)
    · obtain ⟨y₀, hy₀⟩ := hV.exists_inPoint x
      rw [hR₂ x z hx, ← hρ' x y₀ hy₀]
      exact right _ V.inMap (fun v => by simp [tensor_inMap]) x z y y₀ hx hy hy₀
        (image_sub fun s hs => image_in_mem_faces hV hs)
  · rcases cases N N' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · obtain ⟨y₀, hy₀⟩ := hW.exists_outPoint x
      rw [hS₁ x z hx, ← hσ x y₀ hy₀]
      exact left _ W.outMap (fun v => by simp [tensor_outMap]) x z y y₀ hx hy hy₀
        (image_sub fun s hs => image_out_mem_faces hW hs)
    · obtain ⟨y₀, hy₀⟩ := hV.exists_outPoint x
      rw [hS₂ x z hx, ← hσ' x y₀ hy₀]
      exact right _ V.outMap (fun v => by simp [tensor_outMap]) x z y y₀ hx hy hy₀
        (image_sub fun s hs => image_out_mem_faces hV hs)

end Prebordism

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {ι : Type*} [Fintype ι]
  {lab : (ι → ℝ) → Option (Σ i, D.Label i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}
  {X : Set (ι → ℝ)}

/-- Bordisms drawn in one drawing with the same places of their ends are equal as morphisms. -/
theorem toHom_eq_of_isDrawn {W W' : DefectBordism M N} {ρ : M.complex.Space → ι → ℝ}
    {σ : N.complex.Space → ι → ℝ} (h : W.toPrebordism.IsDrawn X lab vol ρ σ)
    (h' : W'.toPrebordism.IsDrawn X lab vol ρ σ) : W.toHom = W'.toHom :=
  toHom_eq_toHom_iff.2 (Prebordism.CollarEquiv.of_iso W.hasEnds W'.hasEnds
    (h.isoRelEnds W.hasEnds W'.hasEnds h'))

end DefectBordism

end DefectTQFT

end
