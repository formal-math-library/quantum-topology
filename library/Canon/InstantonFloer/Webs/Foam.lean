/-
Foams between webs in space, cylinders, stacking and isotopy.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Canon.InstantonFloer.Webs.Web

/-!
# Foams

A foam from a web `K₀` to a web `K₁` is a compact 2-dimensional subset of `[0, 1] × ℝ³` which is
`{i} × Kᵢ` at the two ends, a product near them, and at each inner point looks like a plane, like
three half-planes along a seam, or like the cone on six arcs joining four points of the sphere
pairwise.  Facets need not be orientable.  They may carry dots, finitely many marked points;
`Foam K₀ K₁` is the type of foams without dots.

## Main definitions

* `InstantonWeb.Foam K₀ K₁ dots`: foams.
* `InstantonWeb.Foam.cylinder`, `InstantonWeb.Foam.stack`: the product foam and composition.
* `InstantonWeb.Foam.IsIsotopic`: isotopy fixing the boundary.
-/

open scoped ContDiff
open Set

noncomputable section

namespace InstantonWeb

/-- Space-time: a time and a point of space. -/
abbrev SpaceTime : Type := ℝ × Space

/-- The plane that models a point of a facet. -/
def facetModel : Set SpaceTime := {q | q.2 1 = 0 ∧ q.2 2 = 0}

/-- Three half-planes along a common line, with the directions `d` across it. -/
def seamModel (d : Fin 3 → Space) : Set SpaceTime := {q | q.2 ∈ rays d}

/-- The flat sector over the great-circle arc from `a` to `b` through `c`: the non-negative
combinations of the three points. -/
def arcSector (a b c : Space) : Set Space :=
  {x | ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ x = s • a + t • b + u • c}

/-- The points `v` are four distinct points of the unit sphere, and `mid j k` for `j < k` are the
middles of six arcs of great circles between them, each of length at most `π`, which meet only at
common ends.  Only for opposite points is the middle a choice. -/
def IsTetrahedralData (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ Function.Injective v ∧
    (∀ j k, j < k → ‖mid j k‖ = 1 ∧ inner ℝ (v j - v k) (mid j k) = 0 ∧
      v j + v k = ‖v j + v k‖ • mid j k) ∧
    ∀ j k l m, j < k → l < m → (j, k) ≠ (l, m) →
      ∀ x ∈ arcSector (v j) (v k) (mid j k) ∩ arcSector (v l) (v m) (mid l m), ‖x‖ = 1 →
        x ∈ ({v j, v k} : Set Space) ∩ {v l, v m}

/-- The cone in `0 × ℝ³` on the six arcs between four points of the sphere. -/
def tetrahedralModel (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) : Set SpaceTime :=
  {q | q.1 = 0 ∧ ∃ j k, j < k ∧ q.2 ∈ arcSector (v j) (v k) (mid j k)}

/-- The set `X` has one of the three local models of a foam at the point `q`. -/
def HasFoamModel (X : Set SpaceTime) (q : SpaceTime) : Prop :=
  HasLocalModel X q facetModel ∨
    (∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
      HasLocalModel X q (seamModel d)) ∨
    ∃ (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space),
      IsTetrahedralData v mid ∧ HasLocalModel X q (tetrahedralModel v mid)

/-- A foam from the web `K₀` to the web `K₁`, decorated with `dots`, by default none: a compact
subset of `[0, 1] × ℝ³`, equal to `{0} × K₀` and to `{1} × K₁` at the ends and a product near them,
which at each inner point has one of the three local models: a smooth surface, three half-planes
along a seam, or a tetrahedral point.  The dots are finitely many marked points on the facets.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 ; kronheimer-mrowka-tait-colorings-instanton p.2 ; kronheimer-mrowka-tait-colorings-instanton p.24
Convention: the dots are a set of points; `Foam K₀ K₁` is a foam without dots, the case in which the functor is defined first (p.24) and which the result on isotopy classes uses; the half-planes at a seam are any three distinct ones with a common boundary line. -/
@[ext]
structure Foam (K₀ K₁ : Web) (dots : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := ∅) where
  /-- The points of the foam. -/
  carrier : Set SpaceTime
  /-- A foam is compact. -/
  isCompact_carrier : IsCompact carrier
  /-- It lies in `[0, 1] × ℝ³`. -/
  subset_slab : carrier ⊆ Icc 0 1 ×ˢ univ
  /-- It is a product near the ends. -/
  exists_collar : ∃ ε > 0, ∀ (t : ℝ) (x : Space),
    (0 ≤ t → t < ε → ((t, x) ∈ carrier ↔ x ∈ K₀.carrier)) ∧
      (1 - ε < t → t ≤ 1 → ((t, x) ∈ carrier ↔ x ∈ K₁.carrier))
  /-- Inner points have the local models of a foam. -/
  model : ∀ q ∈ carrier, 0 < q.1 → q.1 < 1 → HasFoamModel carrier q
  /-- There are finitely many dots. -/
  finite_dots : dots.Finite := by exact Set.finite_empty
  /-- Each dot lies on a facet. -/
  isFacetPoint : ∀ q ∈ dots, HasLocalModel carrier q facetModel := by exact fun _ h => h.elim

/-- A local model is kept when the set is changed away from the point. -/
theorem HasLocalModel.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y S : Set E} {p : E} (h : HasLocalModel X p S) {V : Set E} (hV : IsOpen V) (hp : p ∈ V)
    (hXY : ∀ x ∈ V, x ∈ X ↔ x ∈ Y) : HasLocalModel Y p S := by
  obtain ⟨φ, hp', h0, hs, ht, hm⟩ := h
  refine ⟨φ.restr V, ⟨hp', by rwa [hV.interior_eq]⟩, h0, hs.mono inter_subset_left,
    ht.mono inter_subset_left, fun x hx => ?_⟩
  have hxV : x ∈ V := by
    have := hx.2
    rwa [hV.interior_eq] at this
  exact (hXY x hxV).symm.trans (hm x hx.1)

/-- A local model of a web gives one of its product with the line. -/
theorem HasLocalModel.line_prod {K S : Set Space} {p : Space} (h : HasLocalModel K p S) (t : ℝ) :
    HasLocalModel {q : SpaceTime | q.2 ∈ K} (t, p) {q | q.2 ∈ S} := by
  obtain ⟨φ, hp, h0, hs, ht, hm⟩ := h
  refine ⟨(Homeomorph.addRight (-t)).toOpenPartialHomeomorph.prod φ,
    ⟨mem_univ _, hp⟩, ?_, ?_, ?_, fun x hx => hm x.2 hx.2⟩
  · simp [h0]
  · exact (contDiff_fst.add contDiff_const).contDiffOn.prodMk
      (hs.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  · refine (ContDiff.contDiffOn (f := fun q : SpaceTime => q.1 + t) ?_).prodMk
      (ht.comp contDiff_snd.contDiffOn fun x hx => hx.2) |>.congr fun x _ => ?_
    · exact contDiff_fst.add contDiff_const
    · simp [Homeomorph.addRight]

/-- The product of a web with the line has the local models of a foam. -/
theorem Web.hasFoamModel_line_prod (K : Web) (t : ℝ) {p : Space} (hp : p ∈ K.carrier) :
    HasFoamModel {q : SpaceTime | q.2 ∈ K.carrier} (t, p) := by
  by_cases hv : p ∈ K.vertices
  · obtain ⟨d, h1, h2, -, h3⟩ := K.planar_vertex p hv
    exact Or.inr (Or.inl ⟨d, h1, h2, h3.line_prod t⟩)
  · exact Or.inl ((K.smooth_edge p ⟨hp, hv⟩).line_prod t)

/-- A foam model is kept when the set is changed away from the point. -/
theorem HasFoamModel.congr {X Y : Set SpaceTime} {p : SpaceTime} (h : HasFoamModel X p)
    {V : Set SpaceTime} (hV : IsOpen V) (hp : p ∈ V) (hXY : ∀ x ∈ V, x ∈ X ↔ x ∈ Y) :
    HasFoamModel Y p := by
  rcases h with h | ⟨d, h1, h2, h3⟩ | ⟨v, f, h1, h3⟩
  · exact Or.inl (h.congr hV hp hXY)
  · exact Or.inr (Or.inl ⟨d, h1, h2, h3.congr hV hp hXY⟩)
  · exact Or.inr (Or.inr ⟨v, f, h1, h3.congr hV hp hXY⟩)

namespace Foam

/-- The cylinder `[0, 1] × K`.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 ; standard -/
def cylinder (K : Web) : Foam K K where
  carrier := Icc 0 1 ×ˢ K.carrier
  isCompact_carrier := isCompact_Icc.prod K.isCompact_carrier
  subset_slab := prod_mono subset_rfl (subset_univ _)
  exists_collar := ⟨1, one_pos, fun t x =>
    ⟨fun h0 h1 => ⟨fun h => h.2, fun h => ⟨⟨h0, h1.le⟩, h⟩⟩,
      fun h0 h1 => ⟨fun h => h.2, fun h => ⟨⟨by linarith, h1⟩, h⟩⟩⟩⟩
  model q hq h0 h1 := by
    refine (K.hasFoamModel_line_prod q.1 hq.2).congr (isOpen_Ioo.prod isOpen_univ)
      (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨⟨h0, h1⟩, mem_univ _⟩ fun x hx => ?_
    exact ⟨fun h => ⟨Ioo_subset_Icc_self hx.1, h⟩, fun h => h.2⟩

/-- The affine change of time `t ↦ 2 t - c`. -/
def rescale (c : ℝ) : SpaceTime ≃ₜ SpaceTime :=
  ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight (-c))).prodCongr
    (Homeomorph.refl _)

theorem rescale_apply (c : ℝ) (q : SpaceTime) : rescale c q = (2 * q.1 + -c, q.2) := rfl

theorem rescale_symm_apply (c : ℝ) (q : SpaceTime) :
    (rescale c).symm q = (2⁻¹ * (q.1 + c), q.2) := by
  refine (rescale c).injective ?_
  rw [Homeomorph.apply_symm_apply, rescale_apply]
  exact Prod.ext (by simp) rfl

/-- A local model is carried by a change of time. -/
theorem _root_.InstantonWeb.HasLocalModel.rescale {X : Set SpaceTime} {S : Set SpaceTime}
    {p : SpaceTime} {c : ℝ} (h : HasLocalModel X (Foam.rescale c p) S) :
    HasLocalModel (Foam.rescale c ⁻¹' X) p S := by
  obtain ⟨φ, hp, h0, hs, ht, hm⟩ := h
  refine ⟨(Foam.rescale c).toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, hp⟩, h0, ?_, ?_,
    fun x hx => hm _ hx.2⟩
  · refine hs.comp ?_ fun x hx => hx.2
    exact (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      contDiff_snd).contDiffOn.congr fun x _ => rfl
  · refine ContDiff.comp_contDiffOn (g := (Foam.rescale c).symm) ?_
      (ht.mono inter_subset_left)
    have : ((Foam.rescale c).symm : SpaceTime → SpaceTime) =
        fun q => (2⁻¹ * (q.1 + c), q.2) := funext (Foam.rescale_symm_apply c)
    rw [this]
    exact (contDiff_const.mul (contDiff_fst.add contDiff_const)).prodMk contDiff_snd

/-- A foam model is carried by a change of time. -/
theorem _root_.InstantonWeb.HasFoamModel.rescale {X : Set SpaceTime} {p : SpaceTime} {c : ℝ}
    (h : HasFoamModel X (Foam.rescale c p)) : HasFoamModel (Foam.rescale c ⁻¹' X) p := by
  rcases h with h | ⟨d, h1, h2, h3⟩ | ⟨v, f, h1, h3⟩
  · exact Or.inl h.rescale
  · exact Or.inr (Or.inl ⟨d, h1, h2, h3.rescale⟩)
  · exact Or.inr (Or.inr ⟨v, f, h1, h3.rescale⟩)

variable {K₀ K₁ K₂ : Web}

/-- The composite `G ∘ F`: the foam `F` on `[0, 1/2]` and the foam `G` on `[1/2, 1]`, each
rescaled to half the time.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 -/
def stack (G : Foam K₁ K₂) (F : Foam K₀ K₁) : Foam K₀ K₂ where
  carrier := rescale 0 ⁻¹' F.carrier ∪ rescale 1 ⁻¹' G.carrier
  isCompact_carrier :=
    ((rescale 0).isCompact_preimage.2 F.isCompact_carrier).union
      ((rescale 1).isCompact_preimage.2 G.isCompact_carrier)
  subset_slab := by
    rintro q (hq | hq)
    · have := (F.subset_slab hq).1
      rw [rescale_apply, mem_Icc] at this
      exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, mem_univ _⟩
    · have := (G.subset_slab hq).1
      rw [rescale_apply, mem_Icc] at this
      exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, mem_univ _⟩
  exists_collar := by
    obtain ⟨ε, hε, hF⟩ := F.exists_collar
    obtain ⟨δ, hδ, hG⟩ := G.exists_collar
    refine ⟨min (min ε δ) 1 / 2, by positivity, fun t x => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
    · have e : min (min ε δ) 1 ≤ ε ∧ min (min ε δ) 1 ≤ 1 :=
        ⟨(min_le_left _ _).trans (min_le_left _ _), min_le_right _ _⟩
      simp only [mem_union, mem_preimage, rescale_apply]
      constructor
      · rintro (h | h)
        · exact ((hF (2 * t + -0) x).1 (by linarith) (by linarith [e.1])).1 h
        · linarith [(G.subset_slab h).1.1, e.2]
      · exact fun h => Or.inl (((hF (2 * t + -0) x).1 (by linarith) (by linarith [e.1])).2 h)
    · have e : min (min ε δ) 1 ≤ δ ∧ min (min ε δ) 1 ≤ 1 :=
        ⟨(min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
      simp only [mem_union, mem_preimage, rescale_apply]
      constructor
      · rintro (h | h)
        · linarith [(F.subset_slab h).1.2, e.2]
        · exact ((hG (2 * t + -1) x).2 (by linarith [e.1]) (by linarith)).1 h
      · exact fun h => Or.inr (((hG (2 * t + -1) x).2 (by linarith [e.1]) (by linarith)).2 h)
  model q hq h0 h1 := by
    rcases lt_trichotomy q.1 (1 / 2) with hlt | heq | hgt
    · have hF : q ∈ rescale 0 ⁻¹' F.carrier := by
        refine hq.resolve_right fun h => ?_
        linarith [(G.subset_slab h).1.1, rescale_apply 1 q ▸ (G.subset_slab h).1.1]
      refine ((F.model _ hF (by rw [rescale_apply]; linarith)
        (by rw [rescale_apply]; linarith)).rescale (c := 0) (p := q)).congr
        (isOpen_Iio.prod isOpen_univ) (V := Iio (1 / 2 : ℝ) ×ˢ univ) ⟨hlt, mem_univ _⟩
        fun x hx => ?_
      refine ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
      have e := (G.subset_slab h').1.1
      rw [rescale_apply] at e
      have : x.1 < 1 / 2 := hx.1
      linarith
    · obtain ⟨ε, hε, hF⟩ := F.exists_collar
      obtain ⟨δ, hδ, hG⟩ := G.exists_collar
      set V : Set SpaceTime :=
        Ioo (1 / 2 - min (min ε δ) 1 / 2) (1 / 2 + min (min ε δ) 1 / 2) ×ˢ univ
      have hm : (0 : ℝ) < min (min ε δ) 1 := by positivity
      have hmε : min (min ε δ) 1 ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hmδ : min (min ε δ) 1 ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
      have hm1 : min (min ε δ) 1 ≤ 1 := min_le_right _ _
      have key : ∀ x ∈ V, x ∈ rescale 0 ⁻¹' F.carrier ∪ rescale 1 ⁻¹' G.carrier ↔
          x.2 ∈ K₁.carrier := by
        rintro ⟨t, y⟩ ⟨⟨ha, hb⟩, -⟩
        simp only [mem_union, mem_preimage, rescale_apply]
        constructor
        · rintro (h | h)
          · exact ((hF (2 * t + -0) y).2 (by linarith) (F.subset_slab h).1.2).1 h
          · exact ((hG (2 * t + -1) y).1 (G.subset_slab h).1.1 (by linarith)).1 h
        · intro h
          rcases le_total t (1 / 2) with ht | ht
          · exact Or.inl (((hF (2 * t + -0) y).2 (by linarith) (by linarith)).2 h)
          · exact Or.inr (((hG (2 * t + -1) y).1 (by linarith) (by linarith)).2 h)
      have hqV : q ∈ V := ⟨⟨by rw [heq]; linarith, by rw [heq]; linarith⟩, mem_univ _⟩
      exact (K₁.hasFoamModel_line_prod q.1 ((key q hqV).1 hq)).congr
        (isOpen_Ioo.prod isOpen_univ) hqV fun x hx => (key x hx).symm
    · have hG : q ∈ rescale 1 ⁻¹' G.carrier := by
        refine hq.resolve_left fun h => ?_
        have e := (F.subset_slab h).1.2
        rw [rescale_apply] at e
        linarith
      refine ((G.model _ hG (by rw [rescale_apply]; linarith)
        (by rw [rescale_apply]; linarith)).rescale (c := 1) (p := q)).congr
        (isOpen_Ioi.prod isOpen_univ) (V := Ioi (1 / 2 : ℝ) ×ˢ univ) ⟨hgt, mem_univ _⟩
        fun x hx => ?_
      refine ⟨Or.inr, fun h => h.resolve_left fun h' => ?_⟩
      have e := (F.subset_slab h').1.2
      rw [rescale_apply] at e
      have : 1 / 2 < x.1 := hx.1
      linarith

/-- The slab `[0, 1] × ℝ³`. -/
def slab : Set SpaceTime := Icc 0 1 ×ˢ univ

/-- Two foams between the same webs are isotopic: a smooth family of diffeomorphisms of
`[0, 1] × ℝ³`, each the identity on the boundary, starts at the identity and at time one carries
the first foam onto the second.

See more: kronheimer-mrowka-tait-colorings-instanton p.27 ; standard -/
def IsIsotopic (F F' : Foam K₀ K₁) : Prop :=
  ∃ h k : ℝ × SpaceTime → SpaceTime, ContDiffOn ℝ ∞ h (univ ×ˢ slab) ∧
    ContDiffOn ℝ ∞ k (univ ×ˢ slab) ∧
    (∀ s, MapsTo (fun q => h (s, q)) slab slab ∧ MapsTo (fun q => k (s, q)) slab slab ∧
      ∀ q ∈ slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
        (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q)) ∧
    (∀ q ∈ slab, h (0, q) = q) ∧ (fun q => h (1, q)) '' F.carrier = F'.carrier

end Foam

end InstantonWeb
