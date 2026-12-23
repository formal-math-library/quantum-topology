/-
A tube across the seam of a glued bordism at one marked point.
-/
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DGGPR.Operations.Gluing.FaceGerms
import Canon.Lemmas.CGP.GluingExists.Joint

/-!
# Joints

A graph near an end, carried to one half of the bicollar of a glued bordism, is the figure over
the marked points.  At a marked point of the middle surface the germs of the two graphs are
joined by a tube around a moving framed point.

## Main definitions

* `DGGPR.Gluing.Joint`: the tube with what is known of it.
* `DGGPR.Gluing.Joint.map`: its map into the glued bordism.

## Main results

* `DGGPR.Gluing.exists_joint`: tubes exist.
* `DGGPR.Gluing.FaceGerm.image_eq_coreFigure`: the figure over a marked point.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory Set Filter Manifold
open CGP (nearLevel mem_nearLevel_iff convex_nearLevel isOpen_nearLevel)
open CGP.GluingExists (retract retractPoint retract_retract hasFDerivAt_retract lift
  isLocalDiffeomorphAt_lift preservesAt_of_area_pos area exists_height exists_tube collarPart)

noncomputable section

universe v u

namespace DGGPR.Gluing

section Side

variable {C : Type u} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- **Pushing from a slab.**  A map which near a retracted point is a map composed with the
inverse retraction pushes the retracted point to the image of the point. -/
theorem pushPoint_retract {f φ : ℝ × ℝ × ℝ → X} {k b : ℝ} (hk : k ≠ 0)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f z.1)
    (h : φ =ᶠ[𝓝 (retract k b z.1)] f ∘ retract k⁻¹ (-(b / k))) :
    pushPoint φ (retractPoint k b z) = pushPoint f z := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_retract k⁻¹ (-(b / k)) (retract k b z.1)
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f
      (retract k⁻¹ (-(b / k)) (retract k b z.1)) := by
    rw [retract_retract hk]; exact hf
  have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (retract k b z.1) (retract k 0 v) :
      EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f z.1 v := by
    intro v
    rw [h.mfderiv_eq, mfderiv_comp _ hf' hL.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hL.fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (retract k⁻¹ (-(b / k)) (retract k b z.1))
      (L (retract k 0 v)) = _
    have e : L (retract k 0 v) = v := by
      rw [hLv]
      simpa using retract_retract hk 0 v
    rw [e, retract_retract hk]
  have hp : φ (retract k b z.1) = f z.1 := by
    rw [h.self_of_nhds, Function.comp_apply, retract_retract hk]
  exact figurePoint_ext hp (hd _) (hd _) _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  {c : EuclideanHalfSpace 1 × F.carrier → Y} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y}
  {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}

namespace FaceGerm

variable (G : FaceGerm c N φ top a p) {Ψ : ℝ × F.carrier → X} {j : Y → X}
  (hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j (c (halfLineMk u, y)) = Ψ (-outward top * u, y))

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hjc in
/-- Near the face the map is the bicollar on the germ. -/
theorem eventuallyEq_side {q : ℝ × ℝ} {z : ℝ} (hq : q ∈ G.dom)
    (hz : z ∈ nearLevel top G.width) :
    j ∘ φ =ᶠ[𝓝 ((q.1, q.2, z) : ℝ × ℝ × ℝ)]
      fun x => Ψ (-outward top * G.height x.2.2, G.map (x.1, x.2.1)) := by
  have hq' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (q.1, q.2, z), (x.1, x.2.1) ∈ G.dom :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem (G.isOpen_dom.mem_nhds hq)
  have hz' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (q.1, q.2, z), x.2.2 ∈ nearLevel top G.width :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem
      ((isOpen_nearLevel top G.width).mem_nhds hz)
  filter_upwards [hq', hz'] with x h1 h2
  show j (φ x) = _
  have e := (G.product _ h1 _ h2).2
  rw [show ((x.1, x.2.1).1, (x.1, x.2.1).2, x.2.2) = x from rfl] at e
  rw [e, hjc _ (G.height_pos _ h2).le]

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hjc in
/-- **The lift of a germ preserves orientation.** -/
theorem preservesAt_lift (hΨ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ Ψ)
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {z : ℝ} (hz : z ∈ nearLevel top G.width)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (j ∘ φ) (a.1.1, a.1.2, z)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ G.map) (a.1.1, a.1.2, -outward top * G.height z) := by
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, -outward top * G.height x.2.2)
  set x : ℝ × ℝ × ℝ := (a.1.1, a.1.2, z)
  have hh : DifferentiableAt ℝ G.height x.2.2 :=
    (G.contDiffOn_height.contDiffAt ((isOpen_nearLevel top G.width).mem_nhds hz)).differentiableAt
      (by simp)
  have hT : HasFDerivAt T _ x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hasFDerivAt_snd).prodMk
      ((hh.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)).const_mul
        (-outward top)))
  have hTp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T x := by
    refine preservesAt_of_area_pos (A₁ := (1, 0)) (A₂ := (0, 1)) ?_ ?_ (by simp [area]) ?_ <;>
      simp [hT.fderiv]
    simpa using G.height_deriv z hz
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := T) (ψ := lift Ψ G.map) (w := x)
    hTp (hp.congr_of_eventuallyEq (G.eventuallyEq_side hjc G.mem_dom hz))
    ((isLocalDiffeomorphAt_lift hΨ G.isOpen_dom G.contMDiffOn_map G.mem_dom G.bijective_map
      (-outward top * G.height z)).mdifferentiableAt (by simp))
    hT.differentiableAt.mdifferentiableAt

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B}
  (hvert : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ nearLevel top G.width,
    D.strand ρ s = (a.1.1, a.1.2, z) → D.IsVerticalAt top ρ s)
  (hcover : ∀ z ∈ nearLevel top G.width, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
    D.strand ρ s = (a.1.1, a.1.2, z))
  (ha : a ∈ (if top then B else A).pts) (hcol : a.2.2.1 = p.colour) (hpos : a.2.2.2 = p.positive)

omit [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hvert hcover ha hcol hpos in
/-- The vertical vectors over the point, at any scale, are vectors of the figure. -/
theorem vertical_mem {z : ℝ} (hz : z ∈ nearLevel top G.width) {t : ℝ} (ht : 0 < t) :
    ((((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ), (t * outward p.positive) • ((0, 0, 1) : ℝ × ℝ × ℝ),
      ((a.2.1.1, a.2.1.2, 0) : ℝ × ℝ × ℝ), p.colour) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ D.figure.1 := by
  obtain ⟨ρ, s, hs, e⟩ := hcover z hz
  obtain ⟨b, hb, ex, ey, hf, hc, k, hk, hsgn⟩ := hvert ρ s hs z hz e
  obtain rfl : b = a := (if top then B else A).position_injective b hb a ha (by
    rw [e] at ex ey
    exact Prod.ext ex.symm ey.symm)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hsgn
  refine ⟨ρ, s, hs, t / |k|, div_pos ht (abs_pos.2 hk0), 1, one_pos, 0, ?_⟩
  rw [e, hf, hk, hc, hcol, one_smul, zero_smul, add_zero]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and, and_true]
  rw [hpos] at hsgn
  have hpk : (t / |k| * outward (D.graph.dir ρ)) * k = t * outward p.positive := by
    rcases lt_or_gt_of_ne hk0 with h | h <;> cases hp : p.positive <;>
      cases hd : D.graph.dir ρ <;>
      simp [outward, abs_of_neg, abs_of_pos, hp, hd, h] at hsgn ⊢ <;>
      first | linarith | field_simp
  exact hpk.symm

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
include hvert hcover ha hcol hpos hjc in
/-- **The figure over a marked point.** -/
theorem image_eq_coreFigure {z : ℝ} (hz : z ∈ nearLevel top G.width)
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
      (-outward top * G.height z, p.pt))
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ φ) (a.1.1, a.1.2, z)) :
    pushPoint (j ∘ φ) '' {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
      coreFigure Ψ p (-outward top * G.height z) := by
  have hh := G.contDiffOn_height.contDiffAt ((isOpen_nearLevel top G.width).mem_nhds hz)
  refine image_at_core (γ := fun _ => a.1) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := fun t => -outward top * G.height t) (g := G.map) (ν := a.2.1) (a := a.1)
    (v := a.2.1) D hΨ hd
    (G.eventuallyEq_side hjc G.mem_dom hz) (by fun_prop)
    ((G.contMDiffOn_map.contMDiffAt (G.isOpen_dom.mem_nhds G.mem_dom)).mdifferentiableAt (by simp))
    ((hh.differentiableAt (by simp)).const_mul _) ?_ (hasDerivAt_const _ _)
    (Eventually.of_forall fun _ => rfl) ?_ G.map_eq G.mfderiv_map ?_
  · rw [deriv_const_mul _ (hh.differentiableAt (by simp))]
    simpa using G.height_deriv z hz
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _ (a.1.1, a.1.2, z) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · have := G.vertical_mem hvert hcover ha hcol hpos hz one_pos
    rw [one_mul] at this
    simpa using this

end FaceGerm

end Side

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂} {hP : P.nhd.Nonempty} {hQ : Q.nhd.Nonempty}
  {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C S.surface}

/-- **A joint** of two germs at a marked point: a height, disc coordinates on a neighbourhood
`dom` of the segment of a moving point, and what is known of the map they give. -/
structure Joint (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
    (G : FaceGerm W₁.outCollar P.nhd (P.chart hP) true a p)
    (G' : FaceGerm W₂.inCollar Q.nhd (Q.chart hQ) false a' p)
    (γ ν : ℝ → ℝ × ℝ) (ε : ℝ) (D : Set (ℝ × ℝ × ℝ)) (O : Set S.surface.carrier) where
  /-- The parameter of the bicollar as a function of the height. -/
  level : ℝ → ℝ
  /-- The disc coordinates. -/
  coord : ℝ × ℝ × ℝ → ℝ × ℝ
  /-- The neighbourhood. -/
  dom : Set (ℝ × ℝ × ℝ)
  /-- The lower end of the segment. -/
  lo : ℝ
  /-- The upper end of the segment. -/
  hi : ℝ
  isOpen_dom : IsOpen dom
  dom_subset : dom ⊆ D ∩ openCube
  contDiff_level : ContDiff ℝ ∞ level
  level_deriv : ∀ z, 0 < deriv level z
  lo_lt : lo < 1 / 4
  lt_hi : 1 / 2 < hi
  level_lo : level lo < -ε
  level_hi : ε < level hi
  core_mem : ∀ z ∈ Icc lo hi, ((γ z).1, (γ z).2, z) ∈ dom
  contDiffOn_coord : ContDiffOn ℝ ∞ coord dom
  coord_core : ∀ z, coord ((γ z).1, (γ z).2, z) = a.1 ∧
    fderiv ℝ coord ((γ z).1, (γ z).2, z) ((ν z).1, (ν z).2, 0) = a.2.1
  coord_mem : ∀ x ∈ dom, coord x ∈ G.dom ∧ G.map (coord x) ∈ O
  lt_of_level_lt : ∀ x ∈ dom, level x.2.2 < -ε → x.2.2 < 1 / 4
  lt_of_lt_level : ∀ x ∈ dom, ε < level x.2.2 → 1 / 2 < x.2.2
  low : ∀ x ∈ dom, x.2.2 < 1 / 4 → 4 * x.2.2 ∈ nearLevel true G.width ∧
    coord x = (x.1, x.2.1) ∧
    ((level x.2.2 < -ε ∨ ε < G.height (4 * x.2.2)) → level x.2.2 = -G.height (4 * x.2.2))
  high : ∀ x ∈ dom, 1 / 2 < x.2.2 → 2 * x.2.2 - 1 ∈ nearLevel false G'.width ∧
    (x.1, x.2.1) ∈ G'.dom ∧ G.map (coord x) = G'.map (x.1, x.2.1) ∧
    ((ε < level x.2.2 ∨ ε < G'.height (2 * x.2.2 - 1)) →
      level x.2.2 = G'.height (2 * x.2.2 - 1))
  injOn : InjOn (fun x => bicollar W₁ W₂ j₁ j₂ (level x.2.2, G.map (coord x))) dom
  smooth : ∀ x ∈ dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun x => bicollar W₁ W₂ j₁ j₂ (level x.2.2, G.map (coord x))) x ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt X.orientation
      (fun x => bicollar W₁ W₂ j₁ j₂ (level x.2.2, G.map (coord x))) x

variable {G : FaceGerm W₁.outCollar P.nhd (P.chart hP) true a p}
  {G' : FaceGerm W₂.inCollar Q.nhd (Q.chart hQ) false a' p}
  {γ ν : ℝ → ℝ × ℝ} {ε : ℝ} {D : Set (ℝ × ℝ × ℝ)} {O : Set S.surface.carrier}

namespace Joint

variable (J : Joint j₁ j₂ G G' γ ν ε D O)

/-- The map of a joint. -/
def map (x : ℝ × ℝ × ℝ) : X.carrier :=
  bicollar W₁ W₂ j₁ j₂ (J.level x.2.2, G.map (J.coord x))

/-- The bicollar parameter is strictly increasing. -/
theorem strictMono_level : StrictMono J.level :=
  strictMono_of_deriv_pos J.level_deriv

/-- **Below the seam** and away from a small part of the collar a joint is the first embedding in
the lowest quarter. -/
theorem map_eq_left (hε : 0 ≤ ε) {x : ℝ × ℝ × ℝ} (hx : x ∈ J.dom) (hz : x.2.2 < 1 / 4)
    (h : J.level x.2.2 < -ε ∨
      P.chart hP (x.1, x.2.1, 4 * x.2.2) ∉ collarPart W₁.outCollar ε) :
    J.map x = j₁ (P.chart hP (x.1, x.2.1, 4 * x.2.2)) ∧
      ((x.1, x.2.1, 4 * x.2.2) : ℝ × ℝ × ℝ) ∈ P.nhd ∩ openCube ∧
      P.chart hP (x.1, x.2.1, 4 * x.2.2) ∉ collarPart W₁.outCollar ε := by
  obtain ⟨hn, hA, hl⟩ := J.low x hx hz
  have hd : (x.1, x.2.1) ∈ G.dom := hA ▸ (J.coord_mem x hx).1
  obtain ⟨hmem, hc⟩ := G.product _ hd _ hn
  have hk : ε < G.height (4 * x.2.2) := by
    rcases h with h | h
    · linarith [hl (Or.inl h)]
    · refine not_le.1 fun hle => h ⟨(halfLineMk (G.height (4 * x.2.2)), G.map (x.1, x.2.1)), ?_,
        hc.symm⟩
      show halfLineCoord (halfLineMk _) ≤ ε
      rwa [halfLineCoord_mk_of_nonneg (G.height_pos _ hn).le]
  have he := hl (Or.inr hk)
  refine ⟨?_, ⟨hmem, G.dom_subset hd, hn.1⟩, ?_⟩
  · rw [map, bicollar_of_nonpos (by rw [he]; linarith [G.height_pos _ hn]) _, hA, he, neg_neg]
    exact congrArg j₁ hc.symm
  · rintro ⟨q, hq, e⟩
    have := W₁.injective_outCollar (e.trans hc)
    subst this
    rw [mem_ofPred_eq, halfLineCoord_mk_of_nonneg (G.height_pos _ hn).le] at hq
    linarith

/-- **Above the seam** and away from a small part of the collar a joint is the second embedding
in the upper half. -/
theorem map_eq_right (hε : 0 ≤ ε) {x : ℝ × ℝ × ℝ} (hx : x ∈ J.dom) (hz : 1 / 2 < x.2.2)
    (h : ε < J.level x.2.2 ∨
      Q.chart hQ (x.1, x.2.1, 2 * x.2.2 - 1) ∉ collarPart W₂.inCollar ε) :
    J.map x = j₂ (Q.chart hQ (x.1, x.2.1, 2 * x.2.2 - 1)) ∧
      ((x.1, x.2.1, 2 * x.2.2 - 1) : ℝ × ℝ × ℝ) ∈ Q.nhd ∩ openCube ∧
      Q.chart hQ (x.1, x.2.1, 2 * x.2.2 - 1) ∉ collarPart W₂.inCollar ε := by
  obtain ⟨hn, hd, hg, hl⟩ := J.high x hx hz
  obtain ⟨hmem, hc⟩ := G'.product _ hd _ hn
  have hk : ε < G'.height (2 * x.2.2 - 1) := by
    rcases h with h | h
    · linarith [hl (Or.inl h)]
    · refine not_le.1 fun hle => h ⟨(halfLineMk (G'.height (2 * x.2.2 - 1)),
        G'.map (x.1, x.2.1)), ?_, hc.symm⟩
      show halfLineCoord (halfLineMk _) ≤ ε
      rwa [halfLineCoord_mk_of_nonneg (G'.height_pos _ hn).le]
  have he := hl (Or.inr hk)
  refine ⟨?_, ⟨hmem, G'.dom_subset hd, hn.1⟩, ?_⟩
  · rw [map, BordismB.bicollar_of_pos (by rw [he]; linarith) _, hg, he]
    exact congrArg j₂ hc.symm
  · rintro ⟨q, hq, e⟩
    have := W₂.injective_inCollar (e.trans hc)
    subst this
    rw [mem_ofPred_eq, halfLineCoord_mk_of_nonneg (G'.height_pos _ hn).le] at hq
    linarith

end Joint

/-- **Joints exist.** -/
theorem exists_joint (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) (hε : 0 < ε)
    (hGε : ∃ z ∈ nearLevel true G.width, ε < G.height z)
    (hG'ε : ∃ z ∈ nearLevel false G'.width, ε < G'.height z)
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hν0 : ∀ z, ν z ≠ 0)
    (hγs : ∀ z, γ z ∈ openSquare) (hlow : ∀ z ≤ (1 / 4 : ℝ), γ z = a.1 ∧ ν z = a.2.1)
    (hhigh : ∀ z, (1 / 2 : ℝ) ≤ z → γ z = a'.1 ∧ ν z = a'.2.1)
    (hD : IsOpen D) (hγD : ∀ z, ((γ z).1, (γ z).2, z) ∈ D)
    (hO : IsOpen O) (hpO : p.pt ∈ O) :
    Nonempty (Joint j₁ j₂ G G' γ ν ε D O) := by
  set Ψ := bicollar W₁ W₂ j₁ j₂
  have hΨ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ Ψ :=
    hg.isLocalDiffeomorph_bicollar
  obtain ⟨l, a₀, τ₀, τ₃, b₀, hl, hl', ha₀, hτ₀, hτ₃, hb₀, hlo, hhi, hF, hQ', hex₁, hex₂, hl₁,
    hl₂⟩ := exists_height hε G.contDiffOn_height G.height_deriv G.height_small hGε
      G'.contDiffOn_height G'.height_deriv G'.height_small hG'ε
  have hjc₁ : ∀ u : ℝ, 0 ≤ u → ∀ y,
      j₁ (W₁.outCollar (halfLineMk u, y)) = Ψ (-outward true * u, y) := fun u hu y => by
    show _ = bicollar W₁ W₂ j₁ j₂ _
    rw [show -outward true * u = -u by simp [outward], bicollar_of_nonpos (by linarith), neg_neg]
  have hjc₂ : ∀ u : ℝ, 0 ≤ u → ∀ y,
      j₂ (W₂.inCollar (halfLineMk u, y)) = Ψ (-outward false * u, y) := fun u hu y => by
    show _ = bicollar W₁ W₂ j₁ j₂ _
    rw [show -outward false * u = u by simp [outward], hg.bicollar_of_nonneg hu]
  obtain ⟨z₁, hz₁, -⟩ := G.height_small 1 one_pos
  obtain ⟨z₂, hz₂, -⟩ := G'.height_small 1 one_pos
  have hp₁ := (G.product _ G.mem_dom z₁ hz₁).1
  have hp₂ := (G'.product _ G'.mem_dom z₂ hz₂).1
  have hn₁ : P.chart hP (a.1.1, a.1.2, z₁) ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
    rw [BordismB.IsGluing.mem_outSeam_iff]
    rintro ⟨y, hy⟩
    exact P.chart_ne_outEnd hP hp₁ y hy
  have hn₂ : Q.chart hQ (a'.1.1, a'.1.2, z₂) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
    rw [BordismB.IsGluing.mem_inSeam_iff]
    rintro ⟨y, hy⟩
    exact Q.chart_ne_inEnd hQ hp₂ y hy
  have ho := G.preservesAt_lift hjc₁ hΨ hz₁ ((hg.preservesAt_left _ hn₁).comp
    (P.preservesAt_chart hP _ hp₁) ((hg.isLocalDiffeomorphAt_left _ hn₁).mdifferentiableAt
      (by simp)) (((P.contMDiffOn_chart hP).contMDiffAt
        (P.isOpen_nhd.mem_nhds hp₁)).mdifferentiableAt (by simp)))
  have ho' := G'.preservesAt_lift hjc₂ hΨ hz₂ ((hg.preservesAt_right _ hn₂).comp
    (Q.preservesAt_chart hQ _ hp₂) ((hg.isLocalDiffeomorphAt_right _ hn₂).mdifferentiableAt
      (by simp)) (((Q.contMDiffOn_chart hQ).contMDiffAt
        (Q.isOpen_nhd.mem_nhds hp₂)).mdifferentiableAt (by simp)))
  obtain ⟨A, V, hV, hcore, hAs, hA, hAc, hAd⟩ := exists_tube (g := G.map) (g' := G'.map)
    (v := a.2.1) (v' := a'.2.1) hΨ G.isOpen_dom G.contMDiffOn_map G.mem_dom G.bijective_map
    G'.isOpen_dom G'.contMDiffOn_map G'.mem_dom G'.bijective_map (G'.map_eq.trans G.map_eq.symm)
    (G'.mfderiv_map.trans G.mfderiv_map.symm) ho ho' hγ hν hν0
    (show (1 / 4 : ℝ) < 1 / 2 by norm_num) hlow hhigh hl hl'
  set f : ℝ × ℝ × ℝ → X.carrier := fun x => Ψ (l x.2.2, G.map (A x)) with hf
  set core : ℝ → ℝ × ℝ × ℝ := fun z => ((γ z).1, (γ z).2, z)
  have hcc : Continuous core := by
    have := hγ.continuous
    fun_prop
  have hinj : InjOn f (core '' Icc τ₀ τ₃) := by
    rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ e
    have e' := congrArg Prod.fst (hg.injective_bicollar e)
    exact congrArg core ((strictMono_of_deriv_pos hl').injective e')
  obtain ⟨U, hU, hUi⟩ := hinj.exists_mem_nhdsSet (isCompact_Icc.image hcc)
    (by
      rintro _ ⟨z, -, rfl⟩
      exact (hAd _ (hcore z)).1.contMDiffAt.continuousAt)
    (by
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨Φ, hΦ, he⟩ := (hAd _ (hcore z)).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, Φ.toPartialEquiv.injOn.congr he.symm⟩)
  have hAO : IsOpen (V ∩ (fun x => G.map (A x)) ⁻¹' O) :=
    ((G.contMDiffOn_map.continuousOn.comp hAs.continuousOn fun x hx => (hA x hx).2.2)
      |>.isOpen_inter_preimage hV hO)
  refine ⟨{
    level := l
    coord := A
    dom := (V ∩ (fun x => G.map (A x)) ⁻¹' O) ∩ interior U ∩
      (D ∩ openCube ∩ {x | x.2.2 ∈ Ioo a₀ b₀})
    lo := τ₀
    hi := τ₃
    isOpen_dom := (hAO.inter isOpen_interior).inter ((hD.inter isOpen_openCube).inter
      (isOpen_Ioo.preimage (by fun_prop)))
    dom_subset := fun x hx => hx.2.1
    contDiff_level := hl
    level_deriv := hl'
    lo_lt := hτ₀
    lt_hi := hτ₃
    level_lo := hlo
    level_hi := hhi
    core_mem := fun z hz => ?_
    contDiffOn_coord := hAs.mono fun x hx => hx.1.1.1
    coord_core := hAc
    coord_mem := fun x hx => ⟨(hA x hx.1.1.1).2.2, hx.1.1.2⟩
    lt_of_level_lt := fun x hx h => hex₁ _ hx.2.2 h
    lt_of_lt_level := fun x hx h => hex₂ _ hx.2.2 h
    low := fun x hx hz => ⟨hF _ ⟨hx.2.2.1, hz⟩, (hA x hx.1.1.1).1 hz.le,
      hl₁ _ ⟨hx.2.2.1, hz⟩⟩
    high := fun x hx hz => ⟨hQ' _ ⟨hz, hx.2.2.2⟩, ((hA x hx.1.1.1).2.1 hz.le).1,
      ((hA x hx.1.1.1).2.1 hz.le).2, hl₂ _ ⟨hz, hx.2.2.2⟩⟩
    injOn := hUi.mono fun x hx => interior_subset hx.1.2
    smooth := fun x hx => hAd x hx.1.1.1 }⟩
  have hzI : z ∈ Ioo a₀ b₀ := ⟨ha₀.trans_le hz.1, hz.2.trans_lt hb₀⟩
  refine ⟨⟨⟨hcore z, ?_⟩, ?_⟩, ⟨hγD z, hγs z, ?_⟩, hzI⟩
  · show G.map (A _) ∈ O
    rw [(hAc z).1, G.map_eq]
    exact hpO
  · exact subset_interior_iff_mem_nhdsSet.2 hU (mem_image_of_mem core hz)
  · show z ∈ Ioo (0 : ℝ) 1
    constructor
    · rcases lt_or_ge z (1 / 4) with h | h
      · linarith [(hF z ⟨hzI.1, h⟩).1.1]
      · linarith
    · rcases lt_or_ge (1 / 2) z with h | h
      · linarith [(hQ' z ⟨h, hzI.2⟩).1.2]
      · linarith

end DGGPR.Gluing

end
