/-
The diagram of one coupon with graph-like legs.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# A coupon with graph-like legs

A square with legs that are graphs over the height above it, ordered in the second coordinate and
vertical near the top face, is a diagram.  The convex combinations with the straight legs of the
drawing of the coupon stay of this kind, so the diagram deforms to the drawing.

## Main results

* `SkeinStructure.GraphBasis.exists_legDiagram`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonDiagramB (rowY rowEnd legStep square)
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Smooth legs over the row: graphs over the height in order, attached across the base of the
square and vertical over their points near the top face. -/
private structure IsLegs (Y : FreeMonoidalCategory (C × Bool))
    (a b σ : Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (a j) ∧ ContDiff ℝ ∞ (b j) ∧ ContDiff ℝ ∞ (σ j)
  attach : ∀ j, a j (2 / 3) = 1 / 2 ∧ deriv (a j) (2 / 3) = 0 ∧
    b j (2 / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  mem : ∀ j, ∀ z ∈ Icc (2 / 3 : ℝ) 1, a j z ∈ Ioo (0 : ℝ) 1 ∧ b j z ∈ Ioo (0 : ℝ) 1
  order : ∀ z ∈ Icc (2 / 3 : ℝ) 1, StrictMono fun j => b j z
  vertical : ∃ δ > 0, ∀ j, ∀ z ∈ Icc (1 - δ) 1, a j z = 1 / 2 ∧ b j z = rowY Y j ∧ σ j z = 0

variable {Y : FreeMonoidalCategory (C × Bool)} {a b σ : Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ}

/-- The graph of a coupon with legs on its top base alone. -/
private def legGraph (Y : FreeMonoidalCategory (C × Bool)) : RibbonGraphB where
  ribbons := (RibbonDiagramB.ends Y).length
  coupons := 1
  dir r := (rowEnd Y r).2
  annular _ := false
  legs _ top := if top then List.ofFn fun r => (r, false) else []
  legs_nodup _ top := by
    cases top
    · exact List.nodup_nil
    · exact List.nodup_ofFn.2 fun i j h => by simpa using h
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim (α := Fin 1) c c']
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of the leg graph are the lower ends of its ribbons. -/
private theorem mem_legs_legGraph {c : Fin (legGraph Y).coupons} {top : Bool}
    {x : Fin (legGraph Y).ribbons × Bool} :
    x ∈ (legGraph Y).legs c top ↔ top = true ∧ x.2 = false := by
  obtain ⟨r, e⟩ := x
  cases top
  · exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 Bool.false_ne_true⟩
  · exact List.mem_ofFn.trans
      ⟨fun ⟨i, hi⟩ => ⟨rfl, (congrArg Prod.snd hi).symm⟩,
        fun ⟨_, he⟩ => ⟨r, Prod.ext rfl he.symm⟩⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The free ends of the leg graph are the upper ends of its ribbons. -/
private theorem eq_true_of_isFree {x : Fin (legGraph Y).ribbons × Bool}
    (hx : (legGraph Y).IsFree x) : x.2 = true := by
  obtain ⟨r, _ | _⟩ := x
  · exact absurd (mem_legs_legGraph.2 ⟨rfl, rfl⟩) (hx.2 (0 : Fin 1) true)
  · rfl

/-- The colours of the coupon with legs. -/
private def legColouring (e : RibbonDiagramB.obj .unit ⟶ RibbonDiagramB.obj Y) :
    (legGraph Y).Colouring C where
  ribbon r := (rowEnd Y r).1
  coupon _ := ((RibbonDiagramB.rowIso .unit).hom ≫ e ≫ (RibbonDiagramB.rowIso Y).inv) ≫
    eqToHom (by
      simp only [baseColour, legGraph, if_true, List.map_ofFn]
      rw [RibbonDiagramB.endObjs_eq_map, ← List.ofFn_getElem_eq_map]
      congr 2
      funext j
      show _ = if ((false == (rowEnd Y j).2) == false) = true then (rowEnd Y j).1
        else (rowEnd Y j).1ᘁ
      show RibbonDiagramB.signedObj (rowEnd Y j) = _
      generalize rowEnd Y j = x
      rcases x with ⟨V, _ | _⟩ <;> rfl)

/-- The curve of a leg over the height `2 / 3 + s / 3`. -/
private def legStrand (a b : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (a ((2 + s) / 3), b ((2 + s) / 3), (2 + s) / 3)

/-- The velocity of a leg strand. -/
private theorem deriv_legStrand {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (s : ℝ) :
    deriv (legStrand a b) s =
      (1 / 3 : ℝ) • (deriv a ((2 + s) / 3), deriv b ((2 + s) / 3), (1 : ℝ)) := by
  have hz : HasDerivAt (fun s : ℝ => (2 + s) / 3) (1 / 3) s := by
    simpa using ((hasDerivAt_id s).const_add 2).div_const 3
  have h := (((ha.differentiable (by simp) _).hasDerivAt.comp s hz).prodMk
    (((hb.differentiable (by simp) _).hasDerivAt.comp s hz).prodMk hz))
  refine h.deriv.trans ?_
  simp only [Prod.smul_mk, smul_eq_mul, mul_comm (1 / 3 : ℝ), one_mul]

/-- The heights of a leg strand lie between `2 / 3` and `1`. -/
private theorem height_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 + s) / 3 ∈ Icc (2 / 3 : ℝ) 1 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The diagram of a coupon with legs. -/
private def legDiagram (e : RibbonDiagramB.obj .unit ⟶ RibbonDiagramB.obj Y)
    (h : IsLegs Y a b σ) :
    Diagram (RibbonDiagramB.boundary .unit) (RibbonDiagramB.boundary Y) where
  graph := legGraph Y
  colouring := legColouring e
  strand r := legStrand (a r) (b r)
  framing r s := (1, σ r ((2 + s) / 3), 0)
  plaque _ := square
  boundary_covered := by
    intro top p hp
    cases top
    · obtain ⟨j, -⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 hp
      exact j.elim0
    · obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 hp
      obtain ⟨δ, hδ, hv⟩ := h.vertical
      refine ⟨(j, true), ⟨rfl, fun c top hm => by simp [mem_legs_legGraph] at hm⟩, ?_⟩
      obtain ⟨h1, h2, -⟩ := hv j 1 ⟨by linarith, le_rfl⟩
      simp [legStrand, level, show ((2 : ℝ) + 1) / 3 = 1 by norm_num, h1, h2]
  plaque_upward _ q _ := by
    rw [RibbonDiagramB.square_eq_flatPlaque, fderiv_flatPlaque]
    norm_num
  strand_contDiff r := by
    obtain ⟨ha, hb, -⟩ := h.smooth r
    unfold legStrand
    exact (ha.comp (by fun_prop)).prodMk ((hb.comp (by fun_prop)).prodMk (by fun_prop))
  framing_contDiff r :=
    contDiff_const.prodMk (((h.smooth r).2.2.comp (by fun_prop)).prodMk contDiff_const)
  plaque_contDiff _ := by
    rw [RibbonDiagramB.square_eq_flatPlaque]
    exact contDiff_flatPlaque _ _ _
  framing_independent r s _ := by
    rw [deriv_legStrand (h.smooth r).1 (h.smooth r).2.1, LinearIndependent.pair_iff]
    intro x y hxy
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
      Prod.mk_eq_zero] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    have hx : x = 0 := by linarith
    subst hx
    exact ⟨rfl, by simpa using h1⟩
  plaque_immersion _ q _ := by
    rw [RibbonDiagramB.square_eq_flatPlaque]
    exact fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic _ hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs _ hss := by
    have h3 : (2 + s) / 3 = (2 + s') / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hss
    obtain rfl : s = s' := by linarith
    exact ⟨(h.order _ (height_mem hs)).injective
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hss), .inl rfl⟩
  plaque_injective c c' q q' _ _ hq := by
    rw [RibbonDiagramB.square_eq_flatPlaque] at hq
    exact ⟨Subsingleton.elim (α := Fin 1) c c',
      flatPlaque_injective _ (by norm_num) (by norm_num) hq⟩
  strand_plaque r c s q hs hq hsq := by
    have h3 : (2 + s) / 3 = 1 / 3 + q.2 / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hsq
    refine ⟨false, true, mem_legs_legGraph.2 ⟨rfl, rfl⟩, ?_, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false]
      linarith [hs.1, hq.2.2]
    · simp only [level, if_true]
      linarith [hs.1, hq.2.2]
  legs_attached c top := by
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, fun _ hx => absurd hx
        List.not_mem_nil, List.Forall₂.nil⟩
    · refine ⟨List.ofFn fun j => 2 * (b j (2 / 3) - 1 / 4), ?_, ?_,
        RibbonDiagramB.forall₂_ofFn fun j => ?_⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        intro i j hij
        have : b i (2 / 3) < b j (2 / 3) := h.order (2 / 3) ⟨le_rfl, by norm_num⟩ hij
        linarith
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        obtain ⟨h1, h2⟩ := (h.attach j).2.2
        constructor <;> linarith
      · obtain ⟨ha, hda, -⟩ := h.attach j
        have h0 : ((2 : ℝ) + 0) / 3 = 2 / 3 := by norm_num
        rw [RibbonDiagramB.square_eq_flatPlaque]
        refine ⟨?_, ⟨2 * deriv (b j) (2 / 3) / 3, 1, one_pos, ?_⟩, ?_⟩
        · simp only [legStrand, level, Bool.false_eq_true, if_false, if_true, h0, ha, flatPlaque]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · ring
          · norm_num
        · rw [fderiv_flatPlaque, fderiv_flatPlaque,
            deriv_legStrand (h.smooth j).1 (h.smooth j).2.1]
          simp only [level, outward, Bool.false_eq_true, if_false, if_true, h0, hda,
            Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
          ring
        · rw [fderiv_flatPlaque, fderiv_flatPlaque]
          simp [det3]
  strand_mem_openCube r s hs hfree := by
    have hne : s ≠ 1 := by
      simpa [level] using hfree true ⟨rfl, fun c top hm => by simp [mem_legs_legGraph] at hm⟩
    obtain ⟨h1, h2⟩ := h.mem r _ (height_mem hs)
    have hlt : s < 1 := lt_of_le_of_ne hs.2 hne
    exact ⟨⟨h1, h2⟩, by show (0 : ℝ) < (2 + s) / 3; linarith [hs.1],
      by show (2 + s) / 3 < (1 : ℝ); linarith⟩
  plaque_mem_openCube _ q hq := by
    rw [RibbonDiagramB.square_eq_flatPlaque]
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      norm_num
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      norm_num
  free_end := by
    rintro ⟨r, e'⟩ hx
    obtain rfl : e' = true := eq_true_of_isFree hx
    obtain ⟨δ, hδ, hv⟩ := h.vertical
    obtain ⟨h1, h2, h3⟩ := hv r 1 ⟨by linarith, le_rfl⟩
    refine ⟨true, _, (RibbonDiagramB.mem_boundary_pts_iff _).2 ⟨r, rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
    · show (rowEnd Y r).2 = ((true == (rowEnd Y r).2) == true)
      cases (rowEnd Y r).2 <;> rfl
    · simp [legStrand, level, show ((2 : ℝ) + 1) / 3 = 1 by norm_num, h1, h2]
    · simp [level, show ((2 : ℝ) + 1) / 3 = 1 by norm_num, h3]
    · have hnear : Ioi (1 - 3 * δ) ∈ 𝓝[Icc (0 : ℝ) 1] (level true) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by simp [level]; linarith))
      filter_upwards [hnear, self_mem_nhdsWithin] with s hs hs'
      obtain ⟨ha, hb, hσ⟩ := hv r ((2 + s) / 3)
        ⟨by linarith [mem_Ioi.1 hs], (height_mem hs').2⟩
      refine ⟨ha, hb, ?_⟩
      simp [level, show ((2 : ℝ) + 1) / 3 = 1 by norm_num, h3, hσ]

/-- The figure of the diagram of legs: the legs, their ribbons and the coupon. -/
private theorem figure_legDiagram (e : RibbonDiagramB.obj .unit ⟶ RibbonDiagramB.obj Y)
    (h : IsLegs Y a b σ) :
    (legDiagram e h).figure =
      ({w | ∃ j, ∃ z ∈ Icc (2 / 3 : ℝ) 1, ∃ x > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k : ℝ,
        w = ((a j z, b j z, z),
          (x * outward (rowEnd Y j).2) • (deriv (a j) z, deriv (b j) z, (1 : ℝ)),
          c • ((1 : ℝ), σ j z, (0 : ℝ)) + k • (deriv (a j) z, deriv (b j) z, (1 : ℝ)),
          (rowEnd Y j).1)},
      {(unitSquare.domRestrict square, Arrow.mk ((RibbonDiagramB.rowIso .unit).hom ≫ e ≫
        (RibbonDiagramB.rowIso Y).inv))}) := by
  refine Prod.ext (Set.ext fun w => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨j, s, hs, x, hx, c, hc, k, rfl⟩
    refine ⟨j, (2 + s) / 3, height_mem hs, x / 3, by positivity, c, hc, k / 3, ?_⟩
    simp only [legDiagram, legColouring, deriv_legStrand (h.smooth j).1 (h.smooth j).2.1]
    rw [smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * outward (rowEnd Y j).2 * (1 / 3)) • _ = (x / 3 * outward (rowEnd Y j).2) • _
      congr 1
      ring
    · show _ + _ = _ + _
      congr 2
      ring
  · rintro ⟨j, z, hz, x, hx, c, hc, k, rfl⟩
    refine ⟨j, 3 * z - 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, 3 * x, by positivity, c, hc,
      3 * k, ?_⟩
    simp only [legDiagram, legColouring, deriv_legStrand (h.smooth j).1 (h.smooth j).2.1,
      legStrand, show (2 + (3 * z - 2)) / 3 = z by ring]
    rw [smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * outward (rowEnd Y j).2) • _ = (3 * x * outward (rowEnd Y j).2 * (1 / 3)) • _
      congr 1
      ring
    · show _ + _ = _ + _
      congr 2
      ring
  · rintro ⟨c, rfl⟩
    exact Prod.ext rfl ((congrArg Arrow.mk (Category.id_comp _).symm).trans
      (Assembly.arrow_mk_eqToHom rfl _ _))
  · rintro rfl
    exact ⟨(0 : Fin 1), Prod.ext rfl ((congrArg Arrow.mk (Category.id_comp _).symm).trans
      (Assembly.arrow_mk_eqToHom rfl _ _))⟩

/-- The second coordinate of the straight leg over a place at a height. -/
private def straightHeight (y z : ℝ) : ℝ :=
  y + legStep true (3 * z - 2) * (1 / 4 - y / 2)

/-- **A coupon with graph-like legs deforms to its drawing.** -/
theorem exists_legDiagram (Y : FreeMonoidalCategory (C × Bool))
    (e : RibbonDiagramB.obj .unit ⟶ RibbonDiagramB.obj Y)
    {a b σ : Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hσ : ∀ j, ContDiff ℝ ∞ (σ j))
    (hatt : ∀ j, a j (2 / 3) = 1 / 2 ∧ deriv (a j) (2 / 3) = 0 ∧
      b j (2 / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hmem : ∀ j, ∀ z ∈ Icc (2 / 3 : ℝ) 1, a j z ∈ Ioo (0 : ℝ) 1 ∧ b j z ∈ Ioo (0 : ℝ) 1)
    (hord : ∀ z ∈ Icc (2 / 3 : ℝ) 1, StrictMono fun j => b j z) {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ j, ∀ z ∈ Icc (1 - δ) 1, a j z = 1 / 2 ∧ b j z = rowY Y j ∧ σ j z = 0) :
    ∃ F G : Diagram (RibbonDiagramB.boundary .unit) (RibbonDiagramB.boundary Y),
      F.IsDeformableTo G ∧ G.figure = (RibbonDiagramB.coupon .unit Y e).figure ∧
      F.figure = ({w | ∃ j, ∃ z ∈ Icc (2 / 3 : ℝ) 1, ∃ x > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k : ℝ,
        w = ((a j z, b j z, z),
          (x * outward (rowEnd Y j).2) • (deriv (a j) z, deriv (b j) z, (1 : ℝ)),
          c • ((1 : ℝ), σ j z, (0 : ℝ)) + k • (deriv (a j) z, deriv (b j) z, (1 : ℝ)),
          (rowEnd Y j).1)},
      {(unitSquare.domRestrict square, Arrow.mk ((RibbonDiagramB.rowIso .unit).hom ≫ e ≫
        (RibbonDiagramB.rowIso Y).inv))}) := by
  set y := rowY Y
  let A : ℝ → Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ := fun t j z =>
    (1 - t) * a j z + t * (1 / 2)
  let B : ℝ → Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ := fun t j z =>
    (1 - t) * b j z + t * straightHeight (y j) z
  let S' : ℝ → Fin (RibbonDiagramB.ends Y).length → ℝ → ℝ := fun t j z => (1 - t) * σ j z
  have hs1 : ∀ w : ℝ, ContDiff ℝ ∞ (straightHeight w) := fun w =>
    contDiff_const.add (((RibbonDiagramB.contDiff_legStep true).comp (by fun_prop)).mul
      contDiff_const)
  have hfam : ∀ t ∈ Icc (0 : ℝ) 1, IsLegs Y (A t) (B t) (S' t) := by
    intro t ht
    have hcomb : ∀ {l r p q : ℝ}, p ∈ Ioo l r → q ∈ Ioo l r →
        (1 - t) * p + t * q ∈ Ioo l r := fun {l r p q} hp hq =>
      convex_Ioo l r hp hq (by linarith [ht.2]) ht.1 (by ring)
    refine ⟨fun j => ⟨(contDiff_const.mul (ha j)).add contDiff_const,
      (contDiff_const.mul (hb j)).add (contDiff_const.mul (hs1 _)), contDiff_const.mul (hσ j)⟩,
      fun j => ⟨?_, ?_, ?_⟩, fun j z hz => ⟨?_, ?_⟩, fun z hz i j hij => ?_,
      ⟨min δ (1 / 9), lt_min hδ (by norm_num), fun j z hz => ?_⟩⟩
    · simp only [A, (hatt j).1]
      ring
    · have hd : DifferentiableAt ℝ (a j) (2 / 3) := (ha j).differentiable (by simp) _
      simp only [A, deriv_add_const, deriv_const_mul _ hd, (hatt j).2.1, mul_zero]
    · refine hcomb (hatt j).2.2 ?_
      have := RibbonDiagramB.rowY_mem Y j
      rw [straightHeight, RibbonDiagramB.legStep_of_attached true (by norm_num)]
      constructor <;> linarith [this.1, this.2]
    · exact hcomb (hmem j z hz).1 ⟨by norm_num, by norm_num⟩
    · exact hcomb (hmem j z hz).2 (RibbonDiagramB.leg_snd_mem (RibbonDiagramB.rowY_mem Y j) true _)
    · have h1 := RibbonDiagramB.legStep_le_one true (3 * z - 2)
      have h2 : straightHeight (y i) z < straightHeight (y j) z := by
        have := RibbonDiagramB.strictMono_rowY Y hij
        simp only [straightHeight]
        nlinarith
      have h3 := hord z hz hij
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simpa [B] using h3
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left h3.le (by linarith [ht.2])) (mul_lt_mul_of_pos_left h2 h0)
    · obtain ⟨h1, h2, h3⟩ := hend j z ⟨by linarith [hz.1, min_le_left δ (1 / 9)], hz.2⟩
      have h4 : legStep true (3 * z - 2) = 0 := RibbonDiagramB.legStep_of_free true
        (by simp only [if_true]; linarith [hz.1, min_le_right δ (1 / 9)])
      simp only [A, B, S', straightHeight, h1, h2, h3, h4]
      refine ⟨by ring, by ring, by ring⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨legDiagram e (hfam 0 h01.1), legDiagram e (hfam 1 h01.2),
    Relation.EqvGen.rel _ _ (.inr ?_), ?_, ?_⟩
  · refine ⟨fun r p => legStrand (A p.1 r) (B p.1 r) p.2,
      fun r p => (1, S' p.1 r ((2 + p.2) / 3), 0), fun _ p => square p.2, fun r => ?_, fun r => ?_,
      fun _ => ?_, fun t ht => ⟨legDiagram e (hfam t ht), rfl⟩, rfl, rfl⟩
    · refine ContDiff.contDiffOn ?_
      have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (2 + p.2) / 3) := by fun_prop
      have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1) := by fun_prop
      exact ((ht.mul ((ha r).comp hz)).add (contDiff_fst.mul contDiff_const)).prodMk
        (((ht.mul ((hb r).comp hz)).add (contDiff_fst.mul ((hs1 _).comp hz))).prodMk hz)
    · refine ContDiff.contDiffOn ?_
      have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (2 + p.2) / 3) := by fun_prop
      exact contDiff_const.prodMk
        ((((contDiff_const.sub contDiff_fst).mul ((hσ r).comp hz))).prodMk contDiff_const)
    · refine ContDiff.contDiffOn ?_
      rw [RibbonDiagramB.square_eq_flatPlaque]
      exact (contDiff_flatPlaque _ _ _).comp contDiff_snd
  · have hleg : ∀ r, legStrand (A 1 r) (B 1 r) = RibbonDiagramB.leg true (y r) := by
      intro r
      funext s
      rw [RibbonDiagramB.leg_apply]
      simp only [legStrand, A, B, straightHeight, sub_self, zero_mul, one_mul, zero_add, if_true,
        show 3 * ((2 + s) / 3) - 2 = s by ring]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    refine Prod.ext (Set.ext fun w => ?_) ?_
    · show (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k : ℝ,
          w = (legStrand (A 1 r) (B 1 r) s,
            (x * outward (rowEnd Y r).2) • deriv (legStrand (A 1 r) (B 1 r)) s,
            c • ((1 : ℝ), S' 1 r ((2 + s) / 3), (0 : ℝ)) + k • deriv (legStrand (A 1 r) (B 1 r)) s,
            (rowEnd Y r).1)) ↔
        w ∈ ((⨆ z ∈ (RibbonDiagramB.places (FreeMonoidalCategory.unit : FreeMonoidalCategory
            (C × Bool))).zip (RibbonDiagramB.ends .unit),
            RibbonDiagramB.legFigure false z.1 z.2).1 ∪
          (⨆ z ∈ (RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y),
            RibbonDiagramB.legFigure true z.1 z.2).1) ∪ ∅
      rw [union_empty, mem_union, RibbonDiagramB.mem_iSup_legFigure_iff,
        RibbonDiagramB.mem_iSup_legFigure_iff]
      simp only [hleg, S', sub_self, zero_mul]
      exact ⟨Or.inr, fun h => h.elim (fun ⟨j, _⟩ => j.elim0) id⟩
    · rw [figure_legDiagram]
      show _ = ((⨆ z ∈ (RibbonDiagramB.places (FreeMonoidalCategory.unit : FreeMonoidalCategory
          (C × Bool))).zip (RibbonDiagramB.ends .unit), RibbonDiagramB.legFigure false z.1 z.2).2 ∪
        (⨆ z ∈ (RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y),
          RibbonDiagramB.legFigure true z.1 z.2).2) ∪ _
      rw [RibbonDiagramB.iSup_legFigure_snd, RibbonDiagramB.iSup_legFigure_snd, union_empty,
        empty_union]
  · rw [figure_legDiagram]
    simp only [A, B, S', sub_zero, one_mul, zero_mul, add_zero]

end SkeinStructure.GraphBasis

end
