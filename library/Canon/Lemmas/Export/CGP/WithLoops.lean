/-
Unions of a closed ribbon graph with a framed link: existence, figure, and change of framing.
-/
import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# A ribbon graph together with loops along a framed link

* `Export.IsWithLoops.figure_eq`: any two unions of a graph and a framed link with the same
  colours have the same figure.
* `Export.exists_isWithLoops`: a framed link in space disjoint from a graph has such a union.
* `Export.IsWithLoops.isIsotopic_of_homotopy`: a homotopy of framings gives an isotopy of unions.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Real

universe v u

noncomputable section

namespace Export

/-- The coordinate map is linear and injective. -/
theorem exists_clm_spaceCoords :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ,
      (∀ v, ψ v = spaceCoords v) ∧ Function.Injective ψ :=
  ⟨(EuclideanSpace.proj (0 : Fin 3)).prod
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))),
    fun _ => rfl, fun v w h => by
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h
      obtain ⟨h0, h1, h2⟩ := h
      ext i
      fin_cases i
      exacts [h0, h1, h2]⟩

variable {n : ℕ}

/-- A component, read in the cube and parametrised by period one, is smooth, has period one and
has the velocity of the component times `2π`. -/
theorem component_spec (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    ContDiff ℝ ∞ (fun s : ℝ => spaceCoords (L.toFun i (2 * π * s))) ∧
      Function.Periodic (fun s : ℝ => spaceCoords (L.toFun i (2 * π * s))) 1 ∧
      ∀ s, deriv (fun s : ℝ => spaceCoords (L.toFun i (2 * π * s))) s =
        (2 * π) • spaceCoords (deriv (L.toFun i) (2 * π * s)) := by
  obtain ⟨ψ, hψ, -⟩ := exists_clm_spaceCoords
  have hs : ContDiff ℝ ∞ (L.toFun i) := contMDiff_iff_contDiff.1 (L.toLink.contMDiff i)
  have hl : ContDiff ℝ ∞ fun s : ℝ => 2 * π * s := contDiff_const.mul contDiff_id
  simp only [← hψ]
  refine ⟨(ψ.contDiff.comp hs).comp hl, fun s => congrArg ψ ?_, fun s => ?_⟩
  · rw [mul_add, mul_one]
    exact L.periodic' i _
  · have h1 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    have h2 := ((hs.differentiable (by simp) _).hasDerivAt).scomp s h1
    rw [← map_smul]
    exact ((ψ.hasFDerivAt).comp_hasDerivAt s h2).deriv

/-- A smooth field of period `2π` along a component that is nowhere tangent to it gives, read in
the cube, a smooth field of period one independent of the velocity. -/
theorem field_spec (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v)
    (hper : Function.Periodic v (2 * π)) (hnt : ∀ t (a : ℝ), v t ≠ a • deriv (L.toFun i) t) :
    ContDiff ℝ ∞ (fun s : ℝ => spaceCoords (v (2 * π * s))) ∧
      Function.Periodic (fun s : ℝ => spaceCoords (v (2 * π * s))) 1 ∧
      ∀ s, LinearIndependent ℝ ![deriv (fun s : ℝ => spaceCoords (L.toFun i (2 * π * s))) s,
        spaceCoords (v (2 * π * s))] := by
  obtain ⟨ψ, hψ, hinj⟩ := exists_clm_spaceCoords
  have hd : ∀ t, deriv (L.toFun i) t ≠ 0 := fun t h => by
    refine L.mfderiv_ne_zero' i t ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    show fderiv ℝ (L.toFun i) t 1 = 0
    rw [fderiv_apply_one_eq_deriv, h]
  refine ⟨?_, fun s => congrArg spaceCoords ?_, fun s => ?_⟩
  · simp only [← hψ]
    exact (ψ.contDiff.comp hv).comp (contDiff_const.mul contDiff_id)
  · rw [mul_add, mul_one]
    exact hper _
  · rw [(component_spec L i).2.2, LinearIndependent.pair_iff]
    intro a b hab
    have hab' : ψ ((a * (2 * π)) • deriv (L.toFun i) (2 * π * s) + b • v (2 * π * s)) = ψ 0 := by
      rw [map_add, map_smul, map_smul, map_zero, hψ, hψ, mul_smul]
      exact hab
    have h0 := hinj hab'
    have hb : b = 0 := by
      by_contra hb
      refine hnt (2 * π * s) (-(a * (2 * π)) / b) ?_
      rw [neg_div, neg_smul, div_eq_inv_mul, mul_smul, eq_neg_iff_add_eq_zero,
        ← smul_right_inj hb, smul_add, smul_zero, smul_smul b b⁻¹, mul_inv_cancel₀ hb, one_smul,
        add_comm]
      exact h0
    refine ⟨?_, hb⟩
    subst hb
    simp only [zero_smul, add_zero] at h0
    rcases smul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right (by positivity)
    · exact absurd h (hd _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G Λ Λ' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅}
  {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → C}
  {κ : Fin n → Fin Λ.graph.ribbons} {κ' : Fin n → Fin Λ'.graph.ribbons}

/-- The framed curves of the components, coloured, as figures in the cube. -/
abbrev loopFigures (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ i, (RibbonGraphB.curveFigure (fun s => spaceCoords (L.toFun i (2 * π * s)))
    (fun s => spaceCoords (L.framing i (2 * π * s))) 1 (c i)).1

/-- A point of a loop of a union that lies on a ribbon lies on that loop's ribbon only. -/
theorem IsWithLoops.eq_of_strand_eq (h : IsWithLoops G L c Λ κ) {r : Fin Λ.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i : Fin n} {s' : ℝ}
    (he : Λ.strand r s = Λ.strand (κ i) s') : r = κ i := by
  obtain ⟨y, hy, hy'⟩ :=
    (Λ.annular_periodic (κ i) (h.2.1 i).1).1.exists_mem_Ico₀ one_pos s'
  exact (Λ.strand_injective r (κ i) s y hs (Ico_subset_Icc_self hy) (he.trans hy')).1

/-- The figure of a union: the figure of the graph with the framed curves of the components. -/
theorem IsWithLoops.figure_eq_union (h : IsWithLoops G L c Λ κ) :
    Λ.figure = (G.figure.1 ∪ loopFigures L c, G.figure.2) := by
  obtain ⟨hκ, hcomp, hfig⟩ := id h
  have hG1 : {z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s} = G.figure.1 :=
    (Prod.ext_iff.1 hfig).1
  have hG2 : Λ.figure.2 = G.figure.2 := (Prod.ext_iff.1 hfig).2
  have hloop : ∀ i, (RibbonGraphB.curveFigure (Λ.strand (κ i)) (Λ.framing (κ i)) 1 (c i)) =
      RibbonGraphB.curveFigure (fun s => spaceCoords (L.toFun i (2 * π * s)))
        (fun s => spaceCoords (L.framing i (2 * π * s))) 1 (c i) := fun i => by
    rw [show Λ.strand (κ i) = fun s => spaceCoords (L.toFun i (2 * π * s)) from
      funext fun s => ((hcomp i).2.2.2 s).1]
    refine RibbonGraphB.curveFigure_congr_framing fun s _ => ?_
    obtain ⟨-, a, ha, b, hb⟩ := (hcomp i).2.2.2 s
    refine ⟨a, ha, b / (2 * π), ?_⟩
    rw [hb, (component_spec L i).2.2, smul_smul, div_mul_cancel₀ b (by positivity)]
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩) hG2
  · by_cases hoff : ∀ i s, z.1 ≠ Λ.strand (κ i) s
    · exact Or.inl (hG1.subset ⟨hz, hoff⟩)
    · push Not at hoff
      obtain ⟨i, s', hs'⟩ := hoff
      obtain ⟨r, s, hs, a, ha, b, hb, e, rfl⟩ := hz
      obtain rfl := h.eq_of_strand_eq hs hs'
      refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
      rw [← hloop i]
      exact ⟨s, hs, a, ha, b, hb, e, by
        simp [(hcomp i).2.1, (hcomp i).2.2.1, RibbonGraphB.outward]⟩
  · rcases hz with hz | hz
    · exact (hG1.symm.subset hz).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      rw [← hloop i] at hi
      obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := hi
      exact ⟨κ i, s, hs, a, ha, b, hb, e, by
        simp [(hcomp i).2.1, (hcomp i).2.2.1, RibbonGraphB.outward]⟩

/-- **Two unions of the same graph and framed link with the same colours have one figure.** -/
theorem IsWithLoops.figure_eq (h : IsWithLoops G L c Λ κ) (h' : IsWithLoops G L c Λ' κ') :
    Λ.figure = Λ'.figure := by
  rw [h.figure_eq_union, h'.figure_eq_union]

/-- **Unions exist**: a framed link in space disjoint from a closed ribbon graph can be added to
it with any colours. -/
theorem exists_isWithLoops (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (h : IsDisjointFrom G L) (c : Fin n → C) :
    ∃ Λ κ, IsWithLoops G L c Λ κ := by
  obtain ⟨ψ, hψ, hinj⟩ := exists_clm_spaceCoords
  set γ : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s => spaceCoords (L.toFun i (2 * π * s)) with hγ
  set ν : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s => spaceCoords (L.framing i (2 * π * s)) with hν
  have hF := fun i => field_spec L i (L.contDiff_framing i) (L.periodic_framing i) (L.not_tangent i)
  have hS : RibbonGraphB.IsLoopSystem γ ν :=
    { strand_contDiff := fun i => (component_spec L i).1
      framing_contDiff := fun i => (hF i).1
      periodic := fun i => ⟨(component_spec L i).2.1, (hF i).2.1⟩
      independent := fun i s _ => (hF i).2.2 s
      injective := fun i j s hs s' hs' e => by
        simp only [hγ, ← hψ] at e
        obtain ⟨hij, k, hk⟩ := L.injective' i j _ _ (hinj e)
        refine ⟨hij, ?_⟩
        have hk' : s - s' = (k : ℝ) := by
          have hp : (2 * π) ≠ 0 := by positivity
          apply mul_left_cancel₀ hp
          linarith
        have hk1 : (k : ℝ) ≤ 1 := by rw [← hk']; linarith [hs.2, hs'.1]
        have hk2 : -1 ≤ (k : ℝ) := by rw [← hk']; linarith [hs.1, hs'.2]
        have h1 : k ≤ 1 := by exact_mod_cast hk1
        have h2 : -1 ≤ k := by exact_mod_cast hk2
        obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        · exact Or.inr (by rw [hk']; simp)
        · exact Or.inl (by simpa [sub_eq_zero] using hk')
        · exact Or.inr (by rw [hk']; simp)
      mem_openCube := fun i s _ => (h i _).1 }
  set O := RibbonGraphB.Diagram.ofLoops hS c with hO
  have hdisj : Disjoint G.support O.support := by
    refine Set.disjoint_right.2 fun p hp hpG => ?_
    rcases hp with hp | hp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨s, -, rfl⟩ := hi
      exact (h i _).2 hpG
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact j.elim0
  set Λ := G.union O hdisj (X := (∅ : RibbonGraphB.Boundary C))
    (Y := (∅ : RibbonGraphB.Boundary C)) (union_self _).symm (union_self _).symm
  let κ : Fin n → Fin Λ.graph.ribbons := fun i => Fin.natAdd G.graph.ribbons i
  have hstrand : ∀ i s, Λ.strand (κ i) s = γ i s := fun i s =>
    congrFun (Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := G.strand) (right := γ) i) s
  refine ⟨Λ, κ, fun i j e => Fin.natAdd_injective _ _ e, fun i => ⟨?_, ?_, ?_, fun s =>
    ⟨hstrand i s, 1, one_pos, 0, ?_⟩⟩, ?_⟩
  · exact Fin.addCases_right (motive := fun _ => Bool) (left := G.graph.annular) (right := O.graph.annular) i
  · exact Fin.addCases_right (motive := fun _ => Bool) (left := G.graph.dir) (right := O.graph.dir) i
  · exact Fin.addCases_right (motive := fun _ => C) (left := G.colouring.ribbon) (right := c) i
  · rw [one_smul, zero_smul, add_zero]
    exact congrFun (Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := G.framing) (right := ν) i) s
  have hfig : Λ.figure = G.figure ⊔ O.figure := RibbonGraphB.Diagram.figure_union _ _ _ _ _
  rw [hfig, RibbonGraphB.Diagram.figure_ofLoops]
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl hz, fun i s e => ?_⟩⟩) (union_empty _)
  · rintro ⟨hz | hz, hoff⟩
    · exact hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨s, -, a, -, b, -, e, rfl⟩ := hi
      exact absurd (hstrand i s).symm (hoff i s)
  · obtain ⟨r, t, ht, a, -, b, -, e', rfl⟩ := hz
    have e2 : G.strand r t = γ i s := e.trans (hstrand i s)
    exact (h i (2 * π * s)).2 (show γ i s ∈ G.support from e2 ▸ G.strand_mem_support r ht)

/-- A diagram with new framings on some of its annuli. -/
theorem exists_reframe {A B : RibbonGraphB.Boundary C} (D : RibbonGraphB.Diagram A B)
    (ν : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hfix : ∀ r, D.graph.annular r = false → ν r = D.framing r)
    (hper : ∀ r, D.graph.annular r = true → Function.Periodic (ν r) 1)
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (D.strand r) s, ν r s]) :
    ∃ E : RibbonGraphB.Diagram A B,
      E.data = ⟨D.graph, D.colouring, D.strand, ν, D.plaque⟩ := by
  refine ⟨{ D with
      framing := ν
      framing_contDiff := hν
      framing_independent := hind
      annular_periodic := fun r hr => ⟨(D.annular_periodic r hr).1, hper r hr⟩
      legs_attached := fun c top => ?_
      free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hb : D.graph.annular b.1 = false := by
      by_contra hne
      exact D.graph.annular_not_leg b.1 b.2 c top (by simpa using hne) (List.of_mem_zip hbx).1
    rw [hfix _ hb]
    exact h3.2 hbx
  · obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, h2, by rw [hfix _ hb.1]; exact h3⟩

/-- A union of a graph and a framed link, with the field of another framed link on the same
curves put on the loops, is a union with that link. -/
theorem IsWithLoops.of_data_eq (h : IsWithLoops G L c Λ κ)
    (hcurves : ∀ i t, L'.toFun i t = L.toFun i t) {ν : Fin Λ.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i s, ν (κ i) s = spaceCoords (L'.framing i (2 * π * s)))
    (hfix : ∀ r, (∀ i, r ≠ κ i) → ν r = Λ.framing r)
    {E : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅}
    (hE : E.data = ⟨Λ.graph, Λ.colouring, Λ.strand, ν, Λ.plaque⟩) :
    ∃ μ, IsWithLoops G L' c E μ := by
  obtain ⟨g, col, γ, f, pl, bc, pu, sc, fc, pc, fi, pi, ap, si, pin, sp, la, so, po, fe⟩ := E
  cases hE
  obtain ⟨hκ, hcomp, hfig⟩ := id h
  refine ⟨κ, hκ, fun i => ⟨(hcomp i).1, (hcomp i).2.1, (hcomp i).2.2.1, fun s =>
    ⟨by rw [hcurves]; exact ((hcomp i).2.2.2 s).1, 1, one_pos, 0,
      by rw [one_smul, zero_smul, add_zero]; exact hν i s⟩⟩, ?_⟩
  rw [← hfig]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, e, rfl⟩, hoff⟩
    have hr : f r = Λ.framing r := hfix r fun i hi => hoff i s (by rw [hi])
    exact ⟨⟨r, s, hs, a, ha, b, hb, e, by simp only [hr]⟩, hoff⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, e, rfl⟩, hoff⟩
    have hr : f r = Λ.framing r := hfix r fun i hi => hoff i s (by rw [hi])
    exact ⟨⟨r, s, hs, a, ha, b, hb, e, by simp only [hr]⟩, hoff⟩

/-- **A homotopy of the framings gives an isotopy of the unions.** -/
theorem IsWithLoops.isIsotopic_of_homotopy (hcurves : ∀ i t, L'.toFun i t = L.toFun i t)
    (F : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F i p.1 p.2)
    (hper : ∀ i u, Function.Periodic (F i u) (2 * π))
    (hnt : ∀ i u t (a : ℝ), F i u t ≠ a • deriv (L.toFun i) t)
    (hF0 : ∀ i, F i 0 = L.framing i) (hF1 : ∀ i, F i 1 = L'.framing i)
    (h : IsWithLoops G L c Λ κ) (h' : IsWithLoops G L' c Λ' κ') : IsIsotopic Λ Λ' := by
  classical
  obtain ⟨ψ, hψ, -⟩ := exists_clm_spaceCoords
  set f : ℝ → Fin Λ.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun u =>
    Function.extend κ (fun i s => spaceCoords (F i u (2 * π * s))) Λ.framing with hf
  have hfκ : ∀ u i s, f u (κ i) s = spaceCoords (F i u (2 * π * s)) := fun u i s => by
    rw [hf]; exact congrFun (h.1.extend_apply _ _ i) s
  have hfix : ∀ u r, (∀ i, r ≠ κ i) → f u r = Λ.framing r := fun u r hr =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hr i hi.symm
  have hFs : ∀ i u, ContDiff ℝ ∞ (F i u) := fun i u =>
    (hF i).comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have hstrand : ∀ i, Λ.strand (κ i) = fun s => spaceCoords (L.toFun i (2 * π * s)) :=
    fun i => funext fun s => ((h.2.1 i).2.2.2 s).1
  have hE : ∀ u, ∃ E : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅,
      E.data = ⟨Λ.graph, Λ.colouring, Λ.strand, f u, Λ.plaque⟩ := fun u => by
    refine exists_reframe Λ (f u) (fun r => ?_) (fun r hr => ?_) (fun r hr => ?_) fun r s hs => ?_
    all_goals by_cases hκ : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := hκ
      rw [funext (hfκ u i)]
      exact (field_spec L i (hFs i u) (hper i u) (hnt i u)).1
    · rw [hfix u r fun i hi => hκ ⟨i, hi.symm⟩]
      exact Λ.framing_contDiff r
    · obtain ⟨i, rfl⟩ := hκ
      simp [(h.2.1 i).1] at hr
    · exact hfix u r fun i hi => hκ ⟨i, hi.symm⟩
    · obtain ⟨i, rfl⟩ := hκ
      rw [funext (hfκ u i)]
      exact (field_spec L i (hFs i u) (hper i u) (hnt i u)).2.1
    · rw [hfix u r fun i hi => hκ ⟨i, hi.symm⟩]
      exact (Λ.annular_periodic r hr).2
    · obtain ⟨i, rfl⟩ := hκ
      rw [hfκ, hstrand]
      exact (field_spec L i (hFs i u) (hper i u) (hnt i u)).2.2 s
    · rw [hfix u r fun i hi => hκ ⟨i, hi.symm⟩]
      exact Λ.framing_independent r s hs
  choose E hE using hE
  obtain ⟨μ, hμ⟩ := h.of_data_eq (L' := L) (fun _ _ => rfl)
    (fun i s => by rw [hfκ, hF0]) (hfix 0) (hE 0)
  obtain ⟨μ', hμ'⟩ := h.of_data_eq hcurves (fun i s => by rw [hfκ, hF1]) (hfix 1) (hE 1)
  refine Relation.EqvGen.trans _ (E 0) _ (.rel _ _ (Or.inl (h.figure_eq hμ)))
    (Relation.EqvGen.trans _ (E 1) _ (.rel _ _ (Or.inr ?_))
      (.rel _ _ (Or.inl (hμ'.figure_eq h'))))
  -- the step that moves the framings of the loops
  have hν : ∀ r, ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 r p.2 := fun r => by
    by_cases hκ : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := hκ
      simp only [hfκ, ← hψ]
      exact ψ.contDiff.comp ((hF i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    · simp only [fun u => hfix u r fun i hi => hκ ⟨i, hi.symm⟩]
      exact (Λ.framing_contDiff r).comp contDiff_snd
  have h0 := hE 0
  have h1 := hE 1
  revert h0
  generalize E 0 = E₀
  intro h0
  obtain ⟨g, col, γ, fr, pl, bc, pu, sc, fc, pc, fi, pi, ap, si, pin, sp, la, so, po, fe⟩ := E₀
  cases h0
  exact ⟨fun r p => Λ.strand r p.2, fun r p => f p.1 r p.2, fun j p => Λ.plaque j p.2,
    fun r => ((Λ.strand_contDiff r).comp contDiff_snd).contDiffOn, fun r => (hν r).contDiffOn,
    fun j => ((Λ.plaque_contDiff j).comp contDiff_snd).contDiffOn, fun u _ => ⟨E u, hE u⟩, rfl, h1⟩

end Export
