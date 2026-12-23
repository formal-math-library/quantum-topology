/-
Wirtinger generators of the group of a link of space on the edges of an oriented code of it.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Diagram.Reduced
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.CrowellMurasugi.Code
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianLinking
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Presentation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHomTransport

/-!
# Wirtinger generators on the edges of an oriented code

The group of a link of `ℝ³` with an oriented code has an element for every edge of the code, the
meridian of the arc to which the edge belongs.  These elements satisfy the relations of Wirtinger
at the crossings, generate the group together with one meridian for every loop of the code, and
the sum of the linking numbers with all components is one on each.  The edges are named by the
visits at which they end, as in `Canon.Lemmas.Knot.CrowellMurasugi.Code`.

## Main results

* `Knot.Link.componentLinkingHom_eq_angleHom`: the linking homomorphisms of the two parts of the library
  agree.
* `Knot.exists_wirtingerLabels`: the labels of the visits and of the loops.
* `Knot.exists_wirtingerLabels_of_isConnected`: for a connected code with a crossing the labels
  of the visits generate.
* `Knot.exists_closure_singleton_eq_top_of_isConnected`: without crossings the group is cyclic.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold Real

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement of a link is that of its period-one form. -/
def complementPeriodOne : ↥L.toPeriodOne.complement ≃ₜ L.complement :=
  Homeomorph.setCongr (congrArg compl L.image_toPeriodOne)

/-- The linking homomorphism of a component is the turn of its solid angle in period one. -/
theorem componentLinkingHom_eq_angleHom (y : ↥L.toPeriodOne.complement)
    (a : FundamentalGroup ↥L.toPeriodOne.complement y) (i : Fin n) :
    (L.componentLinkingHom i (L.complementPeriodOne y)
        (FundamentalGroup.map
          (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement)) y a)).toAdd =
      (L.toPeriodOne.angleHom (L.toPeriodOne.complementMap y)
        (FundamentalGroup.map L.toPeriodOne.complementMap y a)).toAdd i := by
  obtain ⟨γ, hγ, p, hp, hpa⟩ := L.toPeriodOne.exists_contDiff_loop_class y
    (FundamentalGroup.map L.toPeriodOne.complementMap y a)
  obtain rfl := (L.toPeriodOne.bijective_map_complementMap y).1 hpa
  have hπ : (2 * π) ≠ 0 := by positivity
  set δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => γ ((2 * π)⁻¹ * s) with hδ
  have hδc : ContDiff ℝ 1 δ := (hγ i).contDiff_left.comp (contDiff_const.mul contDiff_id)
  have hδp : Function.Periodic δ (2 * π) := fun s => by
    simp only [δ, mul_add, inv_mul_cancel₀ hπ]
    exact (hγ i).periodic_left _
  have hδγ : ∀ t, δ (2 * π * t) = γ t := fun t => by simp only [δ, inv_mul_cancel_left₀ hπ]
  have hK : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
  have hne : ∀ u t, L i u ≠ δ t := fun u t h => (hγ i).apply_ne ((2 * π)⁻¹ * t) (u / (2 * π)) (by
    show γ _ = L i (2 * π * (u / (2 * π)))
    rw [mul_div_cancel₀ u hπ, h])
  have key := toAdd_linkingHom_mul hK (L.periodic i) hδc hne
    (p.map ((L.complementInclusion i).continuous.comp
      (map_continuous (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement)))))
    (fun s => (hp s).trans (hδγ s).symm)
  have hD : Canon.AreDisjointLoops (fun t => δ (2 * π * t)) (fun t => L i (2 * π * t)) :=
    Knot.areDisjointLoops_comp_two_pi hδc hK hδp (L.periodic i) fun s t => (hne t s).symm
  have h1 := Canon.gaussLinkingIntegral_comm hD
  rw [gaussLinkingIntegral_comp_two_pi hδc hK hδp (L.periodic i) fun s t => (hne t s).symm,
    gaussLinkingIntegral_comp_two_pi hK hδc (L.periodic i) hδp hne] at h1
  have key' : (((L.componentLinkingHom i (L.complementPeriodOne y)
      (FundamentalGroup.map
        (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement)) y
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))).toAdd : ℤ) : ℝ) * (4 * π) =
      linkingIntegral (L i) δ := key
  rw [L.toPeriodOne.isLinkingHom_angleHom y γ hγ p hp i]
  refine Int.cast_injective (α := ℝ) ?_
  rw [Canon.linkingNumber_cast]
  have h2 : Canon.gaussLinkingIntegral γ (L.toPeriodOne.curve i) =
      Canon.gaussLinkingIntegral (fun t => δ (2 * π * t)) (fun t => L i (2 * π * t)) := by
    simp only [hδγ]
    rfl
  rw [h2, gaussLinkingIntegral_comp_two_pi hδc hK hδp (L.periodic i) fun s t => (hne t s).symm]
  have h4 : (4 * π : ℝ) ≠ 0 := by positivity
  rw [div_left_inj' h4] at h1
  rw [eq_div_iff h4]
  linarith

end Knot.Link

namespace Diagram.PD

variable {P : PD} {o : P.Orientation}

/-- The half turn of a dart is the slot opposite to its slot. -/
theorem slotDart_add_two (c : Fin P.numCrossings) (s : Fin 4) :
    P.slotDart o (c, s + 2) = P.opp (P.slotDart o (c, s)) := by
  refine Prod.ext rfl ?_
  show P.underInPos o c + (ZMod.finEquiv 4) (s + 2) =
    P.underInPos o c + (ZMod.finEquiv 4) s + 2
  rw [map_add, add_assoc]
  rfl

/-- The slot of an upper dart is `1` or `3`. -/
theorem slot_of_isOver {x : Fin P.numCrossings × Fin 4} (h : P.isOver (P.slotDart o x) = true) :
    x.2 = 1 ∨ x.2 = 3 := by
  rw [isOver_slotDart] at h
  simpa using h

/-- The slot of a lower dart at which a strand arrives is `0`. -/
theorem slot_of_out_eq_false {x : Fin P.numCrossings × Fin 4}
    (h : P.isOver (P.slotDart o x) = false) (h' : o.out (P.slotDart o x) = false) : x.2 = 0 := by
  rw [isOver_slotDart] at h
  rw [out_slotDart] at h'
  have key : ∀ (t : Fin 4) (q : Bool), decide (t = 1 ∨ t = 3) = false →
      ![false, q, true, !q] t = false → t = 0 := by decide
  exact key _ _ h h'

end Diagram.PD

namespace Knot

open Diagram CrowellMurasugi

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD} {o : D.Orientation}

/-- **Wirtinger labels.**  The group of a link with the oriented code `(D, o)` has labels `g` of
the visits and `c` of the loops of the code that generate it, satisfy the relations of Wirtinger
at every crossing, and each have total linking number one with the components. -/
theorem exists_wirtingerLabels (hD : D.IsDiagramOf o L) :
    ∃ (u : L.complement) (g : D.Crossing × Bool → FundamentalGroup L.complement u)
      (c : Fin D.loops → FundamentalGroup L.complement u),
      (∀ x, g (succPerm o (x, upperNorth o x)) = g (x, upperNorth o x)) ∧
      (∀ x, g (succPerm o (x, !upperNorth o x)) =
        g (x, upperNorth o x) ^ crossingSign (upperNorth o) x * g (x, !upperNorth o x) *
          g (x, upperNorth o x) ^ (-crossingSign (upperNorth o) x)) ∧
      Subgroup.closure (range g ∪ range c) = ⊤ ∧
      (∀ v, ∏ i, L.componentLinkingHom i u (g v) = Multiplicative.ofAdd 1) ∧
      ∀ k, ∏ i, L.componentLinkingHom i u (c k) = Multiplicative.ofAdd 1 := by
  classical
  obtain ⟨M, hiso, hproj⟩ := PD.isDiagramOf_iff_represents.1 hD
  obtain ⟨e, ψ, g₀, H⟩ := hiso.symm
  obtain ⟨V⟩ := hproj.nonempty_visits
  obtain ⟨x₀, hx₀⟩ := M.isPathConnected_upperRegion.nonempty
  obtain ⟨E, gμ, cm, hgμ, hE, hEc⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  have hl := V.isWirtingerLabelling_meridian hx₀ hgμ
  let h : ↥M.complement ≃ₜ ↥L.toPeriodOne.complement := Canon.Link.complementHomeomorph e ψ g₀ H
  let f : C(↥M.complement, ↥L.toPeriodOne.complement) := h
  let F : FundamentalGroup ↥M.complement x₀ →*
      FundamentalGroup L.complement (L.complementPeriodOne (h x₀)) :=
    (FundamentalGroup.map (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement))
      (h x₀)).comp (FundamentalGroup.map f x₀)
  have hF : Function.Surjective F :=
    (FundamentalGroup.map_homeomorph_bijective L.complementPeriodOne (h x₀)).2.comp
      (FundamentalGroup.map_homeomorph_bijective h x₀).2
  -- the total linking number of a meridian is one
  have hone : ∀ i t, ¬ V.IsUnder i t →
      ∏ k, L.componentLinkingHom k _ (F (M.meridian hx₀ V.generic i t)) =
        Multiplicative.ofAdd 1 := by
    intro i t ht
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_prod, toAdd_ofAdd]
    refine (Finset.sum_congr rfl fun k _ =>
      L.componentLinkingHom_eq_angleHom (h x₀) (FundamentalGroup.map f x₀ _) k).trans ?_
    refine (e.sum_comp _).symm.trans ?_
    refine (Finset.sum_congr rfl fun k _ =>
      Canon.Link.IsLinkingHom.apply_isotopy e ψ g₀ H (M.isLinkingHom_angleHom x₀)
        (L.toPeriodOne.isLinkingHom_angleHom (h x₀)) (M.meridian hx₀ V.generic i t) k).trans ?_
    rw [Canon.Link.angleHom_meridian hx₀ V.generic i (V.exists_onlyUnder ht)]
    simp [Finset.sum_pi_single']
  have hval : ∀ x, ∃ i t, ¬ V.IsUnder i t ∧ M.meridian hx₀ V.generic i t = gμ x := by
    rintro ⟨x, s⟩
    fin_cases s
    · obtain ⟨u, h1, h2⟩ := ((hgμ.before x).and ((V.eventually_not_isUnder _ _).filter_mono
        (nhdsWithin_mono _ fun u hu => ne_of_lt hu))).exists
      exact ⟨_, u, h2, h1⟩
    · exact ⟨_, _, by simpa using V.not_isUnder_upper x 0, (hgμ.upper_left x).symm⟩
    · obtain ⟨u, h1, h2⟩ := ((hgμ.after x).and ((V.eventually_not_isUnder _ _).filter_mono
        (nhdsWithin_mono _ fun u hu => ne_of_gt hu))).exists
      exact ⟨_, u, h2, h1⟩
    · exact ⟨_, _, by simpa using V.not_isUnder_upper x 0, (hgμ.upper_right x).symm⟩
  let slot : D.Crossing × Bool → Fin D.numCrossings × Fin 4 := fun v =>
    (D.slotDart o).symm (arrival o v)
  have hslot : ∀ v, D.slotDart o (slot v) = arrival o v := fun v =>
    (D.slotDart o).apply_symm_apply _
  have hslot1 : ∀ v, (slot v).1 = v.1 := fun v =>
    (congrArg Prod.fst (hslot v)).trans (arrival_fst o v)
  let cfree : Fin D.loops → FundamentalGroup ↥M.complement x₀ := fun k =>
    M.meridian hx₀ V.generic (cm.symm k).1 0
  -- the next visit carries the label of the opposite dart
  have hnext : ∀ v, gμ (slot (succPerm o v)) = gμ ((slot v).1, (slot v).2 + 2) := by
    intro v
    rw [← hl.edge ((slot v).1, (slot v).2 + 2)]
    refine congrArg gμ ((D.slotDart o).injective ?_)
    rw [hslot, arrival_succPerm, LinkPoly.Descent.nextPass_apply]
    refine Eq.trans ?_ (PD.slotDart_toLinkDiagram_edge _ _ _).symm
    exact congrArg D.edge
      ((congrArg D.opp (hslot v).symm).trans (PD.slotDart_add_two _ _).symm)
  have hup : ∀ x, (slot (x, upperNorth o x)).2 = 1 ∨ (slot (x, upperNorth o x)).2 = 3 :=
    fun x => PD.slot_of_isOver (o := o) (by rw [hslot, isOver_arrival]; simp)
  have hlow : ∀ x, (slot (x, !upperNorth o x)).2 = 0 := fun x =>
    PD.slot_of_out_eq_false (o := o) (by rw [hslot, isOver_arrival]; simp)
      (by rw [hslot, out_arrival])
  have hone' : ∀ x, gμ (slot (x, upperNorth o x)) = gμ (x, 1) := by
    intro x
    rcases hup x with h1 | h1
    · exact congrArg gμ (Prod.ext (hslot1 _) h1)
    · exact (congrArg gμ (Prod.ext (hslot1 _) h1)).trans (hl.upper x).symm
  refine ⟨L.complementPeriodOne (h x₀), fun v => F (gμ (slot v)), fun k => F (cfree k),
    fun x => ?_, fun x => ?_, ?_, fun v => ?_, fun k => ?_⟩
  · show F _ = F _
    rw [hnext, hone', hslot1]
    rcases hup x with h1 | h1
    · rw [h1]
      exact congrArg F (hl.upper x).symm
    · rw [h1]
      rfl
  · show F _ = F _ ^ _ * F _ * F _ ^ _
    rw [hnext, hone', show slot (x, !upperNorth o x) = (x, 0) from Prod.ext (hslot1 _) (hlow x),
      ← map_zpow, ← map_zpow, ← map_mul, ← map_mul]
    refine congrArg F ((hl.lower x).trans ?_)
    have hs := sign_eq_crossingSign o x
    rw [D.sign_eq_ite_isPositiveAt o] at hs
    cases hp : (D.toLinkDiagram o).isPositive x <;>
      rw [PD.toLinkDiagram_isPositive] at hp <;> rw [hp] at hs <;> simp [← hs]
  · rw [eq_top_iff, ← MonoidHom.range_eq_top.2 hF, MonoidHom.range_eq_map,
      show (⊤ : Subgroup (FundamentalGroup ↥M.complement x₀)) =
        Subgroup.closure (range gμ ∪ range cfree) from ?_, MonoidHom.map_closure]
    · refine Subgroup.closure_mono ?_
      rintro _ ⟨_, ⟨x, rfl⟩ | ⟨k, rfl⟩, rfl⟩
      · obtain ⟨v, hv⟩ : ∃ v, gμ (slot v) = gμ x := by
          cases hout : o.out (D.slotDart o x)
          · exact ⟨toVisit o (D.slotDart o x), congrArg gμ
              ((congrArg (D.slotDart o).symm (arrival_toVisit o hout)).trans
                ((D.slotDart o).symm_apply_apply x))⟩
          · refine ⟨toVisit o (D.edge (D.slotDart o x)), ?_⟩
            rw [← hl.edge x]
            refine congrArg gμ ((D.slotDart o).injective ?_)
            rw [hslot, arrival_toVisit o (by rw [o.out_edge, hout]; rfl)]
            exact (PD.slotDart_toLinkDiagram_edge _ _ _).symm
        exact Or.inl ⟨v, congrArg F hv⟩
      · exact Or.inr ⟨k, rfl⟩
    · refine (eq_top_iff.2 fun a _ => ?_).symm
      have hW : Subgroup.closure (range (D.toLinkDiagram o).arcGen ∪
          range (D.toLinkDiagram o).circleGen) = ⊤ := by
        rw [← Set.Sum.elim_range]
        refine Eq.trans (congrArg Subgroup.closure (congrArg range ?_))
          (PresentedGroup.closure_range_of (D.toLinkDiagram o).wirtingerRels)
        funext x
        cases x <;> rfl
      have ha : E a ∈ Subgroup.closure (range (D.toLinkDiagram o).arcGen ∪
          range (D.toLinkDiagram o).circleGen) := hW ▸ Subgroup.mem_top _
      have hle : Subgroup.closure (range (D.toLinkDiagram o).arcGen ∪
          range (D.toLinkDiagram o).circleGen) ≤
            (Subgroup.closure (range gμ ∪ range cfree)).map E.toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro _ (⟨x, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨gμ x, Subgroup.subset_closure (Or.inl ⟨x, rfl⟩), hE x⟩
        · exact ⟨cfree k, Subgroup.subset_closure (Or.inr ⟨k, rfl⟩),
            (hEc (cm.symm k) 0).trans (congrArg _ (cm.apply_symm_apply k))⟩
      obtain ⟨b, hb, hbe⟩ := hle ha
      exact E.injective hbe ▸ hb
  · obtain ⟨i, t, ht, hm⟩ := hval (slot v)
    exact (congrArg (fun z => ∏ j, L.componentLinkingHom j _ (F z)) hm).symm.trans (hone i t ht)
  · exact hone _ _ fun ⟨c, _, hc, _⟩ => (cm.symm k).2 _ hc

/-- For a connected code with a crossing the labels of the visits generate. -/
theorem exists_wirtingerLabels_of_isConnected (hD : D.IsDiagramOf o L) (hc : D.IsConnected)
    (hpos : 0 < D.numCrossings) :
    ∃ (u : L.complement) (g : D.Crossing × Bool → FundamentalGroup L.complement u),
      (∀ x, g (succPerm o (x, upperNorth o x)) = g (x, upperNorth o x)) ∧
      (∀ x, g (succPerm o (x, !upperNorth o x)) =
        g (x, upperNorth o x) ^ crossingSign (upperNorth o) x * g (x, !upperNorth o x) *
          g (x, upperNorth o x) ^ (-crossingSign (upperNorth o) x)) ∧
      Subgroup.closure (range g) = ⊤ ∧
      ∀ v, ∏ i, L.componentLinkingHom i u (g v) = Multiplicative.ofAdd 1 := by
  obtain ⟨u, g, c, h1, h2, h3, h4, -⟩ := exists_wirtingerLabels hD
  have hl : D.loops = 0 := by
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact h
  have : IsEmpty (Fin D.loops) := by rw [hl]; infer_instance
  rw [range_eq_empty c, union_empty] at h3
  exact ⟨u, g, h1, h2, h3, h4⟩

/-- The group of a link with a connected code without crossings is cyclic, generated by an
element of linking number one. -/
theorem exists_closure_singleton_eq_top_of_isConnected (hD : D.IsDiagramOf o L)
    (hc : D.IsConnected) (h0 : D.numCrossings = 0) :
    ∃ (u : L.complement) (h : FundamentalGroup L.complement u),
      Subgroup.closure {h} = ⊤ ∧
        ∏ i, L.componentLinkingHom i u h = Multiplicative.ofAdd 1 := by
  obtain ⟨u, g, c, -, -, h3, -, h5⟩ := exists_wirtingerLabels hD
  have : IsEmpty (D.Crossing × Bool) := ⟨fun v => by
    have := v.1.isLt
    omega⟩
  have hl : D.loops = 1 := by
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · obtain ⟨x⟩ := h.nonempty
      exact absurd x.isLt (by omega)
  rw [range_eq_empty g, empty_union] at h3
  refine ⟨u, c ⟨0, by omega⟩, ?_, h5 _⟩
  rw [← h3]
  refine congrArg Subgroup.closure ?_
  ext a
  constructor
  · rintro rfl
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact congrArg c (Fin.ext (by omega))

end Knot
