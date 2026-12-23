/-
Labelled states of a drawn link and of the link with one circle more.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.KhRTwo.CircleChains
import Canon.Bridge.Proofs.KhRTwo.Degrees
import Canon.Bridge.Proofs.KhRTwo.OutsideEquiv
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Bridge.Proofs.KhRTwo.PlanarCodes
import Canon.Bridge.Proofs.KhRTwo.RelabelledStates
import Canon.Bridge.Proofs.LevineZemke.NeckCutting

/-!
# One circle more

Let `W` be a drawn link that is `Z` with one circle more, without crossings.  The circle is put into
labelled states and taken out of them again.  Cutting the neck of the circle shows that a chain map
between the states of the two links that keeps all that `Z` has is an integral multiple of one of
these.

## Main definitions

* `KhRTwo.IsAddedCircle`: `W` has one circle more than `Z`;
* `KhRTwo.circleIn`, `KhRTwo.circleOut`: the circle is put in and taken out.

## Main results

* `KhRTwo.IsAddedCircle.exists_eq_smul_circleIn`, `KhRTwo.IsAddedCircle.exists_eq_smul_circleOut`:
  maps that keep all that `Z` has.
-/

noncomputable section

open Canon Canon.LinkHomology

namespace KhRTwo

variable {Z W : Canon.DrawnDiagram}

/-- The drawn link `W` is `Z` with one circle more: the correspondence `M` of the codes keeps the
crossings, the winding colours and the arcs over the plane. -/
structure IsAddedCircle (Z W : Canon.DrawnDiagram)
    (M : Z.diagram.addCircle.Relabelling W.diagram) : Prop where
  crossing : ∀ k : Fin Z.diagram.numCrossings,
    W.drawing.crossingPoint (M.crossing k) = Z.drawing.crossingPoint k
  colour : ∀ p, windingColour W (M.point (keptPoint Z.diagram p)) = windingColour Z p
  isOver : ∀ p y, IsOver Z p y → IsOver W (M.point (keptPoint Z.diagram p)) y

/-- The circle is put in. -/
def circleIn (M : Z.diagram.addCircle.Relabelling W.diagram) :
    Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram :=
  relabelChains ℤ M ∘ₗ birthChains ℤ Z.diagram

/-- The circle is taken out. -/
def circleOut (M : Z.diagram.addCircle.Relabelling W.diagram) :
    Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ Z.diagram :=
  deathChains ℤ Z.diagram ∘ₗ relabelChains ℤ M.inverse

/-- The dot on the circle. -/
def circleDot (M : Z.diagram.addCircle.Relabelling W.diagram) :
    Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ W.diagram :=
  pointDot ℤ W.diagram (M.point (newPoint Z.diagram))

/-- A labelled state that a relabelling reaches comes from one with the same choices and degrees. -/
theorem exists_of_relabelChains_ne_zero {D D' : LinkDiagram} (M : D.Relabelling D')
    (hD : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {v : Chains ℤ D} {g'}
    (h : relabelChains ℤ M v g' ≠ 0) : ∃ g, v g ≠ 0 ∧ (∀ x, x ∈ g.state ↔ M.crossing x ∈ g'.state) ∧
      g.homologicalDegree = g'.homologicalDegree ∧ g.quantumDegree = g'.quantumDegree := by
  have hD' := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hD
  obtain ⟨g, hst, hhom, hq, hg⟩ := exists_relabelled M.inverse hD hD' g'
  refine ⟨g, fun h0 => h ((hg _).1 ?_), fun x => ?_, hhom, hq⟩
  · exact (congrFun (LinearMap.congr_fun (relabelChains_inverse_comp M hD' hD) v) g).trans h0
  · rw [hst, Finset.mem_image]
    exact ⟨fun ⟨x', hx', e⟩ => (M.crossing.symm_apply_eq.1 e) ▸ hx',
      fun hx => ⟨_, hx, M.crossing.symm_apply_apply x⟩⟩

variable {M : Z.diagram.addCircle.Relabelling W.diagram}

/-- A labelled state in the image comes from one with the same choices of degree one less. -/
theorem exists_of_circleIn_ne_zero {v : Chains ℤ Z.diagram} {g'} (h : circleIn M v g' ≠ 0) :
    ∃ g, v g ≠ 0 ∧ (∀ x, x ∈ g.state ↔ M.crossing x ∈ g'.state) ∧
      g.homologicalDegree = g'.homologicalDegree ∧ g.quantumDegree + 1 = g'.quantumDegree := by
  obtain ⟨k, hk, hst, hhom, hq⟩ :=
    exists_of_relabelChains_ne_zero M W.drawing.isPlanar_ofLinkDiagram h
  obtain ⟨ℓ, g, rfl⟩ := exists_addLabel k
  rw [birthChains_addLabel] at hk
  refine ⟨g, right_ne_zero_of_mul hk, hst, hhom, ?_⟩
  rw [← hq, quantumDegree_addLabel]
  cases ℓ
  · rfl
  · exact absurd rfl (left_ne_zero_of_mul hk)

/-- The same for the circle taken out. -/
theorem exists_of_circleOut_ne_zero {v : Chains ℤ W.diagram} {g} (h : circleOut M v g ≠ 0) :
    ∃ g', v g' ≠ 0 ∧ (∀ x, M.crossing x ∈ g'.state ↔ x ∈ g.state) ∧
      g'.homologicalDegree = g.homologicalDegree ∧ g'.quantumDegree + 1 = g.quantumDegree := by
  rw [circleOut, LinearMap.comp_apply, deathChains_apply] at h
  obtain ⟨g', hg', hst, hhom, hq⟩ := exists_of_relabelChains_ne_zero M.inverse
    (LinkDiagram.SlidTriangle.isPlanar_of_relabelling M W.drawing.isPlanar_ofLinkDiagram) h
  refine ⟨g', hg', fun x => ?_, hhom, ?_⟩
  · rw [hst, show M.inverse.crossing (M.crossing x) = x from M.crossing.symm_apply_apply x]
    rfl
  · rw [hq, quantumDegree_addLabel]
    exact neg_add_cancel_right _ (1 : ℤ)

/-- A dot keeps the choices and lowers the degree by two. -/
theorem exists_of_pointDot_ne_zero {D : LinkDiagram} {p : MarkedPoint D.toUnorientedDiagram}
    {v : Chains ℤ D} {g'} (h : pointDot ℤ D p v g' ≠ 0) : ∃ g, v g ≠ 0 ∧ g.state = g'.state ∧
      g.homologicalDegree = g'.homologicalDegree ∧ g.quantumDegree + -2 = g'.quantumDegree := by
  classical
  obtain ⟨B, y⟩ := g'
  rw [pointDot_apply] at h
  split_ifs at h with hy
  · refine ⟨_, h, rfl, rfl, ?_⟩
    have hsum : ∑ C, (Function.update y (markedCircle p B) .one C).degree =
        ∑ C, (y C).degree + 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (markedCircle p B)),
        ← Finset.add_sum_erase _ (fun C => (y C).degree) (Finset.mem_univ (markedCircle p B)), hy,
        Function.update_self, Finset.sum_congr rfl fun C hC => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hC)]]
      simp [KhovanovLabel.degree]
      ring
    simp only [KhovanovGenerator.quantumDegree, KhovanovGenerator.bracketDegree]
    erw [hsum]
    ring
  · exact absurd rfl h

/-- **Cutting the neck** of the circle. -/
theorem circleIn_comp_circleOut_add (M : Z.diagram.addCircle.Relabelling W.diagram) :
    circleIn M ∘ₗ circleOut M ∘ₗ circleDot M + circleDot M ∘ₗ circleIn M ∘ₗ circleOut M =
      LinearMap.id := by
  have hW := W.drawing.isPlanar_ofLinkDiagram
  have hZ := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hW
  have hdot : ∀ w, circleDot M (relabelChains ℤ M w) =
      relabelChains ℤ M (pointDot ℤ _ (newPoint Z.diagram) w) := fun w =>
    (LinearMap.congr_fun (relabelChains_comp_pointDot M hZ hW (newPoint Z.diagram)) w).symm
  have hout : ∀ w, circleOut M (relabelChains ℤ M w) = deathChains ℤ Z.diagram w := fun w =>
    congrArg (deathChains ℤ Z.diagram)
      (LinearMap.congr_fun (relabelChains_inverse_comp M hZ hW) w)
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, relabelChains ℤ M w = v :=
    ⟨_, LinearMap.congr_fun (relabelChains_inverse_comp M.inverse hW hZ) v⟩
  have h := congrArg (relabelChains ℤ M)
    (LinearMap.congr_fun (pointDot_mul_rebirthChains_add ℤ Z.diagram) w)
  rw [LinearMap.add_apply, map_add, add_comm] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hdot, hout]
  exact (congrArg _ (hdot _)).trans h

/-- The circle put in does not meet the dots on what `Z` has. -/
theorem IsAddedCircle.signedDot_comp_circleIn (h : IsAddedCircle Z W M)
    (p : MarkedPoint Z.diagram.toUnorientedDiagram) :
    signedDot ℤ W (M.point (keptPoint Z.diagram p)) ∘ₗ circleIn M =
      circleIn M ∘ₗ signedDot ℤ Z p := by
  have hW := W.drawing.isPlanar_ofLinkDiagram
  have hZ := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hW
  rw [signedDot, signedDot, h.colour, LinearMap.smul_comp, LinearMap.comp_smul, circleIn,
    ← LinearMap.comp_assoc, ← relabelChains_comp_pointDot M hZ hW, LinearMap.comp_assoc,
    ← birthChains_comp_pointDot, LinearMap.comp_assoc]

/-- Nor does the circle taken out. -/
theorem IsAddedCircle.signedDot_comp_circleOut (h : IsAddedCircle Z W M)
    (p : MarkedPoint Z.diagram.toUnorientedDiagram) :
    signedDot ℤ Z p ∘ₗ circleOut M =
      circleOut M ∘ₗ signedDot ℤ W (M.point (keptPoint Z.diagram p)) := by
  have hW := W.drawing.isPlanar_ofLinkDiagram
  have hZ := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hW
  have e := relabelChains_comp_pointDot (R := ℤ) M.inverse hW hZ
    (M.point (keptPoint Z.diagram p))
  rw [M.point_inverse_point] at e
  rw [signedDot, signedDot, h.colour, LinearMap.smul_comp, LinearMap.comp_smul, circleOut,
    LinearMap.comp_assoc, e, ← LinearMap.comp_assoc, ← deathChains_comp_pointDot,
    LinearMap.comp_assoc]

variable {S : Set (ℝ × ℝ)}

/-- What `Z` has is found again in `W`. -/
theorem IsAddedCircle.matches_id (h : IsAddedCircle Z W M) : Matches Z W id S where
  crossing x _ := ⟨M.crossing x, h.crossing x⟩
  arc y _ p hp := ⟨_, h.isOver p y hp⟩

/-- Putting the circle in keeps what `Z` has. -/
theorem IsAddedCircle.keepsOutside_circleIn (h : IsAddedCircle Z W M) :
    KeepsOutside Z W id S (circleIn M) where
  state v g' hv := by
    obtain ⟨g, hg, hst, -⟩ := exists_of_circleIn_ne_zero hv
    refine ⟨g, hg, fun x x' _ e => ?_⟩
    obtain rfl : M.crossing x = x' :=
      crossingPoint_injective W.drawing ((h.crossing x).trans e.symm)
    exact hst x
  dot y _ q q' hq hq' := by
    rw [signedDot_eq_of_samePlace ℤ (hq'.samePlace (h.isOver q y hq)), h.signedDot_comp_circleIn]

/-- So does taking it out. -/
theorem IsAddedCircle.keepsOutside_circleOut (h : IsAddedCircle Z W M) :
    KeepsOutside W Z id S (circleOut M) where
  state v g hv := by
    obtain ⟨g', hg', hst, -⟩ := exists_of_circleOut_ne_zero hv
    refine ⟨g', hg', fun x' x _ e => ?_⟩
    obtain rfl : M.crossing x = x' := crossingPoint_injective W.drawing ((h.crossing x).trans e)
    exact hst x
  dot y _ q' q hq' hq := by
    rw [signedDot_eq_of_samePlace ℤ (hq'.samePlace (h.isOver q y hq)), h.signedDot_comp_circleOut]

/-- So does the dot on the circle. -/
theorem keepsOutside_circleDot : KeepsOutside W W id S (circleDot M) where
  state v g' hv := by
    obtain ⟨g, hg, hst, -⟩ := exists_of_pointDot_ne_zero hv
    exact ⟨g, hg, fun x x' _ e => by rw [crossingPoint_injective W.drawing e, hst]⟩
  dot y _ q q' hq hq' := by
    rw [signedDot_eq_of_samePlace ℤ (hq'.samePlace hq), signedDot, LinearMap.smul_comp,
      LinearMap.comp_smul]
    exact congrArg _ (pointDot_comm ℤ W.diagram _ _)

/-- All three commute with the differentials. -/
theorem comm_circle (M : Z.diagram.addCircle.Relabelling W.diagram) :
    khovanovDifferential ℤ W.diagram ∘ₗ circleIn M =
      circleIn M ∘ₗ khovanovDifferential ℤ Z.diagram ∧
    khovanovDifferential ℤ Z.diagram ∘ₗ circleOut M =
      circleOut M ∘ₗ khovanovDifferential ℤ W.diagram ∧
    khovanovDifferential ℤ W.diagram ∘ₗ circleDot M =
      circleDot M ∘ₗ khovanovDifferential ℤ W.diagram := by
  have hW := W.drawing.isPlanar_ofLinkDiagram
  have hZ := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hW
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun w => ?_,
    khovanovDifferential_comp_pointDot ℤ W.diagram (isPlanar_code hW) _⟩
  · exact (LinearMap.congr_fun (khovanovDifferential_comp_relabelChains M hZ hW) _).trans
      (congrArg (relabelChains ℤ M) (LinearMap.congr_fun khovanovDifferential_comp_birthChains v))
  · exact (LinearMap.congr_fun khovanovDifferential_comp_deathChains _).trans
      (congrArg (deathChains ℤ Z.diagram)
        (LinearMap.congr_fun (khovanovDifferential_comp_relabelChains M.inverse hW hZ) w))

/-- Two raise the degree by one, the dot lowers it by two. -/
theorem raisesDegree_circle (M : Z.diagram.addCircle.Relabelling W.diagram) :
    RaisesDegree Z W 1 (circleIn M) ∧ RaisesDegree W Z 1 (circleOut M) ∧
      RaisesDegree W W (-2) (circleDot M) := by
  refine ⟨fun v g' hv => ?_, fun v g' hv => ?_, fun v g' hv => ?_⟩
  · obtain ⟨g, hg, -, h⟩ := exists_of_circleIn_ne_zero hv
    exact ⟨g, hg, h⟩
  · obtain ⟨g, hg, -, h⟩ := exists_of_circleOut_ne_zero hv
    exact ⟨g, hg, h⟩
  · obtain ⟨g, hg, -, h⟩ := exists_of_pointDot_ne_zero hv
    exact ⟨g, hg, h⟩

/-- Maps that keep what lies over `S` in place compose. -/
theorem KeepsOutside.comp_id {V : Canon.DrawnDiagram}
    {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram} (hG : KeepsOutside W V id S G)
    (hF : KeepsOutside Z W id S F) (hm : Matches Z W id S) : KeepsOutside Z V id S (G ∘ₗ F) :=
  KeepsOutside.comp (h := id) (k := id) (by rwa [Set.image_id]) hF hm

section Multiples

variable (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S) (hover : ∀ p, ∃ y ∈ S, IsOver Z p y)
include hcross hover

/-- A chain map of degree zero that keeps everything is an integer. -/
theorem KeepsOutside.exists_eq_smul_id {E : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
    (hE : KeepsOutside Z Z id S E) (hdeg : RaisesDegree Z Z 0 E)
    (hd : khovanovDifferential ℤ Z.diagram ∘ₗ E = E ∘ₗ khovanovDifferential ℤ Z.diagram) :
    ∃ n : ℤ, E = n • LinearMap.id :=
  hE.exists_eq_smul (fun x _ hx => absurd (hcross x) hx) (fun B k => by
    obtain ⟨q, hq⟩ := markedCircle_surjective B k
    obtain ⟨y, hy, hqy⟩ := hover q
    exact ⟨q, y, hy, hqy, hq⟩) (fun v g' hv => by simpa using hdeg v g' hv) hd

/-- **Maps that put a circle in.**  A chain map that keeps all that `Z` has and raises the degree by
one is a multiple of the circle put in. -/
theorem IsAddedCircle.exists_eq_smul_circleIn (h : IsAddedCircle Z W M)
    {G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram} (hG : KeepsOutside Z W id S G)
    (hdeg : RaisesDegree Z W 1 G)
    (hd : khovanovDifferential ℤ W.diagram ∘ₗ G = G ∘ₗ khovanovDifferential ℤ Z.diagram) :
    ∃ n : ℤ, G = n • circleIn M := by
  obtain ⟨-, cout, cdot⟩ := comm_circle M
  obtain ⟨-, dout, ddot⟩ := raisesDegree_circle M
  obtain ⟨n, hn⟩ := KeepsOutside.exists_eq_smul_id hcross hover
    (h.keepsOutside_circleOut.comp_id (keepsOutside_circleDot.comp_id hG h.matches_id) h.matches_id)
    (dout.comp (ddot.comp hdeg)) (comm_comp cout (comm_comp cdot hd))
  have h0 := (h.keepsOutside_circleOut.comp_id hG h.matches_id).eq_zero
    (fun x _ hx => absurd (hcross x) hx) hover zero_lt_two (dout.comp hdeg)
  have e := congrArg (· ∘ₗ G) (circleIn_comp_circleOut_add M)
  simp only [LinearMap.add_comp, LinearMap.comp_assoc, hn, h0, LinearMap.comp_zero, add_zero,
    LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_id] at e
  exact ⟨n, e.symm⟩

/-- **Maps that take a circle out.**  A chain map that keeps all that `Z` has and raises the degree
by one is a multiple of the circle taken out. -/
theorem IsAddedCircle.exists_eq_smul_circleOut (h : IsAddedCircle Z W M)
    {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ Z.diagram} (hG : KeepsOutside W Z id S G)
    (hdeg : RaisesDegree W Z 1 G)
    (hd : khovanovDifferential ℤ Z.diagram ∘ₗ G = G ∘ₗ khovanovDifferential ℤ W.diagram) :
    ∃ n : ℤ, G = n • circleOut M := by
  obtain ⟨cin, -, cdot⟩ := comm_circle M
  obtain ⟨din, -, ddot⟩ := raisesDegree_circle M
  obtain ⟨n, hn⟩ := KeepsOutside.exists_eq_smul_id hcross hover
    (hG.comp_id (keepsOutside_circleDot.comp_id h.keepsOutside_circleIn h.matches_id) h.matches_id)
    (hdeg.comp (ddot.comp din)) (comm_comp hd (comm_comp cdot cin))
  have h0 := (hG.comp_id h.keepsOutside_circleIn h.matches_id).eq_zero
    (fun x _ hx => absurd (hcross x) hx) hover zero_lt_two (hdeg.comp din)
  have e := congrArg (G ∘ₗ ·) (circleIn_comp_circleOut_add M)
  rw [← LinearMap.comp_assoc] at hn
  simp only [LinearMap.comp_add, ← LinearMap.comp_assoc, hn, h0, LinearMap.zero_comp, zero_add,
    LinearMap.comp_id, LinearMap.smul_comp, LinearMap.id_comp] at e
  exact ⟨n, e.symm⟩

end Multiples

end KhRTwo

end
