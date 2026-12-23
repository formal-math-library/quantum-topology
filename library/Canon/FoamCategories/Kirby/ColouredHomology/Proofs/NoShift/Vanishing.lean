/-
Parallels of the unknot with framing minus one have no homology in high degrees.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CableHomology
import Canon.Lemmas.Khovanov.CableBound.Crude
import Canon.Lemmas.Khovanov.CableBound.KinkedCircleDrawing
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorBound
import Canon.Lemmas.Khovanov.CableBound.KinkedCircleWord
import Canon.Lemmas.Khovanov.CableBound.TurnbackTwist
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedCircle
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Reversal
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.TubePoints
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# High degrees of parallels of the unknot with framing minus one

Parallels of a trivial knot in a tube with framing `-1`, `s` of them more in the direction of the
knot than against it, with any fields, have in `gl₂` homology nothing in homological degrees `h`
with `s² < 2 h`: their code is a full twist with a curl on each strand, closed up.

## Main results

* `FoamCat.KirbyColour.StatementNotions.vanishes_circleWord`: the bound for the word.
* `FoamCat.KirbyColour.StatementNotions.subsingleton_space_of_parallels`: the vanishing.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

open KhovanovB KhovanovB.PlatWord in
/-- A full twist with a curl on each strand, closed up, vanishes above the degree `0`. -/
theorem vanishes_circleWord {n : ℕ} (hn : 1 ≤ n) : Vanishes (circleWord n) 0 := by
  have h := vanishes_fullTwist n (peaks 0 n) (valleys 0 n) (n : ℤ)
    fun U V k hU hU' hV hV' => by
      refine (vanishes_crossings _).mono ?_
      rw [crossings_eq_zero fun x hx => ?_]
      · push_cast
        nlinarith
      · simp only [List.mem_append, peaks, valleys, List.mem_map] at hx
        rcases hx with ((⟨a, -, rfl⟩ | hx) | hx) | ⟨a, -, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (hU' x hx)
        · exact Or.inl (hV' x hx)
        · exact Or.inr ⟨_, rfl⟩
  have h' := (moves_kinkCable hn).below (peaks 0 n) (valleys 0 n) n h
  simpa [circleWord, closeRight] using h'

open Diagram in
/-- The cable of the code with one positive curl has no rational homology in high degrees. -/
theorem finrank_homology_cable_kinkCode_eq_zero {n : ℕ}
    (od : ((Example.kinkCode true).cable fun _ => n).Orientation) {h : ℤ} (j : ℤ) (h0 : 0 < h)
    (hh : (n : ℤ) ^ 2 - 2 * (Finset.univ.filter fun c =>
      ((Example.kinkCode true).cable fun _ => n).sign od c = -1).card < 2 * h) :
    finrank ℚ (KhovanovB.homology ℚ ((Example.kinkCode true).cable fun _ => n) od h j) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (KhovanovB.homology ℚ ((Example.kinkCode true).cable fun _ => 0) od h j) :=
      KhovanovB.subsingleton_homology_of_gt ℚ _ od j (by
        rw [(Example.kinkCode true).numCrossings_cable_const]
        simpa using h0)
    exact finrank_zero_of_subsingleton
  refine Nat.le_zero.1 ((KhovanovB.PermCube.finrank_homology_le_rank_ofPoints
    (KhovanovB.CableDrawing.circleSides.points n) (KhovanovB.CableDrawing.circleSides.loops_cable n)
    od h j).trans (le_of_eq ?_))
  refine vanishes_circleWord hn _ _ (KhovanovB.CableDrawing.draws_circleWord hn) _ _ ?_
  have hN : (((Example.kinkCode true).cable fun _ => n).numCrossings : ℤ) = (n : ℤ) ^ 2 := by
    simp [(Example.kinkCode true).numCrossings_cable_const,
      show (Example.kinkCode true).numCrossings = 1 from rfl, sq]
  have hw := Kirby.ExoticTrace.writhe_eq_numCrossings_sub _ od
  linarith

open Lasagna

open Lasagna.GlTwo in
/-- Two links with the same directions are isotopic, up to the numbering. -/
theorem exists_isotopicB_of_tangents_eq {n m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (h : RoundLink.tangents ⟨n, L⟩ = RoundLink.tangents ⟨m, L'⟩) :
    ∃ e : Fin n ≃ Fin m, (L'.sublink e.toEmbedding).IsotopicB L := by
  have himage : RoundLink.IsImage
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) ⟨n, L⟩ ⟨m, L'⟩ := by
    refine RoundLink.isImage_of_tangents (fun v hv => ?_) ?_
    · rw [← h]
      simpa [tangentMap_id] using hv
    · rw [← RoundLink.proj_image_tangents, ← h, RoundLink.proj_image_tangents]
      simp
  obtain ⟨e, θ, hθ⟩ := himage
  exact ⟨e, Knot.Link.isotopic_of_reparam θ (fun i => (hθ i).1) (fun i => (hθ i).2.1)
    (fun i => (hθ i).2.2.1) fun i t => (hθ i).2.2.2 t⟩

open Lasagna.GlTwo in
/-- **Parallels of a trivial knot with framing `-1` have no homology in high degrees**, whatever
fields frame them. -/
theorem subsingleton_space_of_parallels {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
    (hA : A.IsKhRTwo) {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube L)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) {K : SphereLink} {n : ℕ}
    (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hK : K.tangents = RoundLink.tangents ⟨n, J⟩) {p : Fin n → ℂ} (hp : Function.Injective p)
    (ε : Fin n → Bool) (hJ : ∀ l t, J l t = T 0 (Knot.Link.flip (ε l) t, p l)) {h : ℤ}
    (hh : ((n : ℤ) - 2 * (Finset.univ.filter fun l => ε l).card) ^ 2 < 2 * h) (j : ℤ) :
    Subsingleton (A.space K (h, j)) := by
  classical
  obtain ⟨g, D, F₁, K₁, hg, hD, hv, hmap⟩ := exists_isotopic_verticalMirror K
  -- the link of the record is the image of the parallels
  have htan : RoundLink.tangents ⟨F₁.n, F₁.link.mirror.toSphere⟩ =
      RoundLink.tangents ⟨n, J.mapDiffeo g⟩ := by
    rw [RoundLink.tangents_mapDiffeo, ← hK, hmap.1, hv.1]
    rfl
  obtain ⟨e, he⟩ := exists_isotopicB_of_tangents_eq _ _ htan
  obtain rfl : F₁.n = n := by simpa using Fintype.card_congr e
  obtain ⟨o, ho, hw⟩ := Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkCode hL
  obtain ⟨q, oE, P, comp, par, N, hq, hlk, hoE, hm, hN⟩ :=
    Kirby.ExoticTrace.exists_cable_of_parallels T ho (by rw [hw, hT, neg_neg]) F₁.n
  obtain ⟨L₀, hL₀⟩ := T.exists_constLink q hq
  obtain ⟨L₁, hL₁⟩ := T.exists_constLink (p ∘ e) (hp.comp e.injective)
  set ε' : Fin F₁.n → Bool := ε ∘ e
  have hsub : (J.mapDiffeo g).sublink e.toEmbedding = (L₁.reorient ε').mapDiffeo g :=
    Knot.Link.ext fun l t => by
      simp only [Knot.Link.sublink_apply, Knot.Link.mapDiffeo_apply, Knot.Link.reorient_apply,
        Equiv.toEmbedding_apply, hJ, hL₁]
      rfl
  rw [hsub] at he
  have hmirror : ∀ l t, ((L₀.reorient ε').sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
      Knot.sphereMirrorMap (T 0 (bif ε' l then -t else t, q l)) := fun l t => by
    show Knot.sphereMirrorMap (L₀ l (Knot.Link.flip (ε' l) t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hL₀]
    rfl
  obtain ⟨hiso, hdiag⟩ := hN ε' _ hmirror
  have hX : F₁.link.toSphere.IsotopicB (N.reorient ε').toSphere := by
    have h1 := LinkPoly.MortonCromwell.isotopic_sphereMirror ((he.symm.trans
      (isotopicB_mapDiffeo hg _).symm).trans
      ((T.isotopic_constLinks (hp.comp e.injective) hq hL₁ hL₀).reorient ε'))
    rw [LinkPoly.MortonCromwell.toSphere_mirror,
      LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at h1
    exact h1.trans hiso
  obtain ⟨od, hod⟩ := hm.exists_orientation_reorient ε'
  have hchain : Diagram.PD.PlanarChain
      (⟨D.toCode.1, D.toCode.2⟩ : Σ P : Diagram.PD, P.Orientation) ⟨_, od⟩ :=
    Diagram.PD.IsDiagramOfSphere.planarChain_of_isotopic hX
      ⟨F₁.link, Knot.Link.IsotopicB.refl _, F₁.diagram,
        ⟨F₁.comp, F₁.par, F₁.isMarking⟩, F₁.isProjectionOf.isDiagramOf⟩
      ⟨N.reorient ε', Knot.Link.IsotopicB.refl _, P.reorient ε',
        ⟨comp, _, hm.reorient ε' hod⟩, hdiag⟩
  have hPN : P.IsDiagramOf N := by
    have hmirror' : ∀ l t, (L₀.sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif (fun _ => false) l then -t else t, q l)) := fun l t => by
      show Knot.sphereMirrorMap (L₀ l t : EuclideanSpace ℝ (Fin 4)) = _
      rw [hL₀]
      rfl
    have h := (hN (fun _ => false) _ hmirror').2
    rwa [Knot.Link.reorient_false, Diagram.PlaneDiagram.reorient_false] at h
  have hε : (Finset.univ.filter fun l => ε' l).card = (Finset.univ.filter fun l => ε l).card :=
    Finset.card_equiv e (by simp [ε'])
  have hcard := hm.card_negative_reorient_of_linkingNumber hPN (δ := fun _ => false)
    (l := (Diagram.Example.kinkCode true).writhe o)
    (fun a b hab => by rw [hlk a b hab, hw, hT, if_pos rfl, neg_neg]) hod
  simp only [Bool.false_bne, hε, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, mul_zero, zero_mul, sub_zero, hw] at hcard
  rw [(Diagram.Example.kinkCode true).card_negative_cable_const o _ oE hoE] at hcard
  have h0 : ((Finset.univ.filter fun c =>
      (Diagram.Example.kinkCode true).sign o c = -1).card : ℤ) = 0 := by
    have h' := Kirby.ExoticTrace.writhe_eq_numCrossings_sub _ o
    have h1 : ((Diagram.Example.kinkCode true).numCrossings : ℤ) = 1 := rfl
    omega
  rw [h0] at hcard
  have hzero := fun i => finrank_homology_cable_kinkCode_eq_zero od (h := h) i
    (by nlinarith) (by rw [hcard]; linarith)
  -- the group of the record
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨f, -⟩ := hA.shellLaw so
  let E : A.space K (h, j) ≃ₗ[F] (khRTwoPart so D (h, j)).baseChange F :=
    A.transport g (preserves_of_isotopicRefl hg) _ K₁ hmap (h, j) ≪≫ₗ f D F₁ hD K₁ hv (h, j)
  set i := -j - ((D.numNegative : ℤ) - D.numPositive)
  obtain ⟨e₁⟩ := D.nonempty_khovanovHomologyPart_linearEquiv (so D) h i
  obtain ⟨e₂⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℤ hchain h i
  have := KhovanovB.finite_homology_int D.toCode.1 D.toCode.2 h i
  have : Module.Finite ℤ (khRTwoPart so D (h, j)) := Module.Finite.equiv e₁.symm
  obtain ⟨hfin, hrank⟩ :=
    Submodule.finiteDimensional_baseChange_and_finrank_eq F (khRTwoPart so D (h, j))
  have : FiniteDimensional F (A.space K (h, j)) := Module.Finite.equiv E.symm
  refine (Module.finrank_zero_iff (R := F)).1 ?_
  rw [E.finrank_eq, hrank]
  refine ((e₁.trans e₂).finrank_eq).trans ?_
  have hr := hzero i
  rwa [KhovanovB.finrank_homology_rat] at hr

end FoamCat.KirbyColour.StatementNotions

end
