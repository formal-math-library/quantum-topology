/-
Moves have the values of their cobordisms, with one pigment.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Writhe
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.MoveTriangle
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.SameEnds
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.PlanarFlat
import Canon.Lemmas.FloerLinks.RootValue.DiscBoundary
import Canon.Lemmas.FloerLinks.RootValue.MoveSinglePigment

/-!
# Moves with one pigment

In the plain direction a move is a piece of discs whose boundary has two, two or three components
for the three moves, so the Euler characteristic of the foam with the walls is one, zero or zero,
as is the growth of the writhe of the traced diagrams.  So a move has the value of an annulus on
each component of the link, and all events have the values of their cobordisms.

## Main results

* `FloerLinks.OnePigment.hasSphereValue_of_isMoveEvent`.
* `FloerLinks.OnePigment.hasEventValues`: **all events have the values of their cobordisms.**
-/

noncomputable section

open GlFoam hiding Space
open GlFoam.Triangulation FoamCat Knot Set AlgebraicTopology
open FloerLinks.RootValue FloerLinks.TangleMaps FloerLinks.Monochrome FloerLinks.OneLine
open FloerLinks.MovePlacement (IsArcIndex)
open FurtherNotions.CobordismSign

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m a k k' : ℕ}

/-- The writhe is that inside and that outside. -/
theorem sum_crossingSign_split (D : DrawnDiagram) (m : ℕ)
    [DecidablePred fun c : Fin D.numCrossings => D.IsPositive c] :
    (∑ c, if D.IsPositive c then 1 else -1 : ℤ) =
      (∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then D.crossingSign c else 0) +
        ∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then 0 else D.crossingSign c := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : m ≤ (c : ℕ) <;> by_cases hp : D.IsPositive c <;>
    simp [hc, hp, DrawnDiagram.crossingSign]

open Classical in
/-- The plain direction of a first move raises the writhe by one. -/
theorem sum_crossingSign_of_firstMove (hA : AgreeOutside X.diagram Y.diagram U m)
    (hn : X.diagram.numCrossings = m + k) (hn' : Y.diagram.numCrossings = m + k')
    (hkk : k + k' = 1) (hdir : IsPlainDirection X.diagram Y.diagram m 1 k) :
    (∑ c, if Y.diagram.IsPositive c then 1 else -1 : ℤ) =
      (∑ c, if X.diagram.IsPositive c then 1 else -1) + 1 := by
  rw [sum_crossingSign_split X.diagram m, sum_crossingSign_split Y.diagram m,
    MoveWrithe.sum_outer_eq hA]
  have none : ∀ D : DrawnDiagram, D.numCrossings = m →
      (∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then D.crossingSign c else 0) = 0 :=
    fun D hD => Finset.sum_eq_zero fun c _ => if_neg (by omega)
  have one : ∀ (D : DrawnDiagram) (hD : D.numCrossings = m + 1),
      (∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then D.crossingSign c else 0) =
        D.crossingSign ⟨m, by omega⟩ := fun D hD => by
    rw [Finset.sum_eq_single ⟨m, by omega⟩ (fun c _ hne => if_neg fun h => hne (Fin.ext (show
      (c : ℕ) = m by omega))) (fun h => absurd (Finset.mem_univ _) h), if_pos le_rfl]
  rcases hdir rfl with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · obtain rfl : k' = 1 := by omega
    rw [one _ hn', none _ (by simpa using hn), DrawnDiagram.crossingSign,
      if_pos (hp ⟨m, by omega⟩ le_rfl)]
    ring
  · obtain rfl : k' = 0 := by omega
    rw [none _ (by simpa using hn'), one _ hn, DrawnDiagram.crossingSign,
      if_neg (hp ⟨m, by omega⟩ le_rfl)]
    ring

open Classical in
/-- **A move in the plain direction has the value of an annulus.** -/
theorem exists_isRootNormal_of_plainMove {F : GradedChainMap 1 X.diagram Y.diagram 0}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm 1)} (hA : AgreeOutside X.diagram Y.diagram U m)
    (hk : IsMoveKind a k k') (hs : IsMoveShape X.diagram U m a k)
    (hs' : IsMoveShape Y.diagram U m a k') {L L' : Fin a → ℕ}
    {g : Fin a → ℕ → Fin X.diagram.numEdges} {g' : Fin a → ℕ → Fin Y.diagram.numEdges}
    (h : IsArcIndex X.diagram U L g) (h' : IsArcIndex Y.diagram U L' g')
    (hends : ∀ i, Y.diagram.tail (g' i 0) = X.diagram.tail (g i 0) ∧
      Y.diagram.head (g' i (L' i - 1)) = X.diagram.head (g i (L i - 1)))
    (hw : 2 ≤ a → (∑ c, if X.diagram.IsPositive c then 1 else -1 : ℤ) =
      ∑ c, if Y.diagram.IsPositive c then 1 else -1)
    (hloc : IsLocalMapWith U m tf F) (hdir : IsPlainDirection X.diagram Y.diagram m a k)
    (hn : IsNormalized U m (a = 3) F) :
    ∃ p, 2 * p = LocalMaps.rootLevel Y.diagram - LocalMaps.rootLevel X.diagram ∧
      IsRootNormal p F := by
  obtain ⟨hU, -, hUi, hD, hD', hfit, -⟩ := id hA
  have h1 := thickness_orientedState hD
  have h1' := thickness_orientedState hD'
  obtain ⟨T, W, hT, hnorm⟩ := exists_isRootNormal_piecePower hA hk hs hs' hloc hn
  refine ⟨piecePower W, ?_, hnorm⟩
  have hthin := thickness_of_discs hT.strict hT.closed hT.discs hT.realized hT.thin hT.thinTop
  obtain ⟨j, hj⟩ := even_eulerChar_add W hthin (isFillable_monochrome (N := 1) hD 0)
    (isFillable_monochrome (N := 1) hD' 0)
  -- the Euler characteristic of the foam
  have hwall : HasEulerValue (outerStrips U (X.diagram.resolution (orientedState X.diagram)))
      (a : ℤ) := by
    have hv := Locality.hasEulerValue_wallSurface (N := 1) U
      (X.diagram.resolution (orientedState X.diagram)) (γ := fun _ => {0}) (a := 0) (fun _ => rfl)
      fun _ => True
    rwa [if_pos trivial, eulerOf_leaving_orientedState hU hUi hfit h hD] at hv
  have hχ := hT.eulerChar_add_ncard hwall
  rw [ncard_rimEnds_orientedState hU hUi hfit h hD] at hχ
  have hs0 := fun i => (hends i).1
  have he0 := fun i => (hends i).2
  have hn₁ := hs.1
  have hn₂ := hs'.1
  suffices hgoal : eulerChar W.vertex Finset.univ =
      (∑ c, if Y.diagram.IsPositive c then 1 else -1 : ℤ) -
        ∑ c, if X.diagram.IsPositive c then 1 else -1 by
    simp only [piecePower, LocalMaps.rootLevel]
    rw [hj, show (j + j) / 2 = j by omega]
    omega
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · rw [(rimCount_eq_two_of_firstMove hA h h' hs0 he0 hn₁ hn₂).1] at hχ
    rw [sum_crossingSign_of_firstMove hA hn₁ hn₂ rfl hdir]
    omega
  · rw [(rimCount_eq_two_of_firstMove hA.symm h' h (fun i => (hs0 i).symm)
      (fun i => (he0 i).symm) hn₂ hn₁).2] at hχ
    rw [sum_crossingSign_of_firstMove hA hn₁ hn₂ rfl hdir]
    omega
  · rw [(rimCount_eq_two_of_secondMove hA h h' hs0 he0 hs hn₂).1] at hχ
    rw [hw le_rfl]
    omega
  · rw [(rimCount_eq_two_of_secondMove hA.symm h' h (fun i => (hs0 i).symm)
      (fun i => (he0 i).symm) hs' hn₁).2] at hχ
    rw [hw le_rfl]
    omega
  · obtain ⟨T', W', hT', hW', -⟩ := exists_foam_of_isNormalized hn
    rw [show ((3 : ℕ) = 3) = True from eq_self 3] at hT'
    rw [rimCount_eq_three_of_thirdMove hA h h' hs0 he0 hs hs'
      (exists_linked_bottom_of_through hU hW' hT' h1)
      (exists_linked_top_of_through hU hW' hT' h1')] at hχ
    rw [hw (by norm_num)]
    omega

open Classical in
/-- **A move has the value of an annulus on each component.** -/
theorem hasSphereValue_of_isMoveEvent {R : Type} [CommRing R] {E : LinkCobordism X.link Y.link}
    {f : KhR 1 R X.diagram →ₗ[R] KhR 1 R Y.diagram} (h : IsMoveEvent 1 R X Y E f) :
    HasSphereValue X Y (eulerCharacteristic E.surface) (sign E • f) := by
  obtain ⟨U, F, Φ, t₀, hF, rfl, htr, hchart, hrest, -⟩ := h
  obtain ⟨m, a, k, k', G, tf, tg, hA, hk, hs, hs', hloc, hloc', hinv, -, hn⟩ := hF.exists_pieces
  rw [LinkCobordism.eulerCharacteristic_of_traced E _ htr.1 htr.2, sign_of_traced E _ htr.1 htr.2,
    one_smul]
  have hfam := MoveWrithe.isDiscFamily_of_isTracedBy htr hchart hrest
  obtain ⟨L, g, L', g', hi, hi', hends⟩ := exists_alikeArcs hA hs hs' hfam
  have hw : 2 ≤ a → (∑ c, if X.diagram.IsPositive c then 1 else -1 : ℤ) =
      ∑ c, if Y.diagram.IsPositive c then 1 else -1 :=
    fun ha => MoveWrithe.sum_crossingSign_eq hA ha hs hs' hfam
  rcases hn with ⟨hdir, hnorm⟩ | ⟨hdir, hnorm⟩
  · obtain ⟨p, hp, hval⟩ :=
      exists_isRootNormal_of_plainMove hA hk hs hs' hi hi' hends hw hloc hdir hnorm
    exact ⟨p, 0, F, rfl, by omega, hval⟩
  · obtain ⟨p, hp, hval⟩ := exists_isRootNormal_of_plainMove hA.symm (isMoveKind_swap hk) hs' hs
      hi' hi (fun i => ⟨(hends i).1.symm, (hends i).2.symm⟩) (fun ha => (hw ha).symm) hloc' hdir
      hnorm
    exact ⟨-p, 0, F, rfl, by omega,
      ((isRootBalanced_of_isRootNormal hval).inverse hinv.symm).isRootNormal Y.uncoloured⟩

/-- **With one pigment all events have the values of their cobordisms.** -/
theorem hasEventValues {R : Type} [CommRing R] : HasEventValues R := by
  rintro X Y E f (h | h | h)
  exacts [hasSphereValue_of_isPlanarEvent h, hasSphereValue_of_isMoveEvent h,
    hasSphereValue_of_isFlatEvent h]

end FloerLinks.OnePigment

end
