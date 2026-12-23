/-
Invariance of Khovanov homology under the third Reidemeister move: proof.
-/
import Canon.Khovanov.ReidemeisterIII.Statements
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.ResolveRange
import Canon.Lemmas.KhovanovR3.LeePosition
import Canon.Lemmas.KhovanovR3.LeeSplitting
import Canon.Lemmas.KhovanovR3.SmoothedTriangleCode
import Canon.Lemmas.KhovanovR3.TriangleChains
import Canon.Lemmas.StatementNotions.TriangleIdentification

/-!
# Proof of the invariance of Khovanov homology under the third Reidemeister move

The proof is Lee's.  In the cube of resolutions of each of the two diagrams the enhanced states
over `000` and over the state in which the triangle is a small circle (`010` in `D`, `100` in
`D'`) are matched with their images under two edge maps; cancelling the matched pairs splits
the chains into two acyclic subcomplexes and the subcomplex `X₁` of the chains `v + β v`, and
the complexes left over by the two diagrams are identified by the bijection of the remaining
enhanced states.

## Main results

* `KhovanovB.homology_reidemeisterIII_proved`: the statement, from Lee's splitting
  `KhovanovR3.IsLeePosition.exists_splitting_eq`.
-/

namespace KhovanovB

open Diagram KhovanovR3 StatementNotions

universe u

/- The statement is elaborated where the supremum of submodules is found through
`ConditionallyCompletePartialOrderSup`; the same path is preferred here, so that the proved
theorem has the same type, term for term. -/
attribute [local instance 2000] ConditionallyCompletePartialOrderSup.toSupSet

/-- **Invariance of Khovanov homology under the third Reidemeister move**, proved.

Route: (1) an oriented third Reidemeister move between planar codes moves a strand across a
triangle, up to a relabelling (`KhovanovR3.exists_isFlipVia`); the cubes of resolutions of the
two codes have matchings that leave the same complex up to signs
(`KhovanovR3.exists_cube_matchings_of_isFlipVia`), so the homologies of the brackets are
isomorphic, and the move keeps the numbers of positive and of negative crossings
(`KhovanovB.nonempty_homologyEquiv_of_orientedTriangle`).  (2) The hypotheses put the move in
Lee's position (`StatementNotions.isLeePosition_of_isOmega3At`), in which the cubes of circles of
`D` and of `D'`, the second with its crossings named through `e`, are the two cubes of a triangle
(`KhovanovR3.IsLeePosition.isTrianglePair`).  The smoothed codes are equal because smoothing the
three crossings cuts the arcs of the two codes in the same way
(`KhovanovR3.IsLeePosition.resolve_last_three_eq`).  In `D` the enhanced states over `000` are
matched with those over `010` in which the small circle is labelled `x`, and those over `010`
in which it is labelled `1` with those over `110`; the matched entries of the differential are
signs, so the pairs can be cancelled (`MatchingSplitting.isCancellation_of_matching`): with the
inverse `ψ` of the matched block, the chains `v - ψ (d v)` for `v` over the remaining states,
which are the states of `P 1 0` and `P₁`, form `X 0`, the first entries of the two families of
matched pairs span the acyclic `X 1` and `X 2` with their differentials, and everything is
homogeneous (`MatchingSplitting.IsCancellation.splitting`).  The first entries of the first family
span `P 0 0` and those of the second the image of `P 1 1` under `t`
(`KhovanovR3.IsTriangleMatching.exists_splitOff_eq_iff`).  On the remaining states `-ψ ∘ d` is
`t` after the absolute value of the edge maps out of `100`, because `a` and `b` are consecutive,
which makes the signs of the two edges cancel
(`KhovanovR3.IsTriangleMatching.cancellation_chains`); this is `t ∘ δ` on `P 1 0` and zero on `P₁`
(`KhovanovB.vecMulLinear_natAbs_incidence_eq_edgeMap`).  The same holds in `D'` with the small
circle over `100`.  The remaining enhanced states of the two diagrams correspond bijectively, each
to the one with the corresponding state and the same labels at the points off the triangle
(`KhovanovR3.IsLeePosition.exists_partnerEquiv`), which is the one to which the planar isotopy
carries it (`StatementNotions.existsUnique_isCarriedTo`); so on `P 1 0` and `P₁` the map `J` is the
map of chains that this bijection induces (`StatementNotions.triangleIdentification_apply_eq`,
`KhovanovR3.transport_partner_clauses`).  The
matrices that the two cancellations leave on the remaining enhanced states agree entry by entry,
all the rescaling signs being `1` for consecutive `a` and `b`
(`KhovanovR3.IsTrianglePair.conj_pW_d_incl_comm`, `KhovanovR3.IsLeePosition.transport_comm`), so
`ρ = (v ↦ v - ψ' (d' v)) ∘ J` is an isomorphism from `X 0` onto `Y 0` that commutes with the
differentials (`MatchingSplitting.IsCancellation.map_X₁`). -/
theorem homology_reidemeisterIII_proved (R : Type u) [CommRing R] (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (m : Bool × Bool × Bool)
    (hm : PD.IsOrientedReidemeisterMove (.inr (.inr m)) ⟨D, o⟩ ⟨D', o'⟩) :
    (∀ i j : ℤ, Nonempty (homology R D o i j ≃ₗ[R] homology R D' o' i j)) ∧
    ∀ (a b c : Fin D.numCrossings) (_ : (a : ℕ) + 3 = D.numCrossings)
      (_ : (b : ℕ) + 2 = D.numCrossings) (_ : (c : ℕ) + 1 = D.numCrossings)
      (x y z : Fin D.numCrossings × ZMod 4) (hx : x.1 = b)
      (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a)
      (hxo : D.isOver x = true) (hyo : D.isOver y = false) (hzo : D.isOver z = false)
      (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
      (_ : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
      (a' b' c' : Fin D'.numCrossings) (ha' : a' = e b) (hb' : b' = e a) (hc' : c' = e c)
      (r : Fin D.numCrossings → ZMod 4) (_ : ∀ k, k ≠ a → k ≠ b → k ≠ c → r k = 0)
      (Ψ : Fin D.numCrossings × ZMod 4 → Fin D'.numCrossings × ZMod 4)
      (hmove : D.IsOmega3At D' x y z e r Ψ)
      (x' : Fin D'.numCrossings × ZMod 4) (_ : x' = (a', x.2 + 2 + r b))
      (b₁ : Fin (D.resolve c false).numCrossings) (_ : (b₁ : ℕ) = b)
      (a₂ : ∀ j, Fin ((D.resolve c false).resolve b₁ j).numCrossings) (_ : ∀ j, (a₂ j : ℕ) = a)
      (b₁' : Fin (D'.resolve c' false).numCrossings) (_ : (b₁' : ℕ) = b')
      (a₂' : ∀ j, Fin ((D'.resolve c' false).resolve b₁' j).numCrossings)
      (_ : ∀ j, (a₂' j : ℕ) = a')
      (P : Bool → Bool → Submodule R (EnhancedState D → R)) (P₁ : Submodule R (EnhancedState D → R))
      (_ : ∀ i j, P i j = LinearMap.range (resolveIncl R D c false ∘ₗ
        resolveIncl R (D.resolve c false) b₁ j ∘ₗ
        resolveIncl R ((D.resolve c false).resolve b₁ j) (a₂ j) i))
      (_ : P₁ = LinearMap.range (resolveIncl R D c true))
      (Q : Bool → Bool → Submodule R (EnhancedState D' → R))
      (Q₁ : Submodule R (EnhancedState D' → R))
      (_ : ∀ i j, Q i j = LinearMap.range (resolveIncl R D' c' false ∘ₗ
        resolveIncl R (D'.resolve c' false) b₁' j ∘ₗ
        resolveIncl R ((D'.resolve c' false).resolve b₁' j) (a₂' j) i))
      (_ : Q₁ = LinearMap.range (resolveIncl R D' c' true))
      (d δ t : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R))
      (_ : d = differential R D) (_ : δ = edgeMap R D b) (_ : t = splitOff R D a x false)
      (d' δ' t' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
      (_ : d' = differential R D') (_ : δ' = edgeMap R D' a')
      (_ : t' = splitOff R D' b' x' false)
      (J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
      (_ : J = StatementNotions.triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove),
      ((D.resolve c false).resolve b₁ false).resolve (a₂ false) true =
        ((D'.resolve c' false).resolve b₁' true).resolve (a₂' true) false ∧
      ∃ (X : Fin 3 → Submodule R (EnhancedState D → R))
        (Y : Fin 3 → Submodule R (EnhancedState D' → R))
        (ρ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)),
        X 0 = (P true false).map (LinearMap.id + t ∘ₗ δ) ⊔ P₁ ∧
        X 1 = P false false ⊔ (P false false).map d ∧
        X 2 = (P true true).map t ⊔ ((P true true).map t).map d ∧
        Y 0 = (Q false true).map (LinearMap.id + t' ∘ₗ δ') ⊔ Q₁ ∧
        Y 1 = Q false false ⊔ (Q false false).map d' ∧
        Y 2 = (Q true true).map t' ⊔ ((Q true true).map t').map d' ∧
        (∀ k, X k ≤ (X k).comap d ∧ X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2) ∧
        (∀ k, Y k ≤ (Y k).comap d' ∧ Y k = ⨆ p : ℤ × ℤ, Y k ⊓ bracketPiece R D' p.1 p.2) ∧
        DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
        (∀ k, k ≠ 0 → ∀ v ∈ X k, d v = 0 → ∃ w ∈ X k, d w = v) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ Y k, d' v = 0 → ∃ w ∈ Y k, d' w = v) ∧
        (P true false).map J = Q false true ∧ P₁.map J = Q₁ ∧
        (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
          ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
            (∀ k, S'.state (e k) =
              S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
            (∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
              S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
            ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
              S'.labelAt (.inr l') = S.labelAt (.inr l)) ∧
        (∀ v ∈ P true false, ∀ w ∈ P₁, ρ (v + t (δ v) + w) = J v + t' (δ' (J v)) + J w) ∧
        (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
        (∀ i j : ℤ, ∀ v ∈ X 0 ⊓ bracketPiece R D i j, ρ v ∈ bracketPiece R D' i j) ∧
        ∀ v ∈ X 0, ρ (d v) = d' (ρ v) := by
  have hD := D.isPlanar
  have hD' := D'.isPlanar
  refine ⟨fun i j => hm.elim
    (fun h => (nonempty_homologyEquiv_of_orientedTriangle R h.1 hD hD' i j).map LinearEquiv.symm)
    fun h => nonempty_homologyEquiv_of_orientedTriangle R h.1 hD' hD i j, ?_⟩
  intro a b c ha hb hc x y z hx hyz hox hoy hoz e he a' b' c' ha' hb' hc' r hr Ψ hΨ x' hx'
    b₁ hb₁ a₂ ha₂ b₁' hb₁' a₂' ha₂' P P₁ hP hP₁ Q Q₁ hQ hQ₁ d δ t hd hδ
    ht d' δ' t' hd' hδ' ht' J hJ
  subst ha' hb' hc' hx'
  obtain ⟨hL, rfl⟩ := isLeePosition_of_isOmega3At ha hb hc he hx hyz hox hoy hoz hΨ
  have ht'' : t' = splitOff R D' (e a) (dartEquiv e r (x.1, x.2 + 2)) false := by
    rw [ht', ← hx]
    rfl
  have hmP : ∀ i j f, f ∈ P i j ↔
      ∀ S, f S ≠ 0 → S.state c = false ∧ S.state b = j ∧ S.state a = i := fun i j f => by
    rw [hP]
    exact mem_range_resolveIncl_last_three D a b c ha hb hc b₁ hb₁ j (a₂ j) (ha₂ j) i f
  have hmP₁ : ∀ f, f ∈ P₁ ↔ ∀ S, f S ≠ 0 → S.state c = true := fun f => by
    rw [hP₁]
    exact mem_range_resolveIncl R
  have hmQ : ∀ i j f, f ∈ Q i j ↔
      ∀ S, f S ≠ 0 → S.state (e c) = false ∧ S.state (e a) = j ∧ S.state (e b) = i :=
    fun i j f => by
      rw [hQ]
      exact mem_range_resolveIncl_last_three D' (e b) (e a) (e c) hL.pos_e_b hL.pos_e_a
        hL.pos_e_c b₁' hb₁' j (a₂' j) (ha₂' j) i f
  obtain ⟨X, Y, J', ρ, ⟨hX₁, hX₂, hY₁, hY₂⟩, hX₀, hY₀, hX, hY, hXi, hYi, hXa, hYa, hJ₀, hJ₁, hJS,
    hρ, hmap⟩ :=
    hL.exists_splitting_eq (P true false) P₁ (Q false true) Q₁ (hmP true false) hmP₁
      (hmQ false true)
      (fun f => by
        rw [hQ₁]
        exact mem_range_resolveIncl R)
      d δ t hd hδ ht d' δ' t' hd' hδ' ht''
  -- the identification of the chains of the splitting is the one by planar isotopies
  have hne := ne_of_isOmega3At hx hyz hΨ
  have hJS' : ∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
      ∃ S' : EnhancedState D', J' (Pi.single S 1) = Pi.single S' 1 ∧
        IsCarriedTo a b c (e b) (e a) (e c) x y z e
          (fun u => dartEquiv e r (D.trianglePerm x y z u)) S S' :=
    fun S hS => (hJS S hS).imp fun S' h => ⟨h.1, (isCarriedTo_iff hne rfl rfl rfl S S').2
      ⟨hS, h.2⟩⟩
  have hJv₀ : ∀ v ∈ P true false, J v = J' v := fun v hv => by
    rw [hJ]
    exact triangleIdentification_apply_eq hx hyz hox hoy hoz rfl rfl rfl hΨ hJS' fun S hS =>
      Or.inr ⟨((hmP _ _ v).1 hv S hS).2.2, ((hmP _ _ v).1 hv S hS).2.1⟩
  have hJv₁ : ∀ v ∈ P₁, J v = J' v := fun v hv => by
    rw [hJ]
    exact triangleIdentification_apply_eq hx hyz hox hoy hoz rfl rfl rfl hΨ hJS' fun S hS =>
      Or.inl ((hmP₁ v).1 hv S hS)
  refine ⟨hL.resolve_last_three_eq hr b₁ hb₁ (a₂ false) (ha₂ false) b₁' hb₁' (a₂' true) (ha₂' true),
    X, Y, ρ, hX₀, hX₁ _ fun f => (hmP _ _ f).trans (forall₂_congr fun S _ => by tauto),
    hX₂ _ fun f => (hmP _ _ f).trans (forall₂_congr fun S _ => by tauto),
    hY₀, hY₁ _ fun f => (hmQ _ _ f).trans (forall₂_congr fun S _ => by tauto),
    hY₂ _ fun f => (hmQ _ _ f).trans (forall₂_congr fun S _ => by tauto),
    hX, hY, hXi, hYi, hXa, hYa, (SetLike.ext' (Set.image_congr hJv₀)).trans hJ₀,
    (SetLike.ext' (Set.image_congr hJv₁)).trans hJ₁, fun S hS => ?_, fun v hv w hw => ?_, hmap⟩
  · obtain ⟨S', -, hS'⟩ := hJS' S hS
    exact ⟨S', by rw [hJ, triangleIdentification_single_eq hx hyz hox hoy hoz rfl rfl rfl hΨ R hS'],
      ((isCarriedTo_iff hne rfl rfl rfl S S').1 hS').2⟩
  · rw [hρ v hv w hw, hJv₀ v hv, hJv₁ w hw]

end KhovanovB
