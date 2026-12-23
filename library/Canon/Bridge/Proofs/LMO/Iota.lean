import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Bridge.Proofs.Jacobi.Trivalent
import Canon.Bridge.Proofs.LMO.Contract
import Canon.Bridge.Proofs.LMO.Forest
import Canon.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.MatchingContraction
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PairingUnion

/-!
# The maps `ι_n` of Le, Murakami and Ohtsuki in the two parts of the library

Both parts of the library join forests along the chords of a diagram. The forests differ by the sign
`(-1) ^ m` for a circle with `m` feet, and a diagram with `d` chords has `2 d` feet in all, so
the two maps agree, and so do the classes in the truncated algebras of trivalent graphs of the
images of series.

## Main results

* `LMO.trivalentEquiv_iota`: the two maps `ι_n` agree.
* `LMO.truncatedEquiv_iotaClass`: the two classes of the image of a series agree.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace LMO

open Jacobi ChordDiagram

variable {k d : ℕ}

/-- The feet on the circles of a chord word. -/
abbrev Feet (v : ChordWord (Skeleton.circles k) (Fin d)) : Type :=
  Σ i : Fin k, Fin (v.word (Sum.inl i)).length

/-- The two feet of every chord, as a pairing of the feet on the circles. -/
def chordPairing (v : ChordWord (Skeleton.circles k) (Fin d)) : LegPairing (Feet v) :=
  ⟨(Skeleton.circlePointsEquiv fun c => (v.word c).length).permCongr
      ⟨v.otherPoint, v.otherPoint, v.otherPoint_otherPoint, v.otherPoint_otherPoint⟩,
    fun p => by simp [Equiv.permCongr_apply, v.otherPoint_otherPoint],
    fun p h => (v.otherPoint_spec ((Skeleton.circlePointsEquiv _).symm p)).1
      ((Skeleton.circlePointsEquiv _).injective (by simpa [Equiv.permCongr_apply] using h))⟩

/-- The dashed graph of a chord diagram consists of its chords alone. -/
theorem skeletonGraph_toJacobiDiagram (v : ChordWord (Skeleton.circles k) (Fin d)) :
    v.toJacobiDiagram.skeletonGraph =
      (LMO.chordGraph (chordPairing v)).mapVertices finZeroEquiv.symm := by
  refine LeggedGraph.eq_of_mate fun p => ?_
  rcases p with ⟨u, i⟩ | ⟨i, p⟩
  · exact u.elim0
  · rfl

/-- The letters at the feet of a chord word are paired as the chords are. -/
theorem partnerOn_feet (v : ChordWord (Skeleton.circles k) (Fin d)) :
    partnerOn (fun p : Feet v => ((v.word (Sum.inl p.1)).get p.2 : ℕ)) = ⇑(chordPairing v).1 := by
  funext p
  set e := Skeleton.circlePointsEquiv fun c => (v.word c).length
  have hname : ∀ q, ((v.word (Sum.inl q.1)).get q.2 : Fin d) = v.pointName (e.symm q) :=
    fun _ => rfl
  have hσ : (chordPairing v).1 p = e (v.otherPoint (e.symm p)) := rfl
  refine partnerOn_eq_of ((chordPairing v).2.2 p) ?_ fun r hr hrp => ?_
  · rw [hname, hname, hσ, Equiv.symm_apply_apply, (v.otherPoint_spec (e.symm p)).2]
  · rw [hσ, ← e.apply_symm_apply r]
    exact congrArg e ((v.existsUnique_pointName_eq (e.symm p)).unique
      ⟨e.symm.injective.ne hr, Fin.ext (by rw [← hname, ← hname]; exact hrp)⟩
      (v.otherPoint_spec _))

/-- The feet on the circles of a chord word with `d` chords are `2 d` in number. -/
theorem sum_length_feet (v : ChordWord (Skeleton.circles k) (Fin d)) :
    ∑ i, (v.word (Sum.inl i)).length = 2 * d := by
  have h := Canon.FiniteType.LMO.two_mul_degree_circles v.toJacobiDiagram
  rw [v.degree_toJacobiDiagram, Fintype.card_fin] at h
  exact ((Nat.zero_add _).symm.trans h.symm)

section Classes

variable (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ)

/-- The forests on the circles of the two parts of the library, with the letters at their legs. -/
theorem exists_circleForests_eq {α : Type} (g : α → ℕ) : ∀ {k : ℕ} (u : Fin k → List α)
    (ws : List (List ℕ)), ws = List.ofFn (fun c => (u c).map g) →
    ∃ Φ : (Σ i, Fin (u i).length) ≃ Fin (ws.map List.length).sum,
      (∀ p, letters ws (Φ p) = g ((u p.1).get p.2)) ∧
      mapLegsCls R Φ (Canon.FiniteType.LMO.circleForests R n fun i => (u i).length) =
        (-1 : R) ^ (∑ i, (u i).length) •
          Space.legged R _ (iota.forestCircles R n (ws.map List.length)) := by
  intro k
  induction k with
  | zero =>
    intro u ws hws
    rw [List.ofFn_zero] at hws
    subst hws
    refine ⟨Equiv.equivOfIsEmpty _ (Fin 0), fun p => p.1.elim0, ?_⟩
    rw [Fin.sum_univ_zero, pow_zero, one_smul]
    show mapLegsCls R (Equiv.equivOfIsEmpty _ (Fin 0))
        (mapLegsCls R (Equiv.equivOfIsEmpty Empty (Σ i, Fin (u i).length)) (cls R emptyLegged)) =
      Space.legged R (Fin 0) ((Diagram.nil (Fin 0) (Fin 0)).cls R)
    rw [Space.legged_cls, mapLegsCls_trans, mapLegsCls_cls,
      ← cls_mapVertices _ finZeroEquiv.symm]
    congr 1
    refine LeggedGraph.eq_of_mate fun p => ?_
    rcases p with ⟨v, i⟩ | l
    · exact v.elim0
    · exact l.elim0
  | succ k ih =>
    intro u ws hws
    rw [List.ofFn_succ] at hws
    subst hws
    obtain ⟨Φ', hl, hF⟩ := ih (fun i => u i.succ) _ rfl
    have hm : (u 0).length = ((u 0).map g).length := by simp
    refine ⟨(sigmaFinSucc fun i => Fin (u i).length).symm.trans
      (((finCongr hm).sumCongr Φ').trans finSumFinEquiv), fun p => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := (sigmaFinSucc fun i => Fin (u i).length).surjective p
      show Sum.elim (fun i : Fin ((u 0).map g).length => ((u 0).map g).get i) (letters _)
        (finSumFinEquiv.symm (finSumFinEquiv ((finCongr hm).sumCongr Φ'
          ((sigmaFinSucc _).symm (sigmaFinSucc (fun i => Fin (u i).length) q))))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases q with a | b
      · simp [sigmaFinSucc]
      · exact hl b
    · show mapLegsCls R ((sigmaFinSucc fun i => Fin (u i).length).symm.trans
          (((finCongr hm).sumCongr Φ').trans finSumFinEquiv))
          (Canon.FiniteType.LMO.circleForests R n fun i => (u i).length) =
        (-1 : R) ^ (∑ i, (u i).length) • Space.legged R (Fin (((u 0).map g).length +
            ((List.ofFn fun i => (u i.succ).map g).map List.length).sum))
          (Space.relabelLegs R finSumFinEquiv (Space.union R
            (forest R n (Fin ((u 0).map g).length))
            (iota.forestCircles R n ((List.ofFn fun i => (u i.succ).map g).map List.length))))
      rw [Canon.FiniteType.LMO.circleForests, familyCls_succ, mapLegsCls_trans,
        ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans,
        ← mapLegsCls_trans, ← unionCls_mapLegsCls, ← Canon.FiniteType.LMO.forest_cast,
        forest_other, show mapLegsCls R Φ' (familyCls R _ _) = _ from hF, Fin.sum_univ_succ]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [← pow_add, ← Space.legged_union]
      exact congrArg₂ (· • ·) (by rw [List.length_map, Nat.add_comm])
        (Space.legged_relabelLegs finSumFinEquiv _).symm

/-- The value of the formula of this library on a chord word is the value of the other one. -/
theorem trivalentEquiv_code (v : ChordWord (Skeleton.circles k) (Fin d)) :
    Space.trivalentEquiv R (iota.code R (-2 * (n : R)) n (otherWords v)) =
      Canon.FiniteType.LMO.iotaDiagram R n v.toJacobiDiagram := by
  obtain ⟨Φ, hl, hF⟩ := exists_circleForests_eq R n Fin.val (fun i => v.word (Sum.inl i))
    (List.ofFn (otherWords v)) rfl
  rw [sum_length_feet, pow_mul, neg_one_sq, one_pow, one_smul] at hF
  set X := iota.forestCircles R n ((List.ofFn (otherWords v)).map List.length)
  set τ := chordPairing v
  have hY : Space.legged R (Feet v) (Space.relabelLegs R Φ.symm X) =
      Canon.FiniteType.LMO.circleForests R n fun i => (v.word (Sum.inl i)).length := by
    rw [Space.legged_relabelLegs, ← hF, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl]
  have hne : IsEmpty {p // τ.1 p = p} := ⟨fun p => τ.2.2 p.1 p.2⟩
  have hours : iota.code R (-2 * (n : R)) n (otherWords v) =
      Space.relabelLegs R (Equiv.equivEmpty {p // τ.1 p = p})
        (Space.contract R (-2 * (n : R)) τ.1 (fun p => τ.2.1 p)
          (Space.relabelLegs R Φ.symm X)) := by
    have hX : iota.forestCircles R n ((List.ofFn (otherWords v)).map List.length) =
        Space.relabelLegs R Φ (Space.relabelLegs R Φ.symm X) := by
      rw [relabelLegs_relabelLegs, Equiv.symm_trans_self, relabelLegs_refl]
    rw [iota.code_eq_codeList, codeList]
    conv_lhs => rw [hX]
    rw [pairGlue_relabelLegs, pairGlue,
      glueAll_congr R _ _ (fun p => τ.2.1 p)
        ((congrArg partnerOn (show letters (List.ofFn (otherWords v)) ∘ ⇑Φ =
          fun p : Feet v => ((v.word (Sum.inl p.1)).get p.2 : ℕ) from funext hl)).trans
            (partnerOn_feet v)),
      glueAll_of_forall_ne R _ _ τ.2.2]
  have hjoin : ∀ (c : R) (F : LeggedSpace R (Feet v)),
      pairCls c (cls R (LMO.chordGraph τ)) F =
        joinLegsCls R c τ.2.1 τ.2.2 (mapLegsCls R (Equiv.sumEmpty _ Empty).symm F) := by
    intro c F
    rw [pairCls_comm]
    refine LinearMap.congr_fun (f := (pairCls c).flip (cls R (LMO.chordGraph τ)))
      (g := joinLegsCls R c τ.2.1 τ.2.2 ∘ₗ mapLegsCls R (Equiv.sumEmpty _ Empty).symm)
      (LeggedGraph.hom_ext fun N G => ?_) F
    rw [LinearMap.flip_apply, LinearMap.comp_apply, Canon.FiniteType.LMO.pairCls_cls_chordGraph,
      mapLegsCls_cls, joinLegsCls_cls]
  have hgraph : (cls R v.toJacobiDiagram.skeletonGraph : LeggedSpace R (Feet v)) =
      cls R (LMO.chordGraph τ) :=
    (congrArg (cls R) (skeletonGraph_toJacobiDiagram v)).trans
      (cls_mapVertices (LMO.chordGraph τ) finZeroEquiv.symm)
  show TrivalentSpace.ofLegged (Space.legged R Empty _) = _
  rw [hours, Space.legged_contract _ _ τ.2.1 τ.2.2, hY, Canon.FiniteType.LMO.iotaDiagram,
    show (-(2 * n : R)) = -2 * (n : R) by ring]
  exact congrArg _ ((hjoin _ _).symm.trans (congrArg (fun G => pairCls (-2 * (n : R)) G
    (Canon.FiniteType.LMO.circleForests R n fun i => (v.word (Sum.inl i)).length)) hgraph.symm))

/-- The maps `ι_n` of the two parts of the library agree. -/
theorem trivalentEquiv_iota (x : FramedChordSpace R (Skeleton.circles k) d) :
    Space.trivalentEquiv R (iota R n k (ChordDiagram.Space.ofFramed k d R x)) =
      Canon.FiniteType.LMO.iotaChord R n k d x := by
  refine LinearMap.congr_fun
    (f := (Space.trivalentEquiv R).toLinearMap ∘ₗ iota R n k ∘ₗ ChordDiagram.Space.ofFramed k d R)
    (g := Canon.FiniteType.LMO.iotaChord R n k d) (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    ChordDiagram.Space.ofFramed_ofDiagram, OnCircles.ofOther_mk,
    Canon.FiniteType.LMO.iotaChord_ofDiagram, ← trivalentEquiv_code]
  congr 1
  show iota.free R (-2 * (n : R)) n k (Finsupp.single _ 1) = _
  rw [iota.free_single, iota.value_mk_code]

/-- The classes of the images of a series under `ι_n` agree in the two truncated algebras. -/
theorem truncatedEquiv_iotaClass (z : ChordDiagram.Space.Completed R k) :
    Space.truncatedEquiv R n (omega.iotaClass R n z) =
      Canon.FiniteType.LMO.iotaSeries n fun d => ChordDiagram.Space.toFramed k d R (z d) := by
  rw [omega.iotaClass, Space.truncatedEquiv_mk, Canon.FiniteType.LMO.iotaSeries, map_sum,
    show n * (k + 1) + 1 = n + n * k + 1 by ring]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  rw [← trivalentEquiv_iota, ← ChordDiagram.Space.coe_degreeEquiv_symm,
    ← ChordDiagram.Space.degreeEquiv_apply, LinearEquiv.symm_apply_apply]

end Classes

end LMO

end
