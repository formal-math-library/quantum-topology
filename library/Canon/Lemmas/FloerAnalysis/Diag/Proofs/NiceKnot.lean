/-
A nice diagram of a knot read off from a given flow.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice

/-!
# Nice diagrams read off from a given flow of a knot

The algorithm of Sarkar and Wang changes neither the surface nor the number of circles, so the
nice diagram that it finds has as genus the number of saddles of index one of the flow from
which it starts.

## Main results

* `FloerAnalysis.Diag.exists_isNice_isReadFromKnotFlow_of_carriesKnot`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.PointedHeegaardDiagram (exists_fingerMove_addBases
  exists_slideMove_addBases)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A flow which carries a knot has a nice diagram with one basepoint of each kind which is read
off from a flow carrying the knot and has as genus the number of saddles of index one of the
given flow. -/
theorem exists_isNice_isReadFromKnotFlow_of_carriesKnot {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {K : Circle → M.carrier} {G₀ : HeegaardFlow M}
    (hG₀ : G₀.toLinearZeroFlow.CarriesKnot K) :
    ∃ (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface),
      H.numBasepoints = 1 ∧ H.genus = (G₀.zeros 1).card ∧ (∀ i, z i ∈ H.curves.complement) ∧
      (∀ i, IsReadFromKnotFlow H.orientation M K H.curves.alpha H.curves.beta
        (H.curves.base i) (z i)) ∧
      (H.curves.addBases z).IsNice H.orientation := by
  obtain ⟨G, m, B, B', hG, hzero, ht⟩ : ∃ (G : HeegaardFlow M) (m : G.MiddleSurface)
      (B : m.SaddleBands) (B' : m.reverse.SaddleBands), G.toLinearZeroFlow.CarriesKnot K ∧
        (G.zeros 1).card = (G₀.zeros 1).card ∧ ∀ q q', (B.core q).IsTransverse (B'.core q') := by
    obtain ⟨m₀⟩ := G₀.nonempty_middleSurface
    obtain ⟨Φ, hΦ, hΦ', h0, hfix, B, B', ht⟩ := m₀.exists_isotopy_isTransverse_cores
      (P := {m₀.upperFoot K, m₀.lowerFoot K}) (toFinite _) fun p hp q hq => by
        rcases hp with rfl | rfl
        exacts [m₀.notMem_reverse_comingFrom_of_eq_foot hG₀ (Or.inl rfl) hq,
          m₀.notMem_reverse_comingFrom_of_eq_foot hG₀ (Or.inr rfl) hq]
    exact ⟨_, _, B, B', m₀.carriesKnot_isotopyFlow hG₀ hΦ hΦ' h0 (hfix _ (Or.inl rfl))
      (hfix _ (Or.inr rfl)), by rw [m₀.isotopyFlow_zeros], ht⟩
  let e : Fin (G.zeros 1).card ≃ G.zeros 1 := (G.zeros 1).equivFin.symm
  let e' : Fin (G.zeros 1).card ≃ G.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (G.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  let D := B.diagram B' e e' (fun i j => ht _ _) (m.upperFoot K)
    (fun i => m.notMem_comingFrom_of_eq_foot hG (Or.inl rfl) (e i).2)
    (fun j => m.notMem_reverse_comingFrom_of_eq_foot hG (Or.inl rfl) (e' j).2)
  let z : Fin D.numBasepoints → D.surface := fun _ => m.lowerFoot K
  have hD : IsReadFromKnotFlow D.orientation M K D.curves.alpha D.curves.beta (m.upperFoot K)
      (m.lowerFoot K) :=
    ⟨G, m, Diffeomorph.refl (𝓡 2) m.surface.carrier ∞, e, e'.trans (Equiv.subtypeEquivRight
      fun x => by
        rw [show G.reverse.zeros 1 = G.zeros 2 from
          G.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]), hG,
      isOrientationPreserving_id m.surface.orientation,
      fun i => (HeegaardFlow.MiddleSurface.SaddleBands.diagram_alpha i).trans (image_id _).symm,
      fun j => (HeegaardFlow.MiddleSurface.SaddleBands.diagram_beta j).trans (image_id _).symm,
      rfl, rfl⟩
  obtain ⟨c, ⟨hz, ⟨H', hc⟩, hr⟩, hn⟩ := D.exists_isNice_of_closed z
    (fun c => (∀ i, z i ∈ c.complement) ∧ (∃ H', D.IsCurveChange c H') ∧
      ∀ i, IsReadFromKnotFlow D.orientation M K c.alpha c.beta (c.base i) (z i))
    (fun c hc => ⟨hc.1, hc.2.1⟩)
    (fun c ⟨hz, ⟨H', hc⟩, hr⟩ χ => by
      obtain ⟨d, H'', f, hz', hd, -, hf, hiso, hb⟩ :=
        exists_fingerMove_addBases hz hc χ
      refine ⟨d, ⟨hz', ⟨H'', hd⟩, fun i => ?_⟩, hf⟩
      rw [show d.alpha = c.alpha from hf.alpha_eq, funext hb]
      have hbase : d.base = c.base := funext fun k => by
        have := congrFun hf.base_eq (Fin.castAdd _ k)
        simpa [addBases, CurveSystem.base_triple] using this
      rw [hbase]
      exact (hr i).image_beta hiso
        (by simpa [addBases, CurveSystem.base_triple] using χ.base_notMem (Fin.castAdd _ i))
        (fun h => χ.base_notMem (Fin.natAdd _ i) (by
          show Fin.append c.base z _ ∈ _
          rwa [Fin.append_right])))
    (fun c ⟨hz, ⟨H', hc⟩, hr⟩ site => by
      obtain ⟨d, H'', hz', hd, -, -, he, ha, hbase, hb⟩ :=
        exists_slideMove_addBases (M := M.carrier) hz hc site
      refine ⟨d, ⟨hz', ⟨H'', hd⟩, fun i => ?_⟩, he⟩
      rw [ha, hb, hbase]
      obtain ⟨-, -, -, hβd, -⟩ := hc
      exact (hr i).slide (c := c.addBases z) hβd site
        ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩ ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩)
    ⟨fun i => by
      rintro (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
      · exact m.notMem_comingFrom_of_eq_foot hG (Or.inr rfl) (e j).2 ((B.range_core (e j)).le hj)
      · exact m.notMem_reverse_comingFrom_of_eq_foot hG (Or.inr rfl) (e' j).2
          ((B'.range_core (e' j)).le hj), ⟨D, D.isCurveChange_self⟩, fun i => hD⟩
  obtain ⟨hα, hβ, hαd, hβd, htr, hw, hwα, hwβ, rfl⟩ := hc
  let P : PointedHeegaardDiagram := { D with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := htr
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ }
  exact ⟨P, z, rfl, hzero, hz, hr, hn⟩

end FloerAnalysis.Diag

end
