/-
The Khovanov homology of the empty link of space.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Lasagna.KhovanovTheory.Proofs.SpaceInstance
import Canon.Lasagna.KhovanovTheory.Proofs.Split.EmptyRecord
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Product
import Canon.Lemmas.BarNatan.CrossinglessOver

/-!
# The empty link

All charts of a link without components have one record, without crossings, closed curves and
with one region.  Its homology over a flat field is spanned by the class of the empty state, in
bidegree `(0, 0)`, and every cobordism without points between such links keeps this class.

## Main definitions and results

* `Lasagna.DrawnRecord.eq_of_n_eq_zero`: records without components are equal.
* `Lasagna.span_khUnit`, `Lasagna.khUnit_ne_zero`, `Lasagna.khUnit_mem_khPart`,
  `Lasagna.subsingleton_khTotal_baseChange`: the homology of the empty record.
* `Lasagna.GlTwo.emptyClass`, `Lasagna.GlTwo.chartEquiv_emptyClass`,
  `Lasagna.GlTwo.map_emptyClass`, `Lasagna.GlTwo.emptyClass_spans`: the class of the empty link.
-/

noncomputable section

open BarNatan CategoryTheory
open scoped Manifold TensorProduct

namespace Lasagna

/-- A record without crossings and closed curves that has one region is determined. -/
theorem eq_of_empty_record {X Y : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0 ∧ X.arcs.loops = 0 ∧ X.regions = 1)
    (hY : Y.numCrossings = 0 ∧ Y.arcs.loops = 0 ∧ Y.regions = 1) : X = Y := by
  obtain ⟨⟨n, ⟨pair, h₁, h₂, l⟩, ov, m, reg, base, sides, hr⟩, st, s₁, s₂, s₃, left, hl⟩ := X
  obtain ⟨⟨n', ⟨pair', h₁', h₂', l'⟩, ov', m', reg', base', sides', hr'⟩,
    st', s₁', s₂', s₃', left', hl'⟩ := Y
  obtain ⟨rfl, rfl, rfl⟩ := hX
  obtain ⟨rfl, rfl, rfl⟩ := hY
  have hE : IsEmpty (ArcEnd (Fin 0) (fun _ => 4) ([] : List Bool).length) :=
    ⟨fun x => x.elim Fin.elim0 fun y => y.1.elim0⟩
  obtain rfl : pair = pair' := funext fun x => hE.elim x
  obtain rfl : ov = ov' := funext fun c => c.elim0
  obtain rfl : reg = reg' := funext fun x => hE.elim x
  obtain rfl : base = base' := funext fun _ => Subsingleton.elim _ _
  obtain rfl : sides = sides' := funext fun c => c.elim0
  obtain rfl : st = st' := funext fun x => hE.elim x
  obtain rfl : left = left' := funext fun c => c.elim0
  rfl

namespace DrawnRecord

variable {X Y : DrawnRecord}

/-- **Records without components are equal.** -/
theorem eq_of_n_eq_zero (hX : X.frame.n = 0) (hY : Y.frame.n = 0) : X = Y := by
  have he := eq_of_empty_record
    ⟨numCrossings_eq_zero hX, loops_eq_zero hX, regions_eq_one hX⟩
    ⟨numCrossings_eq_zero hY, loops_eq_zero hY, regions_eq_one hY⟩
  obtain ⟨D, ⟨n, L, P, hp, comp, par, hm, loop⟩, hs⟩ := X
  obtain ⟨D', ⟨n', L', P', hp', comp', par', hm', loop'⟩, hs'⟩ := Y
  obtain rfl : D = D' := he
  obtain rfl : n = 0 := hX
  obtain rfl : n' = 0 := hY
  obtain rfl : L = L' := Knot.Link.ext fun i => i.elim0
  obtain rfl : P = P' := by
    obtain ⟨f, a, b, c, d, e, o, g, i, j⟩ := P
    obtain ⟨f', a', b', c', d', e', o', g', i', j'⟩ := P'
    obtain rfl : f = f' := funext fun i => i.elim0
    obtain rfl : o = o' := funext fun i => i.elim0
    rfl
  obtain rfl : comp = comp' := funext fun d => (comp d).elim0
  obtain rfl : par = par' := funext fun d => (comp d).elim0
  obtain rfl : loop = loop' := Equiv.ext fun i => (loop i).1.elim0
  rfl

end DrawnRecord

namespace GlTwo

variable {L M : SpaceLink}

/-- The drawn link of a chart of the empty link has no components. -/
theorem Chart.n_eq_zero (c : Chart L) (hL : L.1 = 0) : c.record.frame.n = 0 :=
  c.isTrack'.exists_isotopy.choose.trans hL

/-- The track of a chart of the empty link has no points. -/
theorem Chart.carrier_track_eq_empty (c : Chart L) (hL : L.1 = 0) : c.track.carrier = ∅ := by
  obtain ⟨A, f, -, hf⟩ := c.isTrack'
  have : IsEmpty (Fin L.1) := hL ▸ Fin.isEmpty'
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hf p.2 p.1).1 hp)
  exact isEmptyElim i

/-- A cobordism without points read in charts of empty links has none. -/
theorem Chart.carrier_carried_eq_empty (c : Chart L) (d : Chart M) (hL : L.1 = 0) (hM : M.1 = 0)
    {S : Knot.LinkCobordism L.2 M.2} (hS : S.carrier = ∅) : (c.carried d S).carrier = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p => ?_
  rintro (⟨-, hp⟩ | ⟨-, ⟨-, hp⟩ | ⟨-, hp⟩⟩)
  · exact Set.notMem_empty _ (c.carrier_track_eq_empty hL ▸
      (Knot.LinkCobordism.mem_reverse_carrier _ _ _).1 hp)
  · exact Set.notMem_empty _ (hS ▸ hp)
  · exact Set.notMem_empty _ (d.carrier_track_eq_empty hM ▸ hp)

end GlTwo

/-- A cobordism without points from a drawn link to itself has the identity as its map. -/
theorem DrawnRecord.value_eq_id_of_carrier_eq_empty (so : StateOrders) {X : DrawnRecord}
    (hX : X.frame.n = 0) {S : Knot.LinkCobordism X.link X.link} (hS : S.carrier = ∅) (r : ℤ) :
    DrawnRecord.value so X X S r = LinearMap.id := by
  have : IsEmpty (Fin X.frame.n) := hX ▸ Fin.isEmpty'
  have hc : (Knot.LinkCobordism.cylinder X.link).carrier = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => isEmptyElim (Set.mem_iUnion.1 hp).choose
  have hiso : S.IsotopicB (Knot.LinkCobordism.cylinder X.link) := by
    refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      by rw [hS, hc, Set.image_empty], fun V φ hV => ?_⟩
    obtain rfl : V = ∅ := Set.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨U, -, hU⟩ := hV.2.2.2.1 V subset_rfl hV.1
      have h2 : φ q ∈ φ '' V := ⟨q, hq, rfl⟩
      rw [hU, hS, Set.empty_inter] at h2
      exact h2
    exact ⟨hV.1, hV.2.1, hV.2.2.1, fun V' hV' _ => ⟨∅, isOpen_empty, by
      rw [Set.subset_empty_iff.1 hV', Set.image_empty, Set.inter_empty]⟩, fun q hq => hq.elim⟩
  exact (congrFun (DrawnRecord.value_eq_of_toHom so
    (Knot.LinkCobordism.toHom_toCollared_eq hiso)) r).trans (DrawnRecord.value_cylinder so r)

section Homology

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k]
  {X : OrientedTangleDiagram []} (hn : X.numCrossings = 0)

omit [Module.Flat ℤ k] in
include hn in
/-- Away from degree zero the chains of a record without crossings vanish. -/
theorem subsingleton_chainsOver_of_ne_zero {p : ℤ} (hp : p ≠ 0) :
    Subsingleton ((X.chainsOver k (so X)).X p) := by
  have : IsEmpty (X.EnhancedLayer p) := ⟨fun a => hp (by
    have h1 := a.1.2
    have h2 : cubeHeight a.1.1 ≤ X.numCrossings :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have h3 : X.numNegative = 0 := X.numNegative_eq_zero hn
    omega)⟩
  exact (OrientedTangleDiagram.stateBasis k (so X) p).repr.toEquiv.subsingleton

include hn in
/-- **Away from degree zero** the homology of a record without crossings vanishes. -/
theorem subsingleton_khTotal_baseChange {p : ℤ} (hp : p ≠ 0) :
    Subsingleton (k ⊗[ℤ] khTotal so X p) := by
  have := subsingleton_chainsOver_of_ne_zero so k hn hp
  refine @Equiv.subsingleton _ _ (khBaseChange so k X p).toEquiv ⟨fun x y => ?_⟩
  have hπ := (ModuleCat.epi_iff_surjective ((X.chainsOver k (so X)).homologyπ p)).1 inferInstance
  obtain ⟨a, rfl⟩ := hπ x
  obtain ⟨b, rfl⟩ := hπ y
  exact congrArg _ ((ModuleCat.mono_iff_injective ((X.chainsOver k (so X)).iCycles p)).1
    inferInstance (Subsingleton.elim _ _))

variable (hl : X.arcs.loops = 0)

include hl in
/-- A record without crossings and closed curves has the empty state alone. -/
theorem eq_emptyLayer (a : X.EnhancedLayer 0) : a = emptyLayer X hn := by
  have : IsEmpty X.Crossing := ⟨fun c => (Fin.cast hn c).elim0⟩
  obtain ⟨s, S⟩ := a
  obtain rfl : s = (emptyLayer X hn).1 := Subtype.ext (funext fun c => isEmptyElim c)
  have := isEmpty_loop_smoothing_of_crossingless X hn hl (emptyLayer X hn).1.1
  exact Sigma.ext rfl (heq_of_eq (Finset.eq_empty_of_isEmpty S))

include hl in
/-- **The class of the empty state spans** the homology in degree zero. -/
theorem span_khUnit : Submodule.span k {khUnit so k X hn} = ⊤ := by
  refine eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2 ?_
  obtain ⟨x, rfl⟩ := (khBaseChange so k X 0).symm.surjective y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((X.chainsOver k (so X)).homologyπ 0)).1 inferInstance x
  refine ⟨(OrientedTangleDiagram.stateBasis k (so X) 0).repr
    (((X.chainsOver k (so X)).iCycles 0).hom z) (emptyLayer X hn), ?_⟩
  rw [khUnit, ← map_smul, ← map_smul]
  refine congrArg _ (congrArg _ ((ModuleCat.mono_iff_injective
    ((X.chainsOver k (so X)).iCycles 0)).1 inferInstance ?_))
  have hi : ((X.chainsOver k (so X)).iCycles 0).hom ((X.chainsOver k (so X)).cyclesMk
      (OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn)) 1 (by simp)
      (@Subsingleton.elim _ (subsingleton_chainsOver_one so k X hn) _ _)) =
      OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn) :=
    HomologicalComplex.i_cyclesMk (X.chainsOver k (so X)) _ 1 (by simp) _
  refine ((map_smul _ _ _).trans (congrArg (_ • ·) hi)).trans ?_
  refine (OrientedTangleDiagram.stateBasis k (so X) 0).ext_elem fun a => ?_
  obtain rfl := eq_emptyLayer hn hl a
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

/-- **The class of the empty state is not zero.** -/
theorem khUnit_ne_zero : khUnit so k X hn ≠ 0 := fun h => by
  have := subsingleton_chainsOver_of_ne_zero so k hn (p := -1) (by decide)
  have : IsIso ((X.chainsOver k (so X)).homologyπ 0) :=
    (X.chainsOver k (so X)).isIso_homologyπ (-1) 0 (by simp)
      ((ModuleCat.isZero_of_subsingleton _).eq_of_src _ _)
  have h0 := ((ModuleCat.mono_iff_injective ((X.chainsOver k (so X)).homologyπ 0)).1 inferInstance)
    ((((khBaseChange so k X 0).apply_symm_apply _).symm.trans
      ((congrArg (khBaseChange so k X 0) h).trans (map_zero _))).trans (map_zero _).symm)
  have h1 := congrArg ((X.chainsOver k (so X)).iCycles 0).hom h0
  rw [map_zero] at h1
  exact (OrientedTangleDiagram.stateBasis k (so X) 0).ne_zero (emptyLayer X hn)
    ((HomologicalComplex.i_cyclesMk (X.chainsOver k (so X)) _ 1 (by simp) _).symm.trans h1)

include hl in
/-- **The class of the empty state has bidegree `(0, 0)`.** -/
theorem khUnit_mem_khPart : khUnit so k X hn ∈ (khPart so X 0 0).baseChange k := by
  have hm : tqftHomologyBaseChange k
      ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ 0 (khUnit so k X hn) ∈
      khovanovHomologyPartOver k X Fin.instLinearOrder (so X) 0 0 := by
    rw [(khovanovHomologyPartOver_of_crossingless k X hn hl Fin.instLinearOrder (so X)).1]
    exact Submodule.mem_top
  obtain ⟨w, hw, he⟩ := (map_tqftHomologyBaseChange_homologyPart k
    ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) 0 _).ge hm
  exact (tqftHomologyBaseChange k _ 0).injective he ▸ hw

end Homology

namespace GlTwo

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k] {L M : SpaceLink}

/-- The class of the empty link: that of the empty state in the chosen chart. -/
def emptyClass (L : SpaceLink) (hL : L.1 = 0) : (khovanovSpace so k).space L 0 :=
  khUnit so k (chart L).record.diagram
    (DrawnRecord.numCrossings_eq_zero ((chart L).n_eq_zero hL))

/-- Read in charts, a cobordism without points keeps the class of the empty state. -/
theorem Chart.map_khUnit (c : Chart L) (d : Chart M) (hL : L.1 = 0) (hM : M.1 = 0)
    {S : Knot.LinkCobordism L.2 M.2} (hS : S.carrier = ∅) :
    c.map so d k S 0
        (khUnit so k c.record.diagram (DrawnRecord.numCrossings_eq_zero (c.n_eq_zero hL))) =
      khUnit so k d.record.diagram (DrawnRecord.numCrossings_eq_zero (d.n_eq_zero hM)) := by
  obtain ⟨X, T, hT⟩ := c
  obtain ⟨Y, U, hU⟩ := d
  obtain rfl : X = Y := DrawnRecord.eq_of_n_eq_zero
    (Chart.n_eq_zero ⟨X, T, hT⟩ hL) (Chart.n_eq_zero ⟨Y, U, hU⟩ hM)
  have hid : Chart.value so ⟨X, T, hT⟩ ⟨X, U, hU⟩ S 0 = LinearMap.id :=
    DrawnRecord.value_eq_id_of_carrier_eq_empty so (Chart.n_eq_zero ⟨X, T, hT⟩ hL)
      (Chart.carrier_carried_eq_empty ⟨X, T, hT⟩ ⟨X, U, hU⟩ hL hM hS) 0
  rw [Chart.map, hid, LinearMap.baseChange_id]
  rfl

/-- A product of an empty link has no points. -/
theorem carrier_cylinder_eq_empty (hL : L.1 = 0) :
    (Knot.LinkCobordism.cylinder L.2).carrier = ∅ := by
  have : IsEmpty (Fin L.1) := hL ▸ Fin.isEmpty'
  exact Set.eq_empty_of_forall_notMem fun p hp => isEmptyElim (Set.mem_iUnion.1 hp).choose

/-- **In every chart the class of the empty link is that of the empty state.** -/
theorem chartEquiv_emptyClass (c : Chart L) (hL : L.1 = 0) :
    chartEquiv so k c 0 (emptyClass so k L hL) =
      khUnit so k c.record.diagram (DrawnRecord.numCrossings_eq_zero (c.n_eq_zero hL)) :=
  (chart L).map_khUnit so k c hL hL (carrier_cylinder_eq_empty hL)

/-- **Cobordisms without points keep the class of the empty link.** -/
theorem map_emptyClass (hL : L.1 = 0) (hM : M.1 = 0) {S : Knot.LinkCobordism L.2 M.2}
    (hS : S.carrier = ∅) :
    (khovanovSpace so k).map S 0 (emptyClass so k L hL) = emptyClass so k M hM :=
  (chart L).map_khUnit so k (chart M) hL hM hS

/-- **The class of the empty link spans its homology**, which sits in bidegree `(0, 0)`. -/
theorem emptyClass_spans (hL : L.1 = 0) :
    emptyClass so k L hL ∈ (khovanovSpace so k).part L 0 0 ∧ emptyClass so k L hL ≠ 0 ∧
      Submodule.span k {emptyClass so k L hL} = ⊤ ∧
      ∀ h ≠ 0, Subsingleton ((khovanovSpace so k).space L h) :=
  have hn := (chart L).n_eq_zero hL
  have h0 := DrawnRecord.numCrossings_eq_zero hn
  have hl := DrawnRecord.loops_eq_zero hn
  ⟨khUnit_mem_khPart so k h0 hl, khUnit_ne_zero so k h0, span_khUnit so k h0 hl,
    fun _ hh => subsingleton_khTotal_baseChange so k h0 hh⟩

end GlTwo

end Lasagna

end
