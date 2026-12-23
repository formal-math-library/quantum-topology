/-
The product cobordisms that match the closed curves of a smoothing of a composite tangle diagram
with ends with those of the smoothing composed from the smoothings of its pieces are natural.
-/
import Canon.Lemmas.BarNatan.Ends.Matching
import Canon.Lemmas.BarNatan.Ends.SameClosedCurve
import Canon.Lemmas.BarNatan.MovieSameCurveNat

/-!
# Naturality of the matching of closed curves, with ends

A tangle diagram is composed by a planar arc diagram `D` from tangle diagrams `P i` in the disk
placed into its holes.  A smoothing of the composite diagram and the smoothing that `D` composes
from the smoothings of the pieces have the same arcs, and the same closed curves, matched by
`BarNatan.ArcDiagram.SameClosedCurve`.  The product cobordisms of these matchings intertwine the
cobordism between two smoothings of the composite diagram with the cobordism that `D` composes
from the cobordisms between the smoothings of the pieces.

The matching is the composite of three renamings of loops, each of which is natural for the
planar operation on cobordisms: the renumbering of the holes of the substituted arc diagram,
a renumbering of its closed arcs, and the renaming given by the associativity of planar
composition.

## Main results

* `BarNatan.ArcDiagram.closedCurveIso`, `BarNatan.ArcDiagram.ofMatching_sameClosedCurve`: the
  matching as a renaming of the closed curves, and its product cobordism.
* `BarNatan.ArcDiagram.homMk_cubeCob_comp_sameClosedCurve`: the naturality of the matching of
  closed curves.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

/-! ### The composite diagram and the substituted arc diagram -/

section Act

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) {hD : D.IsDrawable}
  (P : ∀ i, TangleDiagram (ks i))

/-- The renaming `a` of the loops, from the smoothing of the composite diagram in the state `s₁`
to the smoothing obtained from the substituted arc diagram and the smoothed crossings `O`, keeps
the numbers of the closed arcs and carries a closed curve through crossings to the curve
through the same darts. -/
private def IsActIso (s₁ : (D.wireAct hD P).State)
    (O : (Σ i, Fin (P i).numCrossings) → Smoothing 4)
    (a : ((D.wireAct hD P).smoothing s₁).Iso ((D.subst fun i => (P i).arcs).smoothing O)) : Prop :=
  (∀ n : Fin (D.wireAct hD P).arcs.loops, a.loop (Sum.inl n) = Sum.inl n) ∧
    ∀ γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
        (crossingSmoothing ((D.wireAct hD P).oddOver c) (s₁ c)).toArcDiagram,
      ∃ γ' : (D.subst fun i => (P i).arcs).SubstLoop fun x => (O x).toArcDiagram,
        a.loop (Sum.inr (Sum.inr γ)) = Sum.inr (Sum.inr γ') ∧
          ∀ z, Quotient.mk _ (D.partSubstEnd P z) = γ'.1 ↔ Quotient.mk _ z = γ.1

/-- The cobordism between the smoothings of the composite diagram in the states `s₁` and `t₁`
is, up to renamings of the loops that keep the closed arcs and the darts of the closed curves,
the cobordism that the substituted arc diagram composes from the cobordisms at the crossings of
the pieces between the states `s` and `t`. -/
private def ActNat (s t s₁ t₁ : (D.wireAct hD P).State) : Prop :=
  ∃ (a : ((D.wireAct hD P).smoothing s₁).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.partCrossing P s)))
    (b : ((D.wireAct hD P).smoothing t₁).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.partCrossing P t))),
    IsActIso D P s₁ (D.partCrossing P s) a ∧ IsActIso D P t₁ (D.partCrossing P t) b ∧
      (D.wireAct hD P).cubeCob s₁ t₁ =
        ((D.subst fun i => (P i).arcs).map (O := D.partCrossing P s)
          (O' := D.partCrossing P t) fun x =>
            crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x))
              (t (finSigmaFinEquiv x))).transport a.symm b.symm

/-- The cobordism between two smoothings of the composite diagram is, up to renamings of the
loops, the cobordism that the substituted arc diagram composes from the cobordisms at the
crossings of the pieces. -/
private theorem actNat_self (s t : (D.wireAct hD P).State) : ActNat D P s t s t := by
  have h : ActNat D P s t
      (fun j : Fin (∑ i, (P i).numCrossings) => s (finSigmaFinEquiv (finSigmaFinEquiv.symm j)))
      (fun j : Fin (∑ i, (P i).numCrossings) =>
        t (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) :=
    ⟨reindexIso finSigmaFinEquiv (D.subst fun i => (P i).arcs) (D.partCrossing P s),
      reindexIso finSigmaFinEquiv (D.subst fun i => (P i).arcs) (D.partCrossing P t),
      ⟨fun n => rfl, fun γ => ⟨_, rfl, fun z => mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ⟩⟩,
      ⟨fun n => rfl, fun γ => ⟨_, rfl, fun z => mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ z γ⟩⟩,
      reindex_map_eq_transport finSigmaFinEquiv (D.subst fun i => (P i).arcs)
        (D.partCrossing P s) (D.partCrossing P t) (fun x =>
          crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x)))⟩
  have hs : (fun j : Fin (∑ i, (P i).numCrossings) =>
      s (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) = s :=
    funext fun j => congrArg s (finSigmaFinEquiv.apply_symm_apply j)
  have ht : (fun j : Fin (∑ i, (P i).numCrossings) =>
      t (finSigmaFinEquiv (finSigmaFinEquiv.symm j))) = t :=
    funext fun j => congrArg t (finSigmaFinEquiv.apply_symm_apply j)
  rw [hs, ht] at h
  exact h

/-- A renaming that keeps the darts of the closed curves carries a closed curve through
crossings of the composite diagram to its image under `partSubstLoop`. -/
private theorem IsActIso.loop_curve {s : (D.wireAct hD P).State}
    {a : ((D.wireAct hD P).smoothing s).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.partCrossing P s))}
    (ha : IsActIso D P s (D.partCrossing P s) a)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    a.loop (Sum.inr (Sum.inr γ)) = Sum.inr (Sum.inr (D.partSubstLoop P s γ)) := by
  obtain ⟨γ', h1, h2⟩ := ha.2 γ
  rw [h1]
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  have h3 := (h2 z).2 hz
  have h4 : Quotient.mk _ (D.partSubstEnd P z) = (D.partSubstLoop P s γ).1 :=
    (mk_eq_closedCurveEquiv_iff _ _ _ _ (D.partSubstEnd P) (D.partSubstEnd_substArc P s)
      (D.partSubstEnd_substSeam P) z γ).2 hz
  exact congrArg (fun c => Sum.inr (Sum.inr c)) (Subtype.ext (h3.symm.trans h4))

end Act

/-! ### The matching of curves as a renaming of loops -/

section Total

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- The numbering of the closed arcs of a composite diagram: the closed arcs of `D`, then the
closed arcs of the pieces in turn, then the closed curves made of arcs of `D` and of the pieces
in the order given by `ν`. -/
private def loopNumber :
    Fin D.loops ⊕ (Σ i, Fin (P i).arcs.loops) ⊕ (D.SubstLoop fun i => (P i).arcs) ≃
      Fin (D.subst fun i => (P i).arcs).loops :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr finSigmaFinEquiv ν.symm)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))

/-- A closed arc of `D` keeps its number. -/
private theorem loopNumber_inl (l : Fin D.loops) :
    ((loopNumber D P ν (Sum.inl l) : Fin _) : ℕ) = l := rfl

/-- The closed arcs of the pieces are numbered after those of `D`. -/
private theorem loopNumber_inr_inl (x : Σ i, Fin (P i).arcs.loops) :
    ((loopNumber D P ν (Sum.inr (Sum.inl x)) : Fin _) : ℕ) =
      D.loops + (finSigmaFinEquiv x : ℕ) := rfl

/-- The closed curves made of arcs of `D` and of the pieces are numbered last, in the order
given by `ν`. -/
private theorem loopNumber_inr_inr (γ : D.SubstLoop fun i => (P i).arcs) :
    ((loopNumber D P ν (Sum.inr (Sum.inr γ)) : Fin _) : ℕ) =
      D.loops + ∑ i, (P i).arcs.loops + (ν.symm γ : ℕ) := rfl

/-- The renaming of the loops between the smoothing of a composite diagram and the smoothing
composed from the smoothings of the pieces: the renaming `a` to the smoothing obtained from the
substituted arc diagram, the renumbering of its closed arcs, and the renaming given by the
associativity of planar composition. -/
private noncomputable def totalIso (s : (D.wireAct hD P).State)
    (a : ((D.wireAct hD P).smoothing s).Iso
      ((D.subst fun i => (P i).arcs).smoothing (D.partCrossing P s))) :
    ((D.wireAct hD P).smoothing s).Iso
      (D.smoothing fun i => (P i).smoothing (D.partState P s i)) :=
  (a.trans ((D.subst fun i => (P i).arcs).loopPermIso
      ((loopNumber D P ν).symm.trans (substLoopsEquiv D fun i => (P i).arcs))
      (D.partCrossing P s))).trans
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.partCrossing P s)).symm

variable {s : (D.wireAct hD P).State}
  {a : ((D.wireAct hD P).smoothing s).Iso
    ((D.subst fun i => (P i).arcs).smoothing (D.partCrossing P s))}

/-- The renaming `totalIso` on a closed arc of the composite diagram. -/
private theorem totalIso_loop_inl (ha : IsActIso D P s (D.partCrossing P s) a)
    (n : Fin (D.wireAct hD P).arcs.loops) :
    (totalIso D hD P ν s a).loop (Sum.inl n) =
      countToNestLoop D (fun i => (P i).arcs) (D.partCrossing P s)
        (fun i => (P i).planar.smoothing_pair) ((loopNumber D P ν).symm n) := by
  change flatToNestLoop D (fun i => (P i).arcs) (D.partCrossing P s)
    (fun i => (P i).planar.smoothing_pair) (Sum.map _ id (a.loop (Sum.inl n))) = _
  rw [ha.1 n]
  change countToNestLoop D (fun i => (P i).arcs) (D.partCrossing P s)
    (fun i => (P i).planar.smoothing_pair) ((substLoopsEquiv D fun i => (P i).arcs).symm
      (substLoopsEquiv D (fun i => (P i).arcs) ((loopNumber D P ν).symm n))) = _
  rw [Equiv.symm_apply_apply]

/-- The renaming `totalIso` on a closed curve through crossings of the composite diagram. -/
private theorem totalIso_loop_curve (ha : IsActIso D P s (D.partCrossing P s) a)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    (totalIso D hD P ν s a).loop (Sum.inr (Sum.inr γ)) =
      nestCurveLoop D (fun i => (P i).arcs) (D.partCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s)
          (fun i => (P i).planar.smoothing_pair)).symm (Sum.inl (D.partSubstLoop P s γ))) := by
  change flatToNestLoop D (fun i => (P i).arcs) (D.partCrossing P s)
    (fun i => (P i).planar.smoothing_pair) (Sum.map _ id (a.loop (Sum.inr (Sum.inr γ)))) = _
  rw [ha.loop_curve D P γ]
  rfl

/-- The renaming `totalIso` matches every closed curve of the smoothing of the composite diagram
with the same curve of the smoothing composed from the smoothings of the pieces. -/
private theorem sameClosedCurve_totalIso (ha : IsActIso D P s (D.partCrossing P s) a)
    (l : ((D.wireAct hD P).smoothing s).Loop) :
    D.SameClosedCurve P ν s l ((totalIso D hD P ν s a).loop l) := by
  have hE : ∀ i Q q, ((P i).arcs.smoothing Q).pair q = (P i).arcs.smoothingPair Q q :=
    fun i => (P i).planar.smoothing_pair
  have hsymm : ∀ c, flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) c =
      nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm c) := by
    intro c
    rw [← flatLoopClass_curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE,
      Equiv.apply_symm_apply]
  rcases l with n | u | γ
  · rw [totalIso_loop_inl D hD P ν ha n]
    obtain ⟨w, rfl⟩ := (loopNumber D P ν).surjective n
    rw [Equiv.symm_apply_apply]
    rcases w with l0 | x | γ₀
    · exact loopNumber_inl D P ν l0
    · exact loopNumber_inr_inl D P ν x
    · have h4 := hsymm (Sum.inr γ₀)
      change D.SameClosedCurve P ν s _ (nestCurveLoop D (fun i => (P i).arcs) (D.partCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm (Sum.inr γ₀)))
      rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm
        (Sum.inr γ₀) with δ | ⟨i, δ⟩
      · rw [hc] at h4
        refine (D.sameClosedCurve_inl_inr_inr_iff P ν s _ δ).2
          ⟨ν.symm γ₀, loopNumber_inr_inr D P ν γ₀, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact h4
      · rw [hc] at h4
        exact absurd h4 (flatLoopClass_inr_ne_nestLoopClass_inr D (fun i => (P i).arcs)
          (D.partCrossing P s) hE γ₀ i δ)
  · exact u.2.elim0
  · rw [totalIso_loop_curve D hD P ν ha γ]
    have h4 := hsymm (Sum.inl (D.partSubstLoop P s γ))
    rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm
      (Sum.inl (D.partSubstLoop P s γ)) with δ | ⟨i, δ⟩
    · rw [hc] at h4
      exact (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ).2 h4
    · rw [hc] at h4
      exact (D.sameClosedCurve_inr_inr_inner_iff P ν s γ i δ).2 h4

/-- The product cobordism along `SameClosedCurve` is the product cobordism of the renaming
`totalIso`. -/
private theorem ofMatching_sameClosedCurve_eq_ofIso (ha : IsActIso D P s (D.partCrossing P s) a) :
    Cobordism.ofMatching (D.SameClosedCurve P ν s) = Cobordism.ofIso (totalIso D hD P ν s a) :=
  Cobordism.ofMatching_eq_ofIso _ fun l _ =>
    ⟨fun h => ((D.existsUnique_sameClosedCurve P ν s).1 l).unique
      (sameClosedCurve_totalIso D hD P ν ha l) h,
      fun h => h ▸ sameClosedCurve_totalIso D hD P ν ha l⟩

include ν in
/-- The smoothing of a composite diagram has the arcs of the smoothing composed from the smoothings
of its pieces. -/
theorem smoothing_pair_partState (s : (D.wireAct hD P).State) (q : Fin k) :
    ((D.wireAct hD P).smoothing s).pair q =
      (D.smoothing fun i => (P i).smoothing (D.partState P s i)).pair q := by
  obtain ⟨a, -⟩ := actNat_self D P s s
  exact (totalIso D hD P ν s a).pair_eq q

/-- The renaming of the closed curves of a smoothing of a composite diagram as those of the
smoothing composed from the smoothings of the pieces, each being called the same curve. -/
noncomputable def closedCurveIso (s : (D.wireAct hD P).State) :
    ((D.wireAct hD P).smoothing s).Iso
      (D.smoothing fun i => (P i).smoothing (D.partState P s i)) :=
  Smoothing.Iso.ofMatching (D.smoothing_pair_partState hD P ν s) (D.SameClosedCurve P ν s)
    (D.existsUnique_sameClosedCurve P ν s).1 (D.existsUnique_sameClosedCurve P ν s).2

/-- The renaming `closedCurveIso` sends a closed curve to the closed curve that is the same. -/
theorem closedCurveIso_loop_eq_iff (s : (D.wireAct hD P).State)
    (l : ((D.wireAct hD P).smoothing s).Loop)
    (l' : (D.smoothing fun i => (P i).smoothing (D.partState P s i)).Loop) :
    (D.closedCurveIso hD P ν s).loop l = l' ↔ D.SameClosedCurve P ν s l l' :=
  Smoothing.Iso.ofMatching_loop_eq_iff _ _ _ _ l l'

/-- The product cobordism along `SameClosedCurve` is the product cobordism of the renaming
`closedCurveIso`. -/
theorem ofMatching_sameClosedCurve (s : (D.wireAct hD P).State) :
    Cobordism.ofMatching (D.SameClosedCurve P ν s) =
      Cobordism.ofIso (D.closedCurveIso hD P ν s) :=
  Cobordism.ofMatching_eq_ofIso_ofMatching _ _ _ _

end Total

/-! ### Naturality -/

section Main

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- On cobordisms, the operation of a planar arc diagram places them into the cylinders over its
holes. -/
private theorem coblMap_homMk_eq {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (O i) (O' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  (D.coblMap_eq_cobLift_map hD _).trans
    (multiLift_map_embedding (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)
      (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) (fun i => Cob3.homMk (C i)))

/-- **Naturality of the matching of curves.**  The product cobordisms along `SameClosedCurve` carry
the cobordism between two smoothings of a composite diagram to the cobordism that the planar
arc diagram `D` composes from the cobordisms between the smoothings of the pieces. -/
theorem homMk_cubeCob_comp_sameClosedCurve (s t : (D.wireAct hD P).State) :
    Cob3l.homMk ((D.wireAct hD P).cubeCob s t) ≫
        Cob3l.homMk (Cobordism.ofMatching (D.SameClosedCurve P ν t)) =
      Cob3l.homMk (Cobordism.ofMatching (D.SameClosedCurve P ν s)) ≫
        D.coblMap hD (X := fun i => Cob3l.of ((P i).smoothing (D.partState P s i)))
          (Y := fun i => Cob3l.of ((P i).smoothing (D.partState P t i)))
          (fun i => Cob3l.homMk ((P i).cubeCob (D.partState P s i) (D.partState P t i))) := by
  obtain ⟨a, b, ha, hb, hnat⟩ := actNat_self D P s t
  have h1 := subst_map_eq_transport_nestIso D (fun i => (P i).arcs) hD (fun i => (P i).planar)
    (O := D.partCrossing P s) (O' := D.partCrossing P t) fun x =>
      crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x))
  have h2 := (D.subst fun i => (P i).arcs).map_eq_transport_loopPermIso
    ((loopNumber D P ν).symm.trans (substLoopsEquiv D fun i => (P i).arcs))
    (D.partCrossing P s) (D.partCrossing P t) fun x =>
      crossingCob ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x)) (t (finSigmaFinEquiv x))
  have h3 := congrArg (Cobordism.transport a b) hnat
  rw [Cobordism.transport_transport, Smoothing.Iso.symm_trans, Smoothing.Iso.symm_trans,
    Cobordism.transport_refl] at h3
  have h4 := congrArg (Cobordism.transport
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.partCrossing P s)).symm
    (nestIso D (fun i => (P i).arcs) (fun i => (P i).planar.smoothing_pair) hD.smoothing_pair
      (hD.subst fun i => (P i).planar).smoothing_pair (D.partCrossing P t)).symm) h1
  rw [Cobordism.transport_transport, Smoothing.Iso.trans_symm, Smoothing.Iso.trans_symm,
    Cobordism.transport_refl] at h4
  have hM : (D.map fun i => (P i).cubeCob (D.partState P s i) (D.partState P t i)) =
      ((D.wireAct hD P).cubeCob s t).transport (totalIso D hD P ν s a)
        (totalIso D hD P ν t b) := by
    refine h4.symm.trans ?_
    rw [h2, ← h3, Cobordism.transport_transport, Cobordism.transport_transport]
    rfl
  have key : ((D.wireAct hD P).cubeCob s t).comp (Cobordism.ofMatching (D.SameClosedCurve P ν t)) =
      (Cobordism.ofMatching (D.SameClosedCurve P ν s)).comp
        (D.map fun i => (P i).cubeCob (D.partState P s i) (D.partState P t i)) := by
    rw [ofMatching_sameClosedCurve_eq_ofIso D hD P ν ha,
      ofMatching_sameClosedCurve_eq_ofIso D hD P ν hb]
    exact (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ hM).symm
  have hc : D.coblMap hD (X := fun i => Cob3l.of ((P i).smoothing (D.partState P s i)))
      (Y := fun i => Cob3l.of ((P i).smoothing (D.partState P t i)))
      (fun i => Cob3l.homMk ((P i).cubeCob (D.partState P s i) (D.partState P t i))) =
      Cob3l.homMk (D.map fun i => (P i).cubeCob (D.partState P s i) (D.partState P t i)) :=
    coblMap_homMk_eq D hD _
  exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk key).trans
    ((Cob3l.homMk_comp _ _).symm.trans
      (congrArg (fun m => Cob3l.homMk (Cobordism.ofMatching (D.SameClosedCurve P ν s)) ≫ m)
        hc.symm)))

end Main

end ArcDiagram

end BarNatan
