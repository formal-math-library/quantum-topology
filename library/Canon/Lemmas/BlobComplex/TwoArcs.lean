/-
Two arcs closed to a circle.
-/
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# Two arcs closed to a circle

* `BlobComplex.ManifoldSanity.pointArc`, `BlobComplex.ManifoldSanity.twoArcs`: the product of one
  point, and of two, with the interval.
* `BlobComplex.ManifoldSanity.joinArcs`: the two arcs joined at one end.
* `BlobComplex.ManifoldSanity.halves`: the same gluing onto the product of a point with the interval.
* `BlobComplex.ManifoldSanity.joinBoth`: the two arcs joined at both ends.
-/

noncomputable section

open Set Topology

namespace BlobComplex.ManifoldSanity

/-- The product of a point with the interval is the interval. -/
def pointArc : point.prodInterval ≃ₜ interval :=
  Homeomorph.punitProd unitInterval

/-- The products of two points with the interval, as the product of the pair. -/
def twoArcs : point.prodInterval.sum point.prodInterval ≃ₜ twoPoints.prodInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Sum.elim (fun p : PUnit × unitInterval => ((false, p.2) : Bool × unitInterval))
        fun p : PUnit × unitInterval => (true, p.2))
      ⟨by
        rintro (⟨⟨⟩, (s : unitInterval)⟩ | ⟨⟨⟩, (s : unitInterval)⟩)
          (⟨⟨⟩, (t : unitInterval)⟩ | ⟨⟨⟩, (t : unitInterval)⟩) h
        · exact congrArg Sum.inl (Prod.ext rfl (Prod.ext_iff.1 h).2)
        · exact Bool.noConfusion (Prod.ext_iff.1 h).1
        · exact Bool.noConfusion (Prod.ext_iff.1 h).1
        · exact congrArg Sum.inr (Prod.ext rfl (Prod.ext_iff.1 h).2),
      by
        rintro ⟨(_ | _), t⟩
        exacts [⟨Sum.inl (PUnit.unit, t), rfl⟩, ⟨Sum.inr (PUnit.unit, t), rfl⟩]⟩)
    (continuous_sumElim.2 ⟨continuous_const.prodMk continuous_snd,
      continuous_const.prodMk continuous_snd⟩)

/-- The middle of an arc stays in the interval. -/
theorem half_mem (q : Bool × unitInterval) :
    ((if q.1 then (1 : ℝ) else 0) + q.2) / 2 ∈ unitInterval := by
  constructor <;> split_ifs <;> linarith [q.2.2.1, q.2.2.2]

/-- Two arcs joined at one end. -/
def joinArcs : Gluing twoPoints.prodInterval interval where
  seam := point
  fst := ⟨fun _ => ⟨(false, 1), mem_boundary_twoPoints (Or.inr rfl)⟩, continuous_const⟩
  snd := ⟨fun _ => ⟨(true, 0), mem_boundary_twoPoints (Or.inl rfl)⟩, continuous_const⟩
  fst_injective := Function.injective_of_subsingleton (α := PUnit) _
  snd_injective := Function.injective_of_subsingleton (α := PUnit) _
  disjoint_range := Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ => by
    exact Bool.noConfusion (congrArg Prod.fst (congrArg Subtype.val (hp.trans hq.symm)))
  proj := ⟨fun q : Bool × unitInterval =>
      (⟨((if q.1 then (1 : ℝ) else 0) + q.2) / 2, half_mem q⟩ : unitInterval),
    Continuous.subtype_mk ((((continuous_of_discreteTopology (α := Bool)
      (f := fun b => if b then (1 : ℝ) else 0)).comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).div_const 2) half_mem⟩
  proj_surjective (t : unitInterval) := by
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact ⟨(false, ⟨2 * t, by linarith [t.2.1], by linarith⟩), Subtype.ext (by
        show ((if false = true then (1 : ℝ) else 0) + 2 * t) / 2 = t
        simp)⟩
    · exact ⟨(true, ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩), Subtype.ext (by
        show ((if true = true then (1 : ℝ) else 0) + (2 * t - 1)) / 2 = t
        simp)⟩
  proj_eq_iff := fun (⟨a, (x : unitInterval)⟩ : Bool × unitInterval)
      (⟨b, (y : unitInterval)⟩ : Bool × unitInterval) => by
    constructor
    · intro h
      have h : ((if a then (1 : ℝ) else 0) + x) / 2 = ((if b then (1 : ℝ) else 0) + y) / 2 :=
        congrArg Subtype.val h
      cases a <;> cases b <;> simp at h
      · exact Or.inl (Prod.ext rfl (Subtype.ext h))
      · exact Or.inr ⟨⟨⟩, Or.inl ⟨Prod.ext rfl (Subtype.ext (by
            show (x : ℝ) = 1; linarith [x.2.2, y.2.1])), Prod.ext rfl (Subtype.ext (by
            show (y : ℝ) = 0; linarith [x.2.2, y.2.1]))⟩⟩
      · exact Or.inr ⟨⟨⟩, Or.inr ⟨Prod.ext rfl (Subtype.ext (by
            show (x : ℝ) = 0; linarith [x.2.1, y.2.2])), Prod.ext rfl (Subtype.ext (by
            show (y : ℝ) = 1; linarith [x.2.1, y.2.2]))⟩⟩
      · exact Or.inl (Prod.ext rfl (Subtype.ext h))
    · rintro (h | ⟨p, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · rw [h]
      · cases h1; cases h2
        apply Subtype.ext
        exact (show ((if false = true then (1 : ℝ) else 0) + 1) / 2 =
          ((if true = true then (1 : ℝ) else 0) + 0) / 2 by simp)
      · cases h1; cases h2
        apply Subtype.ext
        exact (show ((if true = true then (1 : ℝ) else 0) + 0) / 2 =
          ((if false = true then (1 : ℝ) else 0) + 1) / 2 by simp)

/-- Two arcs joined at both ends. -/
def joinBoth : Gluing twoPoints.prodInterval circle where
  seam := twoPoints
  fst := ⟨fun b => ⟨(b, 1), mem_boundary_twoPoints (Or.inr rfl)⟩,
    continuous_of_discreteTopology (α := Bool)⟩
  snd := ⟨fun b : Bool => ⟨(!b, 0), mem_boundary_twoPoints (Or.inl rfl)⟩,
    continuous_of_discreteTopology (α := Bool)⟩
  fst_injective a b h := congrArg Prod.fst (congrArg Subtype.val h)
  snd_injective a b h := Bool.not_inj (congrArg Prod.fst (congrArg Subtype.val h))
  disjoint_range := Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
    one_ne_zero (α := unitInterval) (congrArg Prod.snd (congrArg Subtype.val (hp.trans hq.symm)))
  proj := closeUp.proj.comp joinArcs.proj
  proj_surjective := closeUp.proj_surjective.comp joinArcs.proj_surjective
  proj_eq_iff u v := by
    show closeUp.proj (joinArcs.proj u) = closeUp.proj (joinArcs.proj v) ↔ _
    rw [closeUp.proj_eq_iff]
    have h0 : ∀ w, joinArcs.proj w = (0 : unitInterval) → w = (false, (0 : unitInterval)) := by
      rintro ⟨(b : Bool), (t : unitInterval)⟩ h
      have h : ((if b then (1 : ℝ) else 0) + t) / 2 = 0 := congrArg Subtype.val h
      cases b <;> simp at h
      · exact Prod.ext rfl h
      · linarith [t.2.1]
    have h1 : ∀ w, joinArcs.proj w = (1 : unitInterval) → w = (true, (1 : unitInterval)) := by
      rintro ⟨(b : Bool), (t : unitInterval)⟩ h
      have h : ((if b then (1 : ℝ) else 0) + t) / 2 = 1 := congrArg Subtype.val h
      cases b <;> simp at h
      · linarith [t.2.2]
      · exact Prod.ext rfl (Subtype.ext (show (t : ℝ) = 1 by linarith))
    constructor
    · rintro (h | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩)
      · rcases (joinArcs.proj_eq_iff u v).1 h with h | ⟨_, h | h⟩
        exacts [Or.inl h, Or.inr ⟨false, Or.inl h⟩, Or.inr ⟨false, Or.inr h⟩]
      · exact Or.inr ⟨true, Or.inr ⟨h0 u hu, h1 v hv⟩⟩
      · exact Or.inr ⟨true, Or.inl ⟨h1 u hu, h0 v hv⟩⟩
    · have e0 : joinArcs.proj (false, (0 : unitInterval)) = (0 : unitInterval) :=
        Subtype.ext (show ((if false = true then (1 : ℝ) else 0) + 0) / 2 = 0 by simp)
      have e1 : joinArcs.proj (true, (1 : unitInterval)) = (1 : unitInterval) :=
        Subtype.ext (show ((if true = true then (1 : ℝ) else 0) + 1) / 2 = 1 by simp)
      rintro (h | ⟨b, h⟩)
      · exact Or.inl (congrArg _ h)
      · cases b
        · exact Or.inl ((joinArcs.proj_eq_iff u v).2 (Or.inr ⟨⟨⟩, h⟩))
        · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inr ⟨⟨⟩, Or.inr ⟨(congrArg _ hu).trans e1, (congrArg _ hv).trans e0⟩⟩
          · exact Or.inr ⟨⟨⟩, Or.inl ⟨(congrArg _ hu).trans e0, (congrArg _ hv).trans e1⟩⟩

/-- The product of a point with the interval, cut at the middle. -/
def halves : Gluing (point.prodInterval.sum point.prodInterval) point.prodInterval :=
  let g := joinArcs.precomp twoArcs
  { seam := g.seam
    fst := g.fst
    snd := g.snd
    fst_injective := g.fst_injective
    snd_injective := g.snd_injective
    disjoint_range := g.disjoint_range
    proj := (⟨pointArc.symm, pointArc.symm.continuous⟩ : C(interval, point.prodInterval)).comp g.proj
    proj_surjective := pointArc.symm.surjective.comp g.proj_surjective
    proj_eq_iff := fun x y => pointArc.symm.injective.eq_iff.trans (g.proj_eq_iff x y) }

end BlobComplex.ManifoldSanity

end
