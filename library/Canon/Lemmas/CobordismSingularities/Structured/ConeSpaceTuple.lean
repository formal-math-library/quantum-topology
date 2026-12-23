import Canon.Lemmas.CobordismSingularities.ConeCollar
import Canon.Lemmas.CobordismSingularities.Structured.TuplePoints

/-!
# The space of a bordism with structured singularities

The points of the strata of a member of a tuple form a configuration, so they glue to one space
with the deeper strata as closed subspaces, their complements as open ones and the collars of
`Canon.Lemmas.CobordismSingularities.ConeCollar`.  For a datum the wall of codimension `i + 1` is,
over the stratum, the pullback of the links.

## Main definitions

* `StructuredShape.Tuple.pointSets p β`: the points of the strata of a member.

## Main results

* `StructuredShape.Tuple.isConfiguration_pointSets`: they are a configuration.
* `StructuredSingularityDatum.exists_wall_homeomorph`: the points of a stratum on the wall are the
  pullback of the links, over the stratum.
* `StructuredSingularityDatum.wallPoint_surjective_iff`: the fibres of the glued wall that are
  empty are those over the labels with empty links.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ}

namespace StructuredShape.Tuple

variable {X : StructuredShape n k} (p : X.Tuple m K l)

/-- The points of the strata of the member `β`, vectors and values forgotten. -/
def pointSets (β : Fin m) (j : Fin (k + 1)) : Set (TotalInf n l) :=
  (fun z => z.1.1) '' p.strata j β

/-- The points of the strata of a member of a tuple form a configuration over the box. -/
theorem isConfiguration_pointSets (β : Fin m) :
    ConeSpace.IsConfiguration (p.pointSets β) (boxFamily p.intervals) where
  subset_box j := by
    rintro _ ⟨z, hz, rfl⟩
    exact p.subset_box j β hz
  support j := by
    rintro _ ⟨z, hz, rfl⟩ q hq
    exact p.strataPoints_coords j β hz hq
  nonneg j := by
    rintro _ ⟨z, hz, rfl⟩ i hij
    exact p.strataPoints_radial_nonneg j β hz hij
  corner j := by
    rintro _ ⟨z, hz, rfl⟩ i hij h0
    obtain ⟨zS, hS, he⟩ := p.collapse_mem β hz hij h0
    exact ⟨zS, hS, he⟩
  collar i := by
    choose ε hc hpos hε using fun j => p.2.2.2.2.1 i j β
    refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun j => ε j q,
      ContinuousOn.finset_inf'_apply _ fun j _ => hc j,
      fun q hq => (Finset.lt_inf'_iff _).2 fun j _ => hpos j q hq, fun j hij => ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hlt a' ha' hlt'
    let j' : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hij⟩
    have hle : ∀ q, (Finset.univ.inf' Finset.univ_nonempty fun j => ε j q) ≤ ε j' q :=
      fun q => Finset.inf'_le _ (Finset.mem_univ _)
    obtain ⟨ι, hW, -, -, hproj, -⟩ := p.2.2.2.1 i j' β
    obtain ⟨zS, hS, zE, hE, pt, hpt, a, b, -, hb, h1, h2, h3⟩ :=
      (hε j' z (hlt.trans_le (hle _))).1 hz
    have hr : pt.1 (radialCoord k i) = 0 := by
      obtain ⟨s, hs, hse⟩ := hW ▸ hpt
      rw [← show ι s = pt from congrArg Prod.snd hse]
      exact (hproj s hs).2.2.1
    have ht : z.1.1.2 = zS.1.1.2 := (congrArg (fun y : TotalInf n l => y.2) h1 :)
    refine ⟨((((Pi.single (radialCoord k i) a' + pt.1 : ℕ → ℝ), zS.1.1.2), z.1.2), z.2),
      (hε j' _ ?_).2 ⟨zS, hS, zE, hE, pt, hpt, a', b, ha', hb, rfl, h2, h3⟩, ?_⟩
    · show (Pi.single (radialCoord k i) a' + pt.1 : ℕ → ℝ) (radialCoord k i) < ε j' zS.1.1.2
      rw [Pi.add_apply, Pi.single_eq_same, hr, add_zero, ← ht]
      exact hlt'.trans_le (hle _)
    · show (_, zS.1.1.2) = ConeSpace.setRadial i a' z.1.1
      refine Prod.ext (funext fun q => ?_) ht.symm
      have hx := congrArg (fun y : TotalInf n l => y.1 q) h1
      simp only [ConeSpace.setRadial]
      by_cases hq : q = radialCoord k i
      · subst hq
        simp [hr]
      · simp only [Function.update_of_ne hq, Pi.add_apply, Pi.single_eq_of_ne hq, zero_add]
        rw [hx]
        simp [Pi.single_eq_of_ne hq]
  compact j T hT hTc := by
    convert p.isCompact_strataPoints j β hT hTc using 1
    ext x
    exact and_comm

end StructuredShape.Tuple

namespace StructuredSingularityDatum

open StructuredShape.Tuple

variable (X : StructuredSingularityDatum n k) (p : X.toStructuredShape.Tuple m K l) (i : Fin k)
  (β : Fin m)

/-- The points of the pullback of the stratum `j` of the links to the stratum of codimension
`i + 1`. -/
abbrev PullbackPoints (j : Fin ((i : ℕ) + 1)) : Type :=
  {q : TotalInf n l × (ℕ → ℝ) // ∃ zS ∈ p.strata i.succ β,
    ∃ e, (zS.2.proj, e) ∈ X.toStructuredShape.linkVectors i j ∧ q = (zS.1.1, e.1)}

/-- The points of the stratum `j` on the wall of codimension `i + 1` are, over the stratum, the
pullback of the links. -/
theorem exists_wall_homeomorph (j : Fin ((i : ℕ) + 1)) :
    ∃ e : X.PullbackPoints p i β j ≃ₜ
        {x : TotalInf n l // x ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
          ConeSpace.radial i x = 0},
      ∀ q, ConeSpace.stratumPoint i (e q).1 = q.1.1 := by
  obtain ⟨ε, ι, hεc, hεpos, hι, hemb, himg⟩ := X.exists_collar p i j β
  have hpos : ∀ q : X.PullbackPoints p i β j, 0 < ε q.1.1.2 := fun q => by
    obtain ⟨zS, hS, e, -, he⟩ := q.2
    rw [show q.1.1 = zS.1.1 from congrArg Prod.fst he]
    exact hεpos _ (p.subset_box i.succ β hS)
  have hmem : ∀ q : X.PullbackPoints p i β j,
      (ι q.1, q.1.1.2) ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
        ConeSpace.radial i ((ι q.1, q.1.1.2) : TotalInf n l) = 0 := fun q => by
    refine ⟨?_, (hι q.1 q.2).1⟩
    obtain ⟨h, -⟩ := himg.subset ⟨(0, q.1), ⟨⟨Set.self_mem_Ici, q.2⟩, hpos q⟩, rfl⟩
    obtain ⟨z, hz, he⟩ := h
    exact ⟨z, hz, he.trans (Prod.ext (by simp) rfl)⟩
  let f : X.PullbackPoints p i β j → {x : TotalInf n l //
      x ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧ ConeSpace.radial i x = 0} :=
    fun q => ⟨(ι q.1, q.1.1.2), hmem q⟩
  have hf : Topology.IsEmbedding f := by
    refine (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 ?_
    have h0 : Topology.IsEmbedding
        (fun q : X.PullbackPoints p i β j => ((0, q.1) : ℝ × (TotalInf n l × (ℕ → ℝ)))) :=
      (isEmbedding_prodMkRight 0).comp Topology.IsEmbedding.subtypeVal
    convert hemb.comp
      (h0.codRestrict _ fun q => Set.mk_mem_prod (Set.self_mem_Ici (a := (0 : ℝ))) q.2) using 1
    funext q
    refine Prod.ext ?_ rfl
    show ι q.1 = Pi.single (radialCoord k i) (0 : ℝ) + ι q.1
    rw [Pi.single_zero, zero_add]
  have hsurj : Function.Surjective f := by
    rintro ⟨x, ⟨z, hz, rfl⟩, h0⟩
    have h0' : z.1.1.1 (radialCoord k i) = 0 := h0
    obtain ⟨⟨a, q⟩, ⟨⟨-, hq⟩, -⟩, he⟩ := himg.symm.subset
      ⟨⟨z, hz, rfl⟩, h0'.trans_lt (hεpos _ (p.subset_box _ β hz))⟩
    have hx : (Pi.single (radialCoord k i) a + ι q, q.1.2) = z.1.1 := he
    have ha : a = 0 := by
      have := congrArg (fun y : TotalInf n l => y.1 (radialCoord k i)) hx
      simpa [(hι q hq).1, h0'] using this
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    show (ι q, q.1.2) = z.1.1
    rw [← hx, ha]
    exact Prod.ext (by simp) rfl
  refine ⟨hf.toHomeomorphOfSurjective hsurj, fun q => ?_⟩
  exact Prod.ext (hι q.1 q.2).2 rfl

/-- The projection of the glued wall to a stratum is onto exactly when the link at every label
that occurs in the stratum is inhabited. -/
theorem wallPoint_surjective_iff :
    Function.Surjective (ConeSpace.wallPoint (p.isConfiguration_pointSets β) i) ↔
      ∀ zS ∈ p.strata i.succ β, ∃ j, ∃ zE ∈ X.link i j, zE.1.2.2.proj = zS.2.proj := by
  constructor
  · intro hsurj zS hS
    obtain ⟨a, ha⟩ := hsurj ⟨zS.1.1, zS, hS, rfl⟩
    let j : Fin ((i : ℕ) + 1) := ⟨a.1.idx, Nat.lt_succ_of_le a.1.idx_le⟩
    obtain ⟨e, he⟩ := X.exists_wall_homeomorph p i β j
    have hm : a.1.point ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
      convert a.1.mem using 2
      exact Fin.ext rfl
    obtain ⟨q, hq⟩ := e.surjective ⟨a.1.point, hm, a.2⟩
    obtain ⟨zS', hS', v, ⟨zE, hE, hzE⟩, hqe⟩ := q.2
    have hpt : zS'.1.1 = zS.1.1 := by
      rw [← show q.1.1 = zS'.1.1 from congrArg Prod.fst hqe, ← he q, hq]
      exact congrArg Subtype.val ha
    refine ⟨j, zE, hE, (congrArg Prod.fst hzE).trans ?_⟩
    obtain ⟨w₁, hw₁, e₁, h₁⟩ := X.zero_mem_strata p β i.succ hS'
    obtain ⟨w₂, hw₂, e₂, h₂⟩ := X.zero_mem_strata p β i.succ hS
    rw [← h₁, ← h₂]
    obtain ⟨r, σ, -, hσ⟩ := p.2.1 i.succ
    obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    change _ ∈ p.1.2.1 i.succ β at hw₁ hw₂
    rw [hG] at hw₁ hw₂
    obtain ⟨q₁, rfl⟩ := hw₁
    obtain ⟨q₂, rfl⟩ := hw₂
    have hqq : q₁ = q₂ := Subtype.ext (Prod.ext
      (Total.toInf_injective ((congrArg Prod.fst e₁).trans (hpt.trans (congrArg Prod.fst e₂).symm)))
      (Prod.ext (extendZero_injective r ((congrArg (fun y => y.2.1) e₁).trans
        (congrArg (fun y => y.2.1) e₂).symm))
        ((congrArg (fun y => y.2.2) e₁).trans (congrArg (fun y => y.2.2) e₂).symm)))
    rw [hqq]
  · rintro hne ⟨_, zS, hS, rfl⟩
    obtain ⟨j, zE, hE, hx⟩ := hne zS hS
    obtain ⟨e, he⟩ := X.exists_wall_homeomorph p i β j
    obtain ⟨zE', hE', hzE'⟩ :=
      X.zero_vector_mem_linkVectors i j (e := zE.1.1) ⟨zE, hE, Prod.ext hx rfl⟩
    let q : X.PullbackPoints p i β j :=
      ⟨(zS.1.1, zE.1.1.1), zS, hS, (zE.1.1.1, 0), ⟨zE', hE', hzE'⟩, rfl⟩
    let piece : ConeSpace.Pieces (p.pointSets β) (i : ℕ) :=
      ⟨⟨j.castLE (Nat.succ_le_succ i.isLt.le), Nat.le_of_lt_succ j.is_lt⟩, _, (e q).2.1⟩
    let hc := p.isConfiguration_pointSets β
    refine ⟨⟨ConeSpace.glue hc piece, (ConeSpace.radialOn_glue hc le_rfl piece).trans (e q).2.2⟩,
      Subtype.ext ?_⟩
    show ConeSpace.stratumPoint i (ConeSpace.glue hc piece).point = zS.1.1
    rw [← show q.1.1 = zS.1.1 from rfl, ← he q]
    exact (ConeSpace.eq_comp_glue hc
      (fun y : ConeSpace.Pieces (p.pointSets β) (i : ℕ) => ConeSpace.stratumPoint i y.2.1)
      (fun y i' _ hi' _ => (ConeSpace.stratumPoint_stratumPoint
        (Fin.le_def.2 hi'.le) y.2.1).symm) piece).symm

end StructuredSingularityDatum

end CobordismSingularities
