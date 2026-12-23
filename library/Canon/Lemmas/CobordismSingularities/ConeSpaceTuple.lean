import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.ConeCollar
import Canon.Lemmas.CobordismSingularities.LinkFibres

/-!
# The space of a bordism with singularities

The points of the strata of a member of a tuple form a configuration, so they glue to one space
with the deeper strata as closed subspaces and the collars of `Canon.Lemmas.…ConeCollar`.  For
a singularity datum the fibre of the wall over a point of a stratum is the link at its label.

## Main definitions

* `CobordismSingularities.SingularityShape.pointSets G β`: the points of the strata of a member.

## Main results

* `CobordismSingularities.SingularityShape.isConfiguration_pointSets`: they are a configuration.
* `CobordismSingularities.SingularityShape.mem_wall_iff`: the walls of a tuple.
* `CobordismSingularities.SingularityDatum.wall_fibre_eq`: the fibres are the links.
* `CobordismSingularities.SingularityDatum.wallPoint_surjective_iff`: the fibres that are empty
  are those over the labels with empty links.
-/

open Bundle HigherBord HigherCat CategoryTheory

namespace CobordismSingularities

variable {n k l m j c : ℕ} {K : Fin n → ℕ} {L : Type}

/-- Over every point of a stratum lies its zero vector, with the label of the point. -/
theorem IsStratum.exists_zero_vector {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) {β : Fin m}
    {z : StratumGraph n j L l} (hz : z ∈ G β) :
    (((z.1.1, (0, 0)), ⟨z.2.proj, 0⟩) : StratumGraph n j L l) ∈ G β := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, hlin, hG⟩ := hσ β
  rw [hG] at hz ⊢
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hq : ((q.1.1, (0 : (Fin r → ℝ) × (Fin n → ℝ)))) ∈ cornerBundle (σ β).M c :=
    ⟨⟨q.2.1.1, Submodule.zero_mem _⟩, q.2.2⟩
  refine ⟨⟨_, hq⟩, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_⟩
  · funext p
    simp [extendZero]
  · show F ⟨_, hq⟩ = ⟨(F q).proj, 0⟩
    rw [he q rfl, he ⟨_, hq⟩ rfl]
    exact congrArg (TotalSpace.mk a) (map_zero e)

/-- A point of a stratum has one label. -/
theorem IsStratum.label_eq {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) {β : Fin m}
    {z w : StratumGraph n j L l} (hz : z ∈ G β) (hw : w ∈ G β) (e : z.1.1 = w.1.1) :
    z.2.proj = w.2.proj := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, hlin, hG⟩ := hσ β
  rw [hG] at hz hw
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hw
  obtain ⟨a, f, hf⟩ := hlin q.1.1 q.2.1.1 q.2.2
  show (F q).proj = (F q').proj
  rw [hf q rfl, hf q' (Total.toInf_injective e.symm)]

namespace SingularityShape

variable {X : SingularityShape n k} {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}

/-- The points of the strata of the member `β`, vectors and values forgotten. -/
def pointSets (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) (β : Fin m)
    (j : Fin (k + 1)) : Set (TotalInf n l) :=
  (fun z => z.1.1) '' G j β

/-- The parts of the sum that is a point of a cone: its radial coordinate, the point of the
stratum beneath, and the change of the radial coordinate. -/
theorem coneSum_parts (i : Fin k) (a : ℝ) (v s : ℕ → ℝ) (q : (Fin n → ℝ) × ExtSimplex l)
    (hs : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), s p = 0) :
    ConeSpace.radial i
        ((Pi.single (radialCoord k i) a + linkEmb k i v + s, q) : TotalInf n l) = a ∧
      ConeSpace.stratumPoint i
        ((Pi.single (radialCoord k i) a + linkEmb k i v + s, q) : TotalInf n l) = (s, q) ∧
      ∀ a', ConeSpace.setRadial i a'
        ((Pi.single (radialCoord k i) a + linkEmb k i v + s, q) : TotalInf n l) =
          (Pi.single (radialCoord k i) a' + linkEmb k i v + s, q) := by
  have hr : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := fun hm => by
    have := (ConeSpace.radialCoord_mem_stratumCoords_iff i _).1 hm
    omega
  have hv : linkEmb k i v (radialCoord k i) = 0 :=
    linkEmb_eq_zero (linkCoord_ne_radialCoord i.is_lt) v
  refine ⟨?_, Prod.ext (funext fun p => ?_) rfl, fun a' => Prod.ext (funext fun p => ?_) rfl⟩
  · simp only [ConeSpace.radial, Pi.add_apply, Pi.single_eq_same, hv, hs _ hr, add_zero]
  · simp only [ConeSpace.stratumPoint]
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · rw [Set.indicator_of_mem hp]
      have h1 : p ≠ radialCoord k i := fun e => hr (e ▸ hp)
      have h2 : linkEmb k i v p = 0 := linkEmb_eq_zero (fun q hq =>
        linkCoord_notMem_stratumCoords i.is_lt (Nat.lt_succ_self _) q (hq.symm ▸ hp)) v
      simp only [Pi.add_apply, Pi.single_eq_of_ne h1, h2, zero_add]
    · rw [Set.indicator_of_notMem hp, hs p hp]
  · simp only [ConeSpace.setRadial]
    by_cases hp : p = radialCoord k i
    · subst hp
      simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same, hv, hs _ hr, add_zero]
    · simp only [Function.update_of_ne hp, Pi.add_apply, Pi.single_eq_of_ne hp]

/-- The points of the strata of a member of a tuple form a configuration over the box. -/
theorem isConfiguration_pointSets (h : X.IsTuple I G) (β : Fin m) :
    ConeSpace.IsConfiguration (pointSets G β) (boxFamily I) where
  subset_box j := by
    rintro _ ⟨z, hz, rfl⟩
    exact (h.1 j).subset_box β hz
  support j := by
    rintro _ ⟨z, hz, rfl⟩ p hp
    exact (h.2.1 j β z hz p hp).1
  nonneg j := by
    rintro _ ⟨z, hz, rfl⟩ i hij
    obtain ⟨r, σ, -, hσ⟩ := h.1 j
    obtain ⟨F, -, -, hF⟩ := (hσ β).2.2
    rw [hF] at hz
    obtain ⟨q, rfl⟩ := hz
    show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
    unfold extendZero
    split
    · exact q.2.2 ⟨_, ‹_›⟩ (by show k - ((i : ℕ) + 1) < k - (j : ℕ); omega)
    · exact le_rfl
  corner j := by
    rintro _ ⟨z, hz, rfl⟩ i hij h0
    obtain ⟨ε, -, hpos, hε⟩ := h.2.2 i ⟨j, Nat.lt_succ_of_le hij⟩ β
    obtain ⟨zS, hS, zE, -, a, b, -, h1, -, -, -⟩ :=
      (hε z (h0.trans_lt (hpos _ ((h.1 j).subset_box β hz)))).1 hz
    refine ⟨zS, hS, ?_⟩
    show zS.1.1 = ConeSpace.stratumPoint i z.1.1
    rw [h1]
    exact (coneSum_parts i a zE.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1).2.1.symm
  collar i := by
    choose ε hc hpos hε using fun j => h.2.2 i j β
    refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun j => ε j q,
      ContinuousOn.finset_inf'_apply _ fun j _ => hc j,
      fun q hq => (Finset.lt_inf'_iff _).2 fun j _ => hpos j q hq, fun j hij => ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hlt a' ha' hlt'
    have hle : ∀ q, (Finset.univ.inf' Finset.univ_nonempty fun j => ε j q) ≤
        ε ⟨j, Nat.lt_succ_of_le hij⟩ q := fun q => Finset.inf'_le _ (Finset.mem_univ _)
    obtain ⟨zS, hS, zE, hE, a, b, -, h1, h2, h3, h4⟩ :=
      (hε ⟨j, Nat.lt_succ_of_le hij⟩ z (hlt.trans_le (hle _))).1 hz
    obtain ⟨-, -, hset⟩ := coneSum_parts i a zE.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1
    obtain ⟨hrad, -, -⟩ := coneSum_parts i a' zE.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1
    have ht : z.1.1.2 = zS.1.1.2 := by rw [h1]
    refine ⟨((((Pi.single (radialCoord k i) a' + linkEmb k i zE.1.1.1 + zS.1.1.1 : ℕ → ℝ),
      zS.1.1.2), z.1.2), z.2), (hε ⟨j, Nat.lt_succ_of_le hij⟩ _ ?_).2
        ⟨zS, hS, zE, hE, a', b, ha', rfl, h2, h3, h4⟩, ?_⟩
    · rw [ht] at hlt'
      exact lt_of_eq_of_lt hrad (hlt'.trans_le (hle _))
    · show (_, zS.1.1.2) = ConeSpace.setRadial i a' z.1.1
      rw [h1]
      exact (hset a').symm
  compact j T hT hTc := (h.1 j).isCompact_points β hT hTc

/-- A point of a wall of a tuple is the sum of a point of the stratum beneath and a moved point of
the link at its label. -/
theorem mem_wall_iff (h : X.IsTuple I G) (β : Fin m) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (x : TotalInf n l) :
    (x ∈ pointSets G β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧ ConeSpace.radial i x = 0) ↔
      ∃ zS ∈ G i.succ β, ∃ zE ∈ X.link i zS.2.proj.ofTopology j, ∃ b,
        zE.1.2.2 = linkDirection n i b zS.2.snd ∧
          x = (linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2) := by
  obtain ⟨ε, -, hpos, hε⟩ := h.2.2 i j β
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h0⟩
    obtain ⟨zS, hS, zE, hE, a, b, -, h1, -, h3, -⟩ :=
      (hε z (lt_of_eq_of_lt h0 (hpos _ ((h.1 _).subset_box β hz)))).1 hz
    obtain ⟨hrad, -, -⟩ := coneSum_parts i a zE.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1
    have ha : a = 0 := hrad.symm.trans ((congrArg (ConeSpace.radial i) h1).symm.trans h0)
    refine ⟨zS, hS, zE, hE, b, h3, ?_⟩
    show z.1.1 = _
    rw [h1, ha, Pi.single_zero, zero_add]
  · rintro ⟨zS, hS, zE, hE, b, h3, rfl⟩
    obtain ⟨hrad, -, -⟩ := coneSum_parts i 0 zE.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1
    rw [Pi.single_zero, zero_add] at hrad
    refine ⟨⟨(((linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2)), zE.2),
      (hε _ ?_).2 ⟨zS, hS, zE, hE, 0, b, le_rfl, ?_, rfl, h3, rfl⟩, rfl⟩, hrad⟩
    · exact lt_of_eq_of_lt hrad (hpos _ ((h.1 i.succ).subset_box β hS))
    · rw [Pi.single_zero, zero_add]

end SingularityShape

namespace SingularityDatum

variable {X : SingularityDatum n k} {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : ∀ j : Fin (k + 1), Fin m → Set (X.toShape.Graph j l)}

/-- For a datum the fibre of the wall over a point of a stratum is the link at its label, moved to
the coordinates that are free there. -/
theorem wall_fibre_eq (h : X.toShape.IsTuple I G) (β : Fin m) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) {zS : X.toShape.Graph i.succ l} (hS : zS ∈ G i.succ β) :
    {x | x ∈ SingularityShape.pointSets G β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
      ConeSpace.radial i x = 0 ∧ ConeSpace.stratumPoint i x = zS.1.1} =
      (fun e : ℕ → ℝ => ((linkEmb k i e + zS.1.1.1, zS.1.1.2) : TotalInf n l)) ''
        ((fun w => w.1.1.1) '' X.link i zS.2.proj.ofTopology j) := by
  ext x
  constructor
  · rintro ⟨hx, h0, hpt⟩
    obtain ⟨zS', hS', zE, hE, b, -, rfl⟩ :=
      (SingularityShape.mem_wall_iff h β i j x).1 ⟨hx, h0⟩
    have hsum := (SingularityShape.coneSum_parts i 0 zE.1.1.1 zS'.1.1.1 zS'.1.1.2
      fun p hp => (h.2.1 i.succ β zS' hS' p hp).1).2.1
    rw [Pi.single_zero, zero_add] at hsum
    have heq : zS'.1.1 = zS.1.1 := hsum.symm.trans hpt
    rw [(h.1 i.succ).label_eq hS' hS heq] at hE
    exact ⟨_, ⟨zE, hE, rfl⟩, by rw [heq]⟩
  · rintro ⟨e, ⟨w, hw, rfl⟩, rfl⟩
    have hS0 := (h.1 i.succ).exists_zero_vector hS
    have hw0 := ((X.isLink i zS.2.proj.ofTopology).1.1 j).exists_zero_vector (β := 0) hw
    have hsum := (SingularityShape.coneSum_parts i 0 w.1.1.1 zS.1.1.1 zS.1.1.2
      fun p hp => (h.2.1 i.succ β zS hS p hp).1).2.1
    rw [Pi.single_zero, zero_add] at hsum
    have hzero : linkDirection n i 0 (0 : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))) = 0 := by
      funext d
      simp only [linkDirection, Pi.zero_apply]
      split_ifs <;> simp
    obtain ⟨h1, h2⟩ := (SingularityShape.mem_wall_iff h β i j
      (linkEmb k i w.1.1.1 + zS.1.1.1, zS.1.1.2)).2 ⟨_, hS0, _, hw0, 0, hzero.symm, rfl⟩
    exact ⟨h1, h2, hsum⟩

/-- The projection of the wall of a member to a stratum is onto exactly when the link at every
label that occurs in that stratum is inhabited. -/
theorem wallPoint_surjective_iff (h : X.toShape.IsTuple I G) (β : Fin m) (i : Fin k) :
    Function.Surjective
        (ConeSpace.wallPoint (SingularityShape.isConfiguration_pointSets h β) i) ↔
      ∀ zS ∈ G i.succ β, ∃ j, (X.link i zS.2.proj.ofTopology j).Nonempty := by
  constructor
  · intro hsurj zS hS
    obtain ⟨a, ha⟩ := hsurj ⟨zS.1.1, zS, hS, rfl⟩
    have hmem : a.1.point ∈ {x | x ∈ SingularityShape.pointSets G β a.1.idx ∧
        ConeSpace.radial i x = 0 ∧ ConeSpace.stratumPoint i x = zS.1.1} :=
      ⟨a.1.mem, a.2, congrArg Subtype.val ha⟩
    rw [show a.1.idx = (⟨a.1.idx, Nat.lt_succ_of_le a.1.idx_le⟩ : Fin ((i : ℕ) + 1)).castLE
      (Nat.succ_le_succ i.isLt.le) from Fin.ext rfl, wall_fibre_eq h β i _ hS] at hmem
    obtain ⟨_, ⟨w, hw, -⟩, -⟩ := hmem
    exact ⟨_, w, hw⟩
  · rintro hne ⟨_, zS, hS, rfl⟩
    obtain ⟨j, w, hw⟩ := hne zS hS
    have hmem : ((linkEmb k i w.1.1.1 + zS.1.1.1, zS.1.1.2) : TotalInf n l) ∈
        {x | x ∈ SingularityShape.pointSets G β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
          ConeSpace.radial i x = 0 ∧ ConeSpace.stratumPoint i x = zS.1.1} := by
      rw [wall_fibre_eq h β i j hS]
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let hc := SingularityShape.isConfiguration_pointSets h β
    let piece : ConeSpace.Pieces (SingularityShape.pointSets G β) (i : ℕ) :=
      ⟨⟨j.castLE (Nat.succ_le_succ i.isLt.le), Nat.le_of_lt_succ j.is_lt⟩, _, hmem.1⟩
    refine ⟨⟨ConeSpace.glue hc piece, (ConeSpace.radialOn_glue hc le_rfl piece).trans hmem.2.1⟩,
      Subtype.ext ?_⟩
    show ConeSpace.stratumPoint i (ConeSpace.glue hc piece).point = zS.1.1
    rw [← hmem.2.2]
    exact (ConeSpace.eq_comp_glue hc
      (fun q : ConeSpace.Pieces (SingularityShape.pointSets G β) (i : ℕ) =>
        ConeSpace.stratumPoint i q.2.1)
      (fun q i' _ hi' _ => (ConeSpace.stratumPoint_stratumPoint
        (Fin.le_def.2 hi'.le) q.2.1).symm) piece).symm

end SingularityDatum

end CobordismSingularities
