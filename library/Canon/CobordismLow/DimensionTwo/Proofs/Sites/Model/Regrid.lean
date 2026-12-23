import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Moving the intervals of a family

A family pulled back along a map of parameters and cut to other intervals inside its spans is a
family again when the members submerse onto the times over the new intervals.  The new intervals
need not lie in old ones.  Intervals moving over each simplex times the interval, agreeing on faces
and regular all the way, so deform bordisms naturally in the simplices.

## Main definitions

* `CobordismLow.Sites.IsRegridding`, `CobordismLow.Sites.regrid`: the cut family.
* `CobordismLow.Sites.Sweep.ofGrid`: the deformation along moving intervals.

## Main results

* `CobordismLow.Sites.isPiece_regrid`, `regrid_self`, `regrid_reindex`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {n m : ℕ} {k k' : Fin n → ℕ} {a b e : SimplexCategory} {D : FieldType n}

/-- Other intervals over a map of parameters lie in the spans of a family, and its members submerse
onto the times over them. -/
structure IsRegridding (σ : StructuredFamily (fieldStructure D) m k b)
    (c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (J : IntervalGrid k' a.len) : Prop where
  span : ∀ i s, (σ.family.intervals i).lo 0 (c s) ≤ (J i).lo 0 s ∧
    (J i).hi (Fin.last _) s ≤ (σ.family.intervals i).hi (Fin.last _) (c s)
  regular : ∀ p : Point n a.len, timeParam p ∈ J.box → (p.1, c p.2) ∈ σ.family.total →
    ∀ i j, p.1.2 i ∈ Icc ((J i).lo j p.2) ((J i).hi j p.2) →
      SurjectsOntoTimesFrom (verticalTangent σ.family.total (p.1, c p.2)) i

variable {σ : StructuredFamily (fieldStructure D) m k b}
  {c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)}
  {J : IntervalGrid k' a.len} (h : IsRegridding σ c J)
include h

/-- The new box lies over the old one. -/
theorem IsRegridding.mapsTo_box {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ J.box) : (q.1, c q.2) ∈ σ.family.intervals.box := fun i ↦
  ⟨(h.span i q.2).1.trans_lt (hq i).1, (hq i).2.trans_le (h.span i q.2).2⟩

/-- A part cut to the new intervals is a family of bordisms. -/
theorem IsRegridding.isBordismFamily (β : Fin m) :
    IsBordismFamily J ({p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.family.part β} :
      Set (Point n a.len)) := by
  set S : Set (Point n a.len) := {p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.family.part β}
  have hM := σ.family.isBordismFamily β
  have hpull : Continuous fun q : Point n a.len ↦ ((q.1, c q.2) : Point n b.len) :=
    continuous_fst.prodMk (c.continuous.comp continuous_snd)
  have hclosed : ∀ p ∈ closure S, timeParam p ∈ J.box → p ∈ S := fun p hp hbox ↦
    ⟨hbox, hM.isClosed _
      (map_mem_closure (f := fun q : Point n a.len ↦ ((q.1, c q.2) : Point n b.len)) hpull hp
        fun q hq ↦ hq.2)
      (h.mapsTo_box (q := timeParam p) hbox)⟩
  have hbdd : Bornology.IsBounded ((fun p : Point n a.len ↦ p.1.1) '' S) := by
    refine hM.bounded.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp.2, rfl⟩
  refine
    { mem_box := fun p hp ↦ hp.1
      exists_chart := ?_
      isClosed := hclosed
      proper := fun K hK hKJ ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKJ
      bounded := hbdd
      submersive := fun p hp i j ht ↦ ?_ }
  · obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    refine ⟨N, fun p hp ↦ hN _ hp.2, IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
    exact ⟨_, inclPoint N ⁻¹' (timeParam ⁻¹' J.box), hfam.preimage c.continuous, hq.2,
      (J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N), hq.1,
      fun x hx ↦ and_iff_right hx⟩
  · rw [verticalTangent_eq_of_eventually (M := σ.family.part β) (M' := S) (c := c)
      (((J.isOpen_box.preimage continuous_timeParam).eventually_mem hp.1).mono
        fun _ hq ↦ and_iff_right hq),
      BordismFamily.verticalTangent_part (a := b) σ.family hp.2]
    exact h.regular p hp.1 (σ.family.mem_total_of_mem_part hp.2) i j ht

/-- The bordisms cut to the new intervals. -/
def regridFamily : BordismFamily n m k' a.len where
  intervals := J
  part β := {p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.family.part β}
  isBordismFamily := h.isBordismFamily
  disjoint _ _ hne :=
    Set.disjoint_left.2 fun _ hp hq ↦ Set.disjoint_left.1 (σ.family.disjoint hne) hp.2 hq.2

/-- The points of the cut bordisms. -/
theorem mem_total_regridFamily_iff {p : Point n a.len} :
    p ∈ (regridFamily h).total ↔ timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.family.total := by
  simp only [BordismFamily.total, mem_iUnion]
  exact ⟨fun ⟨β, hb, hp⟩ ↦ ⟨hb, β, hp⟩, fun ⟨hb, β, hp⟩ ↦ ⟨β, hb, hp⟩⟩

/-- The family cut to the new intervals, with the values of the given one. -/
def regrid : StructuredFamily (fieldStructure D) m k' a :=
  have hmem : ∀ p ∈ (regridFamily h).total, (p.1, c p.2) ∈ σ.family.total := fun _ hp ↦
    ((mem_total_regridFamily_iff h).1 hp).2
  let φ : TangentField D σ.family.total := σ.str
  let ψ : TangentField D (regridFamily h).total :=
    { value := fun p ↦ φ.value ⟨_, hmem p.1 p.2⟩
      continuous_value := φ.continuous_value.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (c.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      isAdmissible := fun p ↦ by
        rw [verticalTangent_eq_of_eventually (M := σ.family.total) (c := c)]
        · exact φ.isAdmissible ⟨_, hmem p.1 p.2⟩
        · filter_upwards [(J.isOpen_box.preimage continuous_timeParam).eventually_mem
            ((mem_total_regridFamily_iff h).1 p.2).1] with q hq
          exact (mem_total_regridFamily_iff h).trans (and_iff_right hq) }
  ⟨regridFamily h, ψ⟩

/-- The cut family is a piece of the given one. -/
theorem isPiece_regrid : Stage.IsPiece 0 σ (regrid h) c where
  mem_total _ hp := ((mem_total_regridFamily_iff h).1 hp).2
  eventually p hp := by
    filter_upwards [(J.isOpen_box.preimage continuous_timeParam).eventually_mem
      ((mem_total_regridFamily_iff h).1 hp).1] with q hq hq'
    exact (mem_total_regridFamily_iff h).2 ⟨hq, hq'⟩
  value_eq _ _ := rfl
  pullback _ hj := absurd hj (Nat.not_lt_zero _)
  span := h.span

/-- Reindexing the parameters of a cut family cuts along the composite. -/
theorem regrid_reindex (f : e ⟶ a)
    (h' : IsRegridding σ (c.comp (Canon.TopologicalSimplex.map f))
      (J.reindex (fun _ ↦ OrderHom.id) f)) :
    (regrid h).reindex some (fun _ ↦ OrderHom.id) f = regrid h' := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun _ _ _ ↦ rfl
  constructor
  · rintro ⟨hbox, β', hβ, -, hp⟩
    exact ⟨hbox, Option.some_injective _ hβ ▸ hp⟩
  · exact fun hp ↦ ⟨hp.1, β, rfl,
      J.mapsTo_box_reindex (fun _ ↦ OrderHom.id) f (x := timeParam p) hp.1, hp.2⟩

omit h in
/-- A family cut to its own intervals is itself. -/
theorem regrid_self (h : IsRegridding σ (ContinuousMap.id _) σ.family.intervals) :
    regrid h = σ :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun _ ↦
    ⟨fun hp ↦ hp.2, fun hp ↦ ⟨(σ.family.isBordismFamily β).mem_box _ hp, hp⟩⟩)) fun _ _ _ ↦ rfl

end CobordismLow.Sites

namespace CobordismLow.Sites

variable {d : Local.Index 2} {K : SSet.{0}} (τ : K ⟶ (fieldBord labelType).obj d)
  (G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len)

/-- The simplex of a family under a simplex. -/
abbrev familyOf {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    StructuredFamily (fieldStructure labelType) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  τ.app L x

/-- Moving intervals regular along a simplex give regriddings along all maps of parameters. -/
theorem isRegridding_of_movingGrid {L : SimplexCategoryᵒᵖ} {x : K.obj L}
    (hspan : ∀ q r, ((familyOf τ x).family.intervals r).lo 0 q.1 ≤ (G x).lo r 0 q ∧
      (G x).hi r (Fin.last _) q ≤ ((familyOf τ x).family.intervals r).hi (Fin.last _) q.1)
    (hreg : ∀ q (z : Ambient 2), (z, q.1) ∈ (familyOf τ x).family.total → z.2 ∈ (G x).span q →
      ∀ r j, z.2 r ∈ Icc ((G x).lo r j q) ((G x).hi r j q) →
        SurjectsOntoTimesFrom (verticalTangent (familyOf τ x).family.total (z, q.1)) r)
    {b : SimplexCategory}
    (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    IsRegridding (familyOf τ x) ((ContinuousMap.fst).comp w) ((G x).grid w) where
  span i s := hspan (w s) i
  regular p hbox hp i j hij := hreg (w p.2) p.1 hp ((MovingGrid.mem_box_grid _ _).1 hbox) i j hij

/-- **Moving the intervals.** Intervals moving over each simplex times the interval, agreeing on
faces, inside the spans and regular, deform the bordisms naturally in the simplices. -/
def Sweep.ofGrid
    (hG : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), G (K.map f x) =
      (G x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id unitInterval)))
    (hspan : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) q r,
      ((familyOf τ x).family.intervals r).lo 0 q.1 ≤ (G x).lo r 0 q ∧
      (G x).hi r (Fin.last _) q ≤ ((familyOf τ x).family.intervals r).hi (Fin.last _) q.1)
    (hreg : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) q (z : Ambient 2),
      (z, q.1) ∈ (familyOf τ x).family.total → z.2 ∈ (G x).span q →
      ∀ r j, z.2 r ∈ Icc ((G x).lo r j q) ((G x).hi r j q) →
        SurjectsOntoTimesFrom (verticalTangent (familyOf τ x).family.total (z, q.1)) r) :
    Sweep K ((fieldBord labelType).obj d) where
  value _ x b w := regrid (isRegridding_of_movingGrid τ G (hspan x) (hreg x) (b := ⦋b⦌) w)
  map_value _ x b c α w := regrid_reindex (a := ⦋b⦌) (e := ⦋c⦌) _ α _
  value_map L L' f x b w := by
    have hτ : familyOf τ (K.map f x) =
        (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
      NatTrans.naturality_apply τ f x
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
      fun p hp hp' ↦ ?_
    · show (G (K.map f x)).grid w = _
      rw [hG f x]
      rfl
    · show (timeParam p ∈ ((G (K.map f x)).grid w).box ∧
          (p.1, (w p.2).1) ∈ (familyOf τ (K.map f x)).family.part β) ↔ _
      rw [hG f x, hτ]
      refine and_congr Iff.rfl ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨-, β', hβ, hp⟩ := hp
        exact Option.some_injective _ hβ ▸ hp
      · exact ⟨((familyOf τ x).family.isBordismFamily β).mem_box _ hp, β, rfl, hp⟩
    · have h₁ := ((mem_total_regridFamily_iff (isRegridding_of_movingGrid τ G (hspan (K.map f x))
        (hreg (K.map f x)) (b := ⦋b⦌) w)).1 hp).2
      exact (StructuredFamily.value_congr hτ h₁ (hτ ▸ h₁)).trans rfl

end CobordismLow.Sites
