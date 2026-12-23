/-
The interval and the circle obtained by gluing its ends.
-/
import Canon.BlobComplex.Manifold
import Canon.Lemmas.TopManifold.CircleCycle

/-!
# The circle as a glued interval

The interval, the circle, the point and the gluing of the ends of the interval.
-/

noncomputable section

open Set Topology

namespace BlobComplex.ManifoldSanity

/-- The unit interval. -/
def interval : Manifold 1 where
  carrier := unitInterval
  isTopologicalManifold := TopManifold.isTopologicalManifold_unitInterval

/-- The circle `ℝ/ℤ`. -/
def circle : Manifold 1 where
  carrier := UnitAddCircle
  isTopologicalManifold :=
    TopManifold.isTopologicalManifold_circle.of_homeomorph (AddCircle.homeomorphCircle one_ne_zero).symm

/-- A point. -/
def point : Manifold 0 where
  carrier := PUnit
  isTopologicalManifold := TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- An end of the interval, as a map from the point. -/
def endPoint (t : unitInterval) (ht : t = 0 ∨ t = 1) : C(point, interval.boundary) :=
  ⟨fun _ => ⟨t, show t ∈ TopManifold.boundary 1 unitInterval by
    rw [TopManifold.boundary_unitInterval]; simpa using ht⟩, continuous_const⟩

/-- Gluing the ends of the interval gives the circle. -/
def closeUp : Gluing interval circle where
  seam := point
  fst := endPoint 0 (Or.inl rfl)
  snd := endPoint 1 (Or.inr rfl)
  fst_injective := Function.injective_of_subsingleton (α := PUnit) _
  snd_injective := Function.injective_of_subsingleton (α := PUnit) _
  disjoint_range := Set.disjoint_left.2 fun x ⟨_, hp⟩ ⟨_, hq⟩ => by
    have h := congrArg Subtype.val (hp.trans hq.symm)
    exact zero_ne_one (α := ℝ) (congrArg (Subtype.val : unitInterval → ℝ) h)
  proj := ⟨fun t : unitInterval => ((t : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩
  proj_surjective x := by
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : UnitAddCircle) = x :=
      ⟨AddCircle.equivIco 1 0 x, (AddCircle.equivIco 1 0 x).2, AddCircle.coe_equivIco⟩
    exact ⟨⟨t, ht.1, by linarith [ht.2]⟩, rfl⟩
  proj_eq_iff (x y : unitInterval) := by
    show ((x : ℝ) : UnitAddCircle) = ((y : ℝ) : UnitAddCircle) ↔ x = y ∨ ∃ _ : PUnit,
      (x = (0 : unitInterval) ∧ y = (1 : unitInterval)) ∨
        (x = (1 : unitInterval) ∧ y = (0 : unitInterval))
    constructor
    · intro h
      rcases x.2.2.lt_or_eq with hx | hx <;> rcases y.2.2.lt_or_eq with hy | hy
      · exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
          ⟨x.2.1, by simpa using hx⟩ ⟨y.2.1, by simpa using hy⟩).1 h))
      · refine Or.inr ⟨⟨⟩, Or.inl ⟨Subtype.ext ?_, Subtype.ext hy⟩⟩
        rw [hy, AddCircle.coe_period, ← QuotientAddGroup.mk_zero] at h
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
          ⟨x.2.1, by simpa using hx⟩ ⟨le_rfl, by norm_num⟩).1 h
      · refine Or.inr ⟨⟨⟩, Or.inr ⟨Subtype.ext hx, Subtype.ext ?_⟩⟩
        rw [hx, AddCircle.coe_period, ← QuotientAddGroup.mk_zero] at h
        exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
          ⟨le_rfl, by norm_num⟩ ⟨y.2.1, by simpa using hy⟩).1 h).symm
      · exact Or.inl (Subtype.ext (hx.trans hy.symm))
    · rintro (rfl | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact (AddCircle.coe_period 1).symm
      · exact AddCircle.coe_period 1

/-- Two points. -/
def twoPoints : Manifold 0 where
  carrier := Bool
  isTopologicalManifold := TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- Two copies of the interval `[0, 2]`. -/
def doubledTwo : Manifold 1 where
  carrier := Bool × Icc (0 : ℝ) 2
  isTopologicalManifold := twoPoints.prodInterval.isTopologicalManifold.of_homeomorph
    ((Homeomorph.refl Bool).prodCongr (iccHomeoI (0 : ℝ) 2 two_pos).symm)

theorem mem_boundary_twoPoints {b : Bool} {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    ((b, t) : twoPoints.prodInterval) ∈ TopManifold.boundary 1 twoPoints.prodInterval := by
  have he : IsOpenEmbedding (fun t : unitInterval => ((b, t) : Bool × unitInterval)) :=
    ⟨Topology.IsEmbedding.of_leftInverse (fun _ => rfl) continuous_snd (by fun_prop), by
      rw [show range (fun t : unitInterval => (b, t)) = Prod.fst ⁻¹' {b} by
        ext ⟨y, s⟩; simp [eq_comm]]
      exact (isOpen_discrete _).preimage continuous_fst⟩
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding he t).2
    (by rw [TopManifold.boundary_unitInterval]; simpa using ht)

/-- The upper ends of two intervals. -/
def upperEnd : C(twoPoints, twoPoints.prodInterval.boundary) :=
  ⟨fun b => ⟨(b, 1), mem_boundary_twoPoints (Or.inr rfl)⟩, continuous_of_discreteTopology (α := Bool)⟩

/-- The upper ends of two intervals with their collars. -/
def attachTwo : Gluing (twoPoints.prodInterval.sum twoPoints.prodInterval) doubledTwo where
  seam := twoPoints
  fst := ⟨fun b => ⟨Sum.inl (b, (1 : unitInterval)),
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl _).2
      (mem_boundary_twoPoints (Or.inr rfl))⟩, continuous_of_discreteTopology (α := Bool)⟩
  snd := ⟨fun b => ⟨Sum.inr (b, (0 : unitInterval)),
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr _).2
      (mem_boundary_twoPoints (Or.inl rfl))⟩, continuous_of_discreteTopology (α := Bool)⟩
  fst_injective a b h := (Prod.ext_iff.1 (Sum.inl.inj (congrArg Subtype.val h))).1
  snd_injective a b h := (Prod.ext_iff.1 (Sum.inr.inj (congrArg Subtype.val h))).1
  disjoint_range := Set.disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Sum.elim
      (fun q : Bool × unitInterval => ((q.1, ⟨q.2, q.2.2.1, by linarith [q.2.2.2]⟩) : Bool × Icc (0 : ℝ) 2))
      fun q : Bool × unitInterval => (q.1, ⟨1 + q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
    continuous_sumElim.2 ⟨by fun_prop, by fun_prop⟩⟩
  proj_surjective x := by
    obtain ⟨b, x, hx⟩ := x
    rcases le_total x 1 with h | h
    · exact ⟨Sum.inl (b, ⟨x, hx.1, h⟩), rfl⟩
    · exact ⟨Sum.inr (b, ⟨x - 1, by linarith, by linarith [hx.2]⟩),
        Prod.ext rfl (Subtype.ext (by show 1 + (x - 1) = x; ring))⟩
  proj_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨hb, h⟩ := Prod.ext_iff.1 h
      have h := congrArg Subtype.val h
      rcases x with ⟨a, (x : unitInterval)⟩ | ⟨a, (x : unitInterval)⟩ <;>
        rcases y with ⟨b, (y : unitInterval)⟩ | ⟨b, (y : unitInterval)⟩ <;>
        obtain rfl : a = b := hb
      · exact Or.inl (congrArg Sum.inl (Prod.ext rfl (Subtype.ext h)))
      · change (x : ℝ) = 1 + y at h
        refine Or.inr ⟨a, Or.inl ⟨congrArg Sum.inl (Prod.ext rfl (Subtype.ext ?_)),
          congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))⟩⟩
        · show (x : ℝ) = 1; linarith [x.2.2, y.2.1]
        · show (y : ℝ) = 0; linarith [x.2.2, y.2.1]
      · change 1 + (x : ℝ) = y at h
        refine Or.inr ⟨a, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)),
          congrArg Sum.inl (Prod.ext rfl (Subtype.ext ?_))⟩⟩
        · show (x : ℝ) = 0; linarith [y.2.2, x.2.1]
        · show (y : ℝ) = 1; linarith [y.2.2, x.2.1]
      · change 1 + (x : ℝ) = 1 + y at h
        exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Subtype.ext (add_left_cancel h))))
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact Prod.ext rfl (Subtype.ext (add_zero 1).symm)
      · exact Prod.ext rfl (Subtype.ext (add_zero 1))

end BlobComplex.ManifoldSanity

end
