/-
Two intervals glued at one end, with and without a collar between them.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# Two intervals glued at an end

The end `1` of the interval is a codimension zero part of its boundary, with rest the end `0`.
Two intervals glue along it to `[0, 2]`, and with a collar between them to `[0, 3]`.

* `ChainFactorization.IntervalCollar.endPart`: the end `1` as a part of the boundary.
* `ChainFactorization.IntervalCollar.glued`: the interval `[0, 2]`.
* `ChainFactorization.IntervalCollar.collared`: the interval `[0, 3]`.
-/

open Set Topology

noncomputable section

namespace ChainFactorization.IntervalCollar

open BlobComplex ManifoldSanity

/-- The boundary points of the unit interval are its ends. -/
theorem mem_boundarySet_interval (x : unitInterval) :
    (x : interval) ∈ interval.boundarySet ↔ x = 0 ∨ x = 1 := by
  refine (Set.ext_iff.1 TopManifold.boundary_unitInterval x).trans ?_
  simp

/-- The end `1` of the interval, with rest the end `0`. -/
def endPart : BoundaryPart interval point where
  incl := ⟨fun _ => ⟨(1 : unitInterval), (mem_boundarySet_interval 1).2 (Or.inr rfl)⟩,
    continuous_const⟩
  incl_injective := Function.injective_of_subsingleton (α := PUnit) _
  rest := point
  restIncl := ⟨fun _ => ⟨(0 : unitInterval), (mem_boundarySet_interval 0).2 (Or.inl rfl)⟩,
    continuous_const⟩
  restIncl_injective := Function.injective_of_subsingleton (α := PUnit) _
  mem_range_or := fun ⟨x, hx⟩ => by
    rcases (mem_boundarySet_interval x).1 hx with rfl | rfl
    exacts [Or.inr ⟨PUnit.unit, rfl⟩, Or.inl ⟨PUnit.unit, rfl⟩]
  incl_mem_range_restIncl_iff _ := iff_of_false
    (fun ⟨_, h⟩ => zero_ne_one (α := unitInterval)
      (congrArg (fun z : interval.boundary => z.1) h)) (fun h => h)
  restIncl_mem_range_incl_iff _ := iff_of_false
    (fun ⟨_, h⟩ => one_ne_zero (α := unitInterval)
      (congrArg (fun z : interval.boundary => z.1) h)) (fun h => h)

/-- The interval `[0, 2]`. -/
def doubled : Manifold 1 where
  carrier := Icc (0 : ℝ) 2
  isTopologicalManifold := Manifold.isTopologicalManifold_Icc two_pos

/-- `x ↦ x` and `x ↦ 2 - x` glue two intervals to `[0, 2]`. -/
def glued : endPart.GluedAlong endPart where
  total := doubled
  gluing :=
  { seam := point
    fst := ⟨fun _ => ⟨Sum.inl (1 : unitInterval),
      (Manifold.inl_mem_boundarySet (X := interval) (Y := interval) _).2
        ((mem_boundarySet_interval 1).2 (Or.inr rfl))⟩, continuous_const⟩
    snd := ⟨fun _ => ⟨Sum.inr (1 : unitInterval),
      (Manifold.inr_mem_boundarySet (X := interval) (Y := interval) _).2
        ((mem_boundarySet_interval 1).2 (Or.inr rfl))⟩, continuous_const⟩
    fst_injective := Function.injective_of_subsingleton (α := PUnit) _
    snd_injective := Function.injective_of_subsingleton (α := PUnit) _
    disjoint_range := disjoint_left.2 fun _ hp hq => by
      obtain ⟨_, rfl⟩ := hp
      obtain ⟨_, h⟩ := hq
      exact Sum.inr_ne_inl (congrArg Subtype.val h)
    proj := ⟨Sum.elim (fun x : unitInterval => (⟨x, x.2.1, by linarith [x.2.2]⟩ : Icc (0 : ℝ) 2))
        fun y : unitInterval => ⟨2 - y, by linarith [y.2.2], by linarith [y.2.1]⟩,
      continuous_sumElim.2 ⟨by fun_prop, by fun_prop⟩⟩
    proj_surjective := fun ⟨w, hw⟩ => (le_total w 1).elim
      (fun h => ⟨Sum.inl (⟨w, hw.1, h⟩ : unitInterval), rfl⟩)
      fun h => ⟨Sum.inr (⟨2 - w, by linarith [hw.2], by linarith⟩ : unitInterval),
        Subtype.ext (sub_sub_cancel 2 w)⟩
    proj_eq_iff := fun x y => by
      constructor
      · intro h
        have h := congrArg Subtype.val h
        rcases x with (x : unitInterval) | (x : unitInterval) <;>
          rcases y with (y : unitInterval) | (y : unitInterval)
        · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
        · change (x : ℝ) = 2 - y at h
          refine Or.inr ⟨PUnit.unit, Or.inl ⟨congrArg Sum.inl (Subtype.ext ?_),
            congrArg Sum.inr (Subtype.ext ?_)⟩⟩
          · show (x : ℝ) = 1; linarith [x.2.2, y.2.2]
          · show (y : ℝ) = 1; linarith [x.2.2, y.2.2]
        · change 2 - (x : ℝ) = y at h
          refine Or.inr ⟨PUnit.unit, Or.inr ⟨congrArg Sum.inr (Subtype.ext ?_),
            congrArg Sum.inl (Subtype.ext ?_)⟩⟩
          · show (x : ℝ) = 1; linarith [x.2.2, y.2.2]
          · show (y : ℝ) = 1; linarith [x.2.2, y.2.2]
        · exact Or.inl (congrArg Sum.inr (Subtype.ext (sub_right_injective h)))
      · rintro (rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · rfl
        · exact Subtype.ext (by show (1 : ℝ) = 2 - 1; norm_num)
        · exact Subtype.ext (by show (2 : ℝ) - 1 = 1; norm_num) }
  seamEquiv := Homeomorph.refl _
  fst_eq _ := rfl
  snd_eq _ := rfl

/-- The interval `[0, 3]`. -/
def tripled : Manifold 1 where
  carrier := Icc (0 : ℝ) 3
  isTopologicalManifold := Manifold.isTopologicalManifold_Icc (by norm_num)

/-- `[0, 1]`, the collar `[1, 2]` and the interval `[2, 3]` read backwards. -/
def collared : CollaredGluing endPart endPart where
  total := tripled
  left := ⟨fun x : unitInterval => (⟨x, x.2.1, by linarith [x.2.2]⟩ : Icc (0 : ℝ) 3), by fun_prop⟩
  collar := ⟨fun q : point × Icc (0 : ℝ) 1 =>
    (⟨1 + q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩ : Icc (0 : ℝ) 3), by fun_prop⟩
  right := ⟨fun x : unitInterval =>
    (⟨3 - x, by linarith [x.2.2], by linarith [x.2.1]⟩ : Icc (0 : ℝ) 3), by fun_prop⟩
  left_injective := fun (x : unitInterval) (y : unitInterval) h =>
    Subtype.ext (congrArg (fun z : Icc (0 : ℝ) 3 => (z : ℝ)) h)
  collar_injective := fun (⟨⟨⟩, u⟩ : point × Icc (0 : ℝ) 1) ⟨⟨⟩, v⟩ h =>
    Prod.ext rfl (Subtype.ext (add_left_cancel (congrArg (fun z : Icc (0 : ℝ) 3 => (z : ℝ)) h)))
  right_injective := fun (x : unitInterval) (y : unitInterval) h =>
    Subtype.ext (sub_right_injective (congrArg (fun z : Icc (0 : ℝ) 3 => (z : ℝ)) h))
  mem_range_or := fun ⟨w, hw⟩ => by
    rcases le_total w 1 with h | h
    · exact Or.inl ⟨(⟨w, hw.1, h⟩ : unitInterval), rfl⟩
    rcases le_total w 2 with h' | h'
    · exact Or.inr (Or.inl ⟨(PUnit.unit, ⟨w - 1, by linarith, by linarith⟩),
        Subtype.ext (add_sub_cancel 1 w)⟩)
    · exact Or.inr (Or.inr ⟨(⟨3 - w, by linarith [hw.2], by linarith⟩ : unitInterval),
        Subtype.ext (sub_sub_cancel 3 w)⟩)
  left_eq_collar_iff := fun (m : unitInterval) (⟨⟨⟩, u⟩ : point × Icc (0 : ℝ) 1) => by
    constructor
    · intro h
      have h : (m : ℝ) = 1 + u := congrArg Subtype.val h
      refine ⟨Subtype.ext ?_, ?_⟩
      · show (1 : ℝ) = m; linarith [m.2.2, u.2.1]
      · linarith [m.2.2, u.2.1]
    · rintro ⟨rfl, hu⟩
      exact Subtype.ext (by show (1 : ℝ) = 1 + u; linarith)
  right_eq_collar_iff := fun (m : unitInterval) (⟨⟨⟩, u⟩ : point × Icc (0 : ℝ) 1) => by
    constructor
    · intro h
      have h : 3 - (m : ℝ) = 1 + u := congrArg Subtype.val h
      refine ⟨Subtype.ext ?_, ?_⟩
      · show (1 : ℝ) = m; linarith [m.2.2, u.2.2]
      · linarith [m.2.2, u.2.2]
    · rintro ⟨rfl, hu⟩
      exact Subtype.ext (by show (3 : ℝ) - 1 = 1 + u; linarith)
  left_ne_right := fun (m : unitInterval) (m' : unitInterval) h => by
    have h : (m : ℝ) = 3 - m' := congrArg Subtype.val h
    linarith [m.2.2, m'.2.2]
  boundarySet_eq := by
    refine Set.ext fun (x : Icc (0 : ℝ) 3) => ?_
    refine (Set.ext_iff.1 (Manifold.boundary_Icc (show (0 : ℝ) < 3 by norm_num)) x).trans ?_
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl ⟨PUnit.unit, Subtype.ext h.symm⟩)
      · exact Or.inl (Or.inr ⟨PUnit.unit, Subtype.ext ((sub_zero 3).trans h.symm)⟩)
    · rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨q, hq, -⟩)
      · exact Or.inl rfl
      · exact Or.inr (sub_zero 3)
      · exact hq.elim

end ChainFactorization.IntervalCollar

end
