import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Cells
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Mathlib.Topology.Homotopy.Equiv

/-!
# The space of cells of a forest and its deformations

A point of the space of cells is an assignment of maps with a tuple of boxes inside a tuple that
it carries.  Pushed into the frames of the roots, such a tuple lies inside a flag, so its hull is a
point of the space of flags; this gives homotopy equivalences of the space of cells with the space
of flags, at the identities, and with the assignments that carry the tuple of cubes.

## Main definitions

* `FactorizationHomology.BoxForest.cellSpace`, with `BoxForest.ofSpace` and `BoxForest.ofCarrier`.

## Main results

* `FactorizationHomology.BoxForest.exists_homotopyEquiv_ofSpace`
-/

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {ι : Type}

namespace BoxMap

/-- The ends of a box shrunk about its centre by a factor. -/
def shrinkEnds (c : ℝ) (e : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => (e.1 i + e.2 i) / 2 - c * ((e.2 i - e.1 i) / 2),
    fun i => (e.1 i + e.2 i) / 2 + c * ((e.2 i - e.1 i) / 2))

@[simp] theorem shrinkEnds_one (e : (Fin n → ℝ) × (Fin n → ℝ)) : shrinkEnds 1 e = e := by
  ext i <;> simp [shrinkEnds] <;> ring

theorem onEnds_shrinkEnds (g : BoxMap n) (c : ℝ) (e : (Fin n → ℝ) × (Fin n → ℝ)) :
    g.onEnds (shrinkEnds c e) = shrinkEnds c (g.onEnds e) := by
  ext i <;> simp [onEnds, shrinkEnds, toFun] <;> ring

theorem continuous_shrinkEnds :
    Continuous fun p : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => shrinkEnds p.1 p.2 := by
  have hl : ∀ i : Fin n, Continuous fun p : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => p.2.1 i :=
    fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hh : ∀ i : Fin n, Continuous fun p : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => p.2.2 i :=
    fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact (((hl i).add (hh i)).div_const 2).sub (continuous_fst.mul (((hh i).sub (hl i)).div_const 2))
  · exact (((hl i).add (hh i)).div_const 2).add (continuous_fst.mul (((hh i).sub (hl i)).div_const 2))

variable (n) in
/-- The ends of the cube. -/
def cubeEnds : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((cube n).lo, (cube n).hi)

theorem ofEndsMap_onEnds_cubeEnds (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    (ofEndsMap l h hlh).onEnds (cubeEnds n) = (l, h) := by
  ext i <;> simp [ofEndsMap, onEnds, toFun, cubeEnds, lo_cube, hi_cube] <;> ring

theorem ofEndsMap_onEnds (g : BoxMap n) (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i)
    (hlh' : ∀ i, g.toFun l i < g.toFun h i) :
    ofEndsMap (g.toFun l) (g.toFun h) hlh' = g * ofEndsMap l h hlh := by
  ext i <;> simp [ofEndsMap, toFun] <;> ring

theorem onEnds_injective (g : BoxMap n) : Function.Injective g.onEnds := fun _ _ h =>
  Prod.ext (g.toFun_injective (congrArg Prod.fst h)) (g.toFun_injective (congrArg Prod.snd h))

theorem mem_closedSet_onEnds (g : BoxMap n) {e : (Fin n → ℝ) × (Fin n → ℝ)} {x : Fin n → ℝ} :
    g.toFun x ∈ RnBox.closedSet (g.onEnds e) ↔ x ∈ RnBox.closedSet e := by
  simp [RnBox.closedSet, onEnds, Pi.le_def, toFun_le_iff]

theorem disjoint_closedSet_onEnds (g : BoxMap n) {e e' : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : Disjoint (RnBox.closedSet e) (RnBox.closedSet e')) :
    Disjoint (RnBox.closedSet (g.onEnds e)) (RnBox.closedSet (g.onEnds e')) := by
  refine Set.disjoint_left.2 fun y hy hy' => ?_
  have e₀ : g.toFun (g⁻¹.toFun y) = y := by rw [← toFun_mul, mul_inv_cancel, toFun_one]
  rw [← e₀, mem_closedSet_onEnds] at hy hy'
  exact Set.disjoint_left.1 h hy hy'

end BoxMap

namespace BoxForest

variable (T : BoxForest ι)

/-- The ends of boxes strictly inside a tuple. -/
def inside (z : Tuples n ι) : Set (ι → (Fin n → ℝ) × (Fin n → ℝ)) :=
  {e | ∀ a i, (z a).lo i < (e a).1 i ∧ (e a).1 i < (e a).2 i ∧ (e a).2 i < (z a).hi i}

/-- The pairs of an assignment and the ends of a tuple inside a tuple that it carries. -/
def cellSet : Set (maps n ι × (ι → (Fin n → ℝ) × (Fin n → ℝ))) :=
  {p | ∃ z : Tuples n ι, T.Carries z p.1 ∧ p.2 ∈ inside z}

variable (n) in
/-- The space of cells. -/
abbrev cellSpace : TopCat.{0} :=
  TopCat.of (T.cellSet (n := n))

theorem lt_of_inside {z : Tuples n ι} {e : ι → (Fin n → ℝ) × (Fin n → ℝ)} (he : e ∈ inside z)
    (a : ι) (i : Fin n) : (e a).1 i < (e a).2 i :=
  (he a i).2.1

/-- A carried tuple, pushed into the frames of the roots, is a flag. -/
theorem isFlag_toRoot {z : Tuples n ι} {A : ι → BoxMap n} (h : T.Carries z A) :
    (T.freeShape n).IsFlag fun a => (T.toRoot A a).onBox (z a) := by
  refine ⟨fun a b hab => ?_, fun a a' hs hne => ?_, fun _ => subset_univ _⟩
  · rw [T.toRoot_eq_mul _ hab, BoxMap.onBox_mul, BoxMap.onBox_le_iff]
    exact h.le a b hab
  · obtain ⟨b, hb, hb'⟩ := hs
    rw [T.toRoot_eq_mul _ hb, T.toRoot_eq_mul _ hb', BoxMap.onBox_mul, BoxMap.onBox_mul,
      BoxMap.disjoint_onBox_iff]
    exact h.disjoint a a' ⟨b, hb, hb'⟩ hne

/-- A flag, pulled back into the frames of its indices, is carried. -/
theorem carries_toRoot_inv {y : Tuples n ι} (hy : (T.freeShape n).IsFlag y)
    (A : ι → BoxMap n) : T.Carries (fun a => (T.toRoot A a)⁻¹.onBox (y a)) A := by
  have key : ∀ {a b}, T.parent a = some b →
      (A a).onBox ((T.toRoot A a)⁻¹.onBox (y a)) = (T.toRoot A b)⁻¹.onBox (y a) :=
    fun {a b} hab => by
      rw [← BoxMap.onBox_mul, T.toRoot_eq_mul _ hab, mul_inv_rev, ← mul_assoc, mul_inv_cancel,
        one_mul]
  refine ⟨fun a b hab => ?_, fun a a' hs hne => ?_⟩
  · rw [key hab, BoxMap.onBox_le_iff]
    exact hy.le a b hab
  · obtain ⟨b, hb, hb'⟩ := hs
    rw [key hb, key hb', BoxMap.disjoint_onBox_iff]
    exact hy.disjoint a a' ⟨b, hb, hb'⟩ hne

theorem inside_onBox {z : Tuples n ι} {e : ι → (Fin n → ℝ) × (Fin n → ℝ)} (he : e ∈ inside z)
    (g : ι → BoxMap n) :
    (fun a => (g a).onEnds (e a)) ∈ inside (n := n) (ι := ι) fun a => (g a).onBox (z a) :=
  fun a i => by simpa [BoxMap.onEnds, BoxMap.toFun_lt_iff] using he a i

theorem mem_cellSet_one [Finite ι] (e : (T.freeShape n).top) :
    ((1 : ι → BoxMap n), e.1) ∈ T.cellSet (n := n) := by
  obtain ⟨z, hz⟩ := (T.freeShape n).exists_mem_member (fun _ => isOpen_univ) e
  exact ⟨z.1, (T.carries_one_iff _).2 z.2, fun a i => ⟨(hz a i).1, e.2.1 a i, (hz a i).2⟩⟩

/-- The identities with a point of the space of flags are a point of the space of cells. -/
def ofSpace [Finite ι] : C((T.freeShape n).top, T.cellSpace n) :=
  ⟨fun e => ⟨((1 : ι → BoxMap n), e.1), T.mem_cellSet_one e⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- The ends of a tuple in a point of the space of cells, in the frames of the roots. -/
def rootEnds (p : T.cellSpace n) : ι → (Fin n → ℝ) × (Fin n → ℝ) :=
  fun a => (T.toRoot p.1.1 a).onEnds (p.1.2 a)

theorem exists_flag_rootEnds (p : T.cellSpace n) :
    ∃ y : (T.freeShape n).Flag, T.rootEnds p ∈ inside y.1 := by
  obtain ⟨z, hz, he⟩ := p.2
  exact ⟨⟨_, T.isFlag_toRoot hz⟩, inside_onBox he _⟩

theorem continuous_rootEnds : Continuous (T.rootEnds (n := n)) :=
  continuous_pi fun a => BoxMap.continuous_onEnds.comp
    (((T.continuous_toRoot a).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)))

variable [Fintype ι]

/-- A nested tuple of ends inside a flag is a point of the space of flags. -/
theorem hull_mem_space (y : (T.freeShape n).Flag) {e : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (he : e ∈ inside y.1) : T.hull e ∈ (T.freeShape n).space := by
  have hs := T.hull_strict (U := fun _ => univ) y
    (q := e) fun a i => ⟨(he a i).1, (he a i).2.2⟩
  refine ⟨fun a i => (T.fst_hull_le e .refl i).trans_lt
      ((he a i).2.1.trans_le (T.le_snd_hull e .refl i)),
    fun a b hab i => ⟨(T.hull_nested e hab).1 i, (T.hull_nested e hab).2 i⟩,
    fun a a' hsib hne => ?_, fun _ => subset_univ _⟩
  refine (y.2.disjoint a a' hsib hne).mono ?_ ?_ <;>
  · intro x hx
    exact RnBox.mem_set.2 fun i =>
      ⟨(hs _ i).1.trans_le (hx.1 i), (hx.2 i).trans_lt (hs _ i).2⟩

/-- The hull in the frames of the roots. -/
def toSpace : C(T.cellSpace n, (T.freeShape n).top) :=
  ⟨fun p => ⟨T.hull (T.rootEnds p), (T.exists_flag_rootEnds p).elim fun y hy =>
    T.hull_mem_space y hy⟩, (T.continuous_hull.comp T.continuous_rootEnds).subtype_mk _⟩

theorem toSpace_ofSpace (e : (T.freeShape n).top) : T.toSpace (T.ofSpace e) = e := by
  refine Subtype.ext ?_
  have h : T.rootEnds (T.ofSpace e) = e.1 := funext fun a => by
    simp [rootEnds, ofSpace, T.toRoot_one]
  show T.hull (T.rootEnds (T.ofSpace e)) = e.1
  rw [h]
  exact T.hull_of_nested fun a b hab => ⟨fun i => (e.2.2.1 a b hab i).1,
    fun i => (e.2.2.1 a b hab i).2⟩

/-- The assignments on the way from the identities. -/
def mapsPath (s : I) (A : ι → BoxMap n) : ι → BoxMap n :=
  fun a => BoxMap.lerp 1 (A a) s

/-- The ends on the way from the hull in the frames of the roots, in those frames. -/
def endsPath (s : I) (p : T.cellSpace n) (a : ι) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => (1 - (s : ℝ)) * (T.hull (T.rootEnds p) a).1 i + (s : ℝ) * (T.rootEnds p a).1 i,
    fun i => (1 - (s : ℝ)) * (T.hull (T.rootEnds p) a).2 i + (s : ℝ) * (T.rootEnds p a).2 i)

theorem exists_inside_endsPath (s : I) (p : T.cellSpace n) :
    ∃ y : (T.freeShape n).Flag, T.endsPath s p ∈ inside y.1 := by
  obtain ⟨y, hy⟩ := T.exists_flag_rootEnds p
  refine ⟨y, fun a i => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hy a i
  obtain ⟨k₁, k₃⟩ := T.hull_strict (U := fun _ => univ) y (q := T.rootEnds p)
    (fun a i => ⟨(hy a i).1, (hy a i).2.2⟩) a i
  have k₂ := (T.fst_hull_le (T.rootEnds p) .refl i).trans_lt
    (h₂.trans_le (T.le_snd_hull (T.rootEnds p) (Relation.ReflTransGen.refl (a := a)) i))
  have c₁ := convex_Ioi ((y.1 a).lo i) k₁ h₁ (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  have c₃ := convex_Iio ((y.1 a).hi i) k₃ h₃ (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  have c₂ := BoxMap.combination_pos (sub_pos.2 k₂) (sub_pos.2 h₂) s
  simp only [smul_eq_mul, mem_Ioi, mem_Iio] at c₁ c₃
  refine ⟨c₁, ?_, c₃⟩
  simp only [endsPath]
  linarith

/-- The deformation of the space of cells onto the space of flags. -/
def deform (x : I × T.cellSpace n) : T.cellSpace n :=
  ⟨(mapsPath x.1 x.2.1.1,
    fun a => (T.toRoot (mapsPath x.1 x.2.1.1) a)⁻¹.onEnds (T.endsPath x.1 x.2 a)), by
    obtain ⟨y, hy⟩ := T.exists_inside_endsPath x.1 x.2
    exact ⟨_, T.carries_toRoot_inv y.2 _, inside_onBox hy _⟩⟩

theorem continuous_deform : Continuous (T.deform (n := n)) := by
  have hA : Continuous fun x : I × T.cellSpace n => mapsPath x.1 x.2.1.1 :=
    continuous_pi fun a => BoxMap.continuous_lerp.comp (continuous_fst.prodMk
      (continuous_const.prodMk ((continuous_apply a).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))))
  refine (hA.prodMk (continuous_pi fun a => BoxMap.continuous_onEnds.comp
    ((BoxMap.continuous_inv.comp ((T.continuous_toRoot a).comp hA)).prodMk ?_))).subtype_mk _
  have hr : Continuous fun x : I × T.cellSpace n => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous fun x : I × T.cellSpace n => T.rootEnds x.2 a :=
    (continuous_apply a).comp (T.continuous_rootEnds.comp continuous_snd)
  have hh : Continuous fun x : I × T.cellSpace n => T.hull (T.rootEnds x.2) a :=
    (continuous_apply a).comp (T.continuous_hull.comp (T.continuous_rootEnds.comp continuous_snd))
  exact (continuous_pi fun i => ((continuous_const.sub hr).mul
      ((continuous_apply i).comp (continuous_fst.comp hh))).add
        (hr.mul ((continuous_apply i).comp (continuous_fst.comp hq)))).prodMk
    (continuous_pi fun i => ((continuous_const.sub hr).mul
      ((continuous_apply i).comp (continuous_snd.comp hh))).add
        (hr.mul ((continuous_apply i).comp (continuous_snd.comp hq))))

theorem deform_zero (p : T.cellSpace n) : T.deform (0, p) = T.ofSpace (T.toSpace p) := by
  have h : mapsPath (0 : I) p.1.1 = 1 := funext fun a => BoxMap.lerp_zero _ _
  refine Subtype.ext (Prod.ext h (funext fun a => ?_))
  show (T.toRoot (mapsPath (0 : I) p.1.1) a)⁻¹.onEnds _ = T.hull (T.rootEnds p) a
  rw [h, T.toRoot_one, inv_one, BoxMap.onEnds_one]
  ext i <;> simp [endsPath]

theorem deform_one (p : T.cellSpace n) : T.deform (1, p) = p := by
  have h : mapsPath (1 : I) p.1.1 = p.1.1 := funext fun a => BoxMap.lerp_one _ _
  refine Subtype.ext (Prod.ext h (funext fun a => ?_))
  show (T.toRoot (mapsPath (1 : I) p.1.1) a)⁻¹.onEnds _ = p.1.2 a
  rw [h, show T.endsPath 1 p a = T.rootEnds p a by ext i <;> simp [endsPath], rootEnds,
    ← BoxMap.onEnds_mul, inv_mul_cancel, BoxMap.onEnds_one]

variable (n) in
/-- The space of flags is a deformation retract of the space of cells. -/
theorem exists_homotopyEquiv_ofSpace :
    ∃ e : ContinuousMap.HomotopyEquiv (T.freeShape n).top (T.cellSpace n),
      e.toFun = T.ofSpace :=
  ⟨{ toFun := T.ofSpace
     invFun := T.toSpace
     left_inv := (ContinuousMap.ext T.toSpace_ofSpace :
       (T.toSpace (n := n)).comp T.ofSpace = ContinuousMap.id _) ▸ .refl _
     right_inv := ⟨{ toFun := T.deform
                     continuous_toFun := T.continuous_deform
                     map_zero_left := T.deform_zero
                     map_one_left := T.deform_one }⟩ }, rfl⟩

end BoxForest

end FactorizationHomology
