/-
The unit ball as the only colour of the little disks.
-/
import Canon.Lemmas.AlgebraicTopology.LittleDiskColimit
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# The unit ball as the only colour of the little disks

The little disks in the unit ball of a real inner product space are the morphisms of a topological
category with one object.  Its finite families, with little disks that do not overlap in any member,
are the category of operators of the little disks operad, and its operadic nerve is the ∞-operad of
little disks.

## Main definitions and results

* `Checks.CubesAndDisks.SingleDisk E`: the topological category with the ball as its only object.
* `Checks.CubesAndDisks.SingleDisk.disjoint_range_iff`: disjoint images are little disks that do not
  overlap.
* `Checks.CubesAndDisks.SingleDisk.ofConfig`: the configurations of little disks as operations, with
  `isEmbedding_ofConfig` and `mem_range_ofConfig_iff`.
-/

universe u

open CategoryTheory InfinityCat Metric Operad Topology

noncomputable section

namespace Checks.CubesAndDisks

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The little disk of a given radius about the origin. -/
@[simps]
def concentric (t : ℝ) (h₀ : 0 < t) (h₁ : t ≤ 1) (h : Subsingleton E → t = 1) : LittleDisk E where
  radius := t
  centre := 0
  radius_pos := h₀
  radius_add_norm_le := by rwa [norm_zero, add_zero]
  radius_eq_one := h

/-- The open unit ball of a real inner product space as the only object of a topological category: a
morphism is a little disk. -/
def SingleDisk (_E : Type u) : Type (u + 1) :=
  PUnit.{u + 2}

namespace SingleDisk

instance instCategory : Category.{u} (SingleDisk E) where
  Hom _ _ := LittleDisk E
  id _ := concentric 1 one_pos le_rfl fun _ => rfl
  comp d e := e.comp d
  id_comp d := LittleDisk.ext (mul_one _) (by simp [LittleDisk.comp])
  comp_id d := LittleDisk.ext (one_mul _) (by simp [LittleDisk.comp])
  assoc d e f := LittleDisk.ext (mul_assoc _ _ _).symm
    (by simp [LittleDisk.comp, mul_smul, smul_add, add_assoc])

instance instTopologicalSpaceHom (a b : SingleDisk E) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace (LittleDisk E))

/-- Composition of little disks is continuous. -/
theorem continuous_comp (a b c : SingleDisk E) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  LittleDisk.continuous_comp.comp continuous_swap

/-- A little disk moves the points of the open unit ball inside it. -/
theorem smul_add_mem_ball (d : LittleDisk E) {x : E} (hx : x ∈ ball (0 : E) 1) :
    d.radius • x + d.centre ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff] at hx ⊢
  refine (norm_add_le _ _).trans_lt (lt_of_lt_of_le ?_ d.radius_add_norm_le)
  rw [norm_smul, Real.norm_of_nonneg d.radius_pos.le]
  linarith [mul_lt_mul_of_pos_left hx d.radius_pos]

variable (E) in
/-- The points of the open unit ball, which a little disk moves. -/
def points : SingleDisk E ⥤ Type u where
  obj _ := ball (0 : E) 1
  map d := ↾fun x => ⟨LittleDisk.radius d • x.1 + LittleDisk.centre d, smul_add_mem_ball d x.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    change (1 : ℝ) • (x.1 : E) + (0 : E) = x.1
    rw [one_smul, add_zero]
  map_comp d e := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    change (LittleDisk.radius e * LittleDisk.radius d) • x.1 +
      (LittleDisk.radius e • LittleDisk.centre d + LittleDisk.centre e) =
        LittleDisk.radius e • (LittleDisk.radius d • x.1 + LittleDisk.centre d) +
          LittleDisk.centre e
    rw [smul_add, mul_smul, add_assoc]

/-- The image of the ball is the interior of the little disk. -/
theorem image_range_map {a b : SingleDisk E} (d : a ⟶ b) :
    (Subtype.val : ball (0 : E) 1 → E) '' Set.range ((points E).map d) =
      ball (LittleDisk.centre d) (LittleDisk.radius d) := by
  have hd := LittleDisk.radius_pos d
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx := mem_ball_zero_iff.1 x.2
    change _ ∈ ball _ _
    rw [mem_ball_iff_norm]
    change ‖LittleDisk.radius d • x.1 + LittleDisk.centre d - LittleDisk.centre d‖ < _
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd hx
  · intro hy
    rw [mem_ball_iff_norm] at hy
    refine ⟨_, ⟨⟨(LittleDisk.radius d)⁻¹ • (y - LittleDisk.centre d), ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
      exact (inv_mul_lt_one₀ hd).2 hy
    · change LittleDisk.radius d • (LittleDisk.radius d)⁻¹ • (y - LittleDisk.centre d) +
        LittleDisk.centre d = y
      rw [smul_inv_smul₀ hd.ne', sub_add_cancel]

/-- Two little disks have disjoint images of the open ball exactly if they do not overlap. -/
theorem disjoint_range_iff {a a' b : SingleDisk E} (d : a ⟶ b) (d' : a' ⟶ b) :
    Disjoint (Set.range ((points E).map d)) (Set.range ((points E).map d')) ↔
      LittleDisk.Apart d d' := by
  rw [LittleDisk.Apart, ← image_range_map, ← image_range_map]
  exact (Set.disjoint_image_iff Subtype.val_injective).symm

/-- The map of a little disk is injective. -/
theorem injective_map {a b : SingleDisk E} (d : a ⟶ b) :
    Function.Injective ((points E).map d) := fun x y h => by
  have h' : LittleDisk.radius d • x.1 + LittleDisk.centre d =
      LittleDisk.radius d • y.1 + LittleDisk.centre d := congrArg Subtype.val h
  exact Subtype.ext (smul_right_injective E (LittleDisk.radius_pos d).ne' (add_right_cancel h'))

/-- A configuration of `j` little disks as an operation from `j` copies of the ball to the ball. -/
def ofConfig {j : ℕ} (c : LittleDiskConfig E j) :
    OperadicNerve.Fam.copies (points E) continuous_comp j PUnit.unit ⟶
      OperadicNerve.Fam.copies (points E) continuous_comp 1 PUnit.unit :=
  OperadicNerve.Fam.Hom.ofCopies (fun _ => 0) c.1 (fun i => injective_map (a := PUnit.unit) (c.1 i))
    fun i i' h _ => (disjoint_range_iff (c.1 i) (c.1 i')).2 (c.2 h)

/-- The spaces of configurations of little disks are subspaces of the spaces of operations. -/
theorem isEmbedding_ofConfig {j : ℕ} : IsEmbedding (ofConfig (E := E) (j := j)) := by
  have h : ∀ _ : Fin j, IsEmbedding fun d : LittleDisk E =>
      (Sum.inr ⟨0, d⟩ : PUnit.{u + 1} ⊕ Σ _ : Fin 1, LittleDisk E) :=
    fun _ => IsEmbedding.inr.comp IsEmbedding.sigmaMk
  exact (IsEmbedding.subtypeVal.of_comp_iff).1 ((IsEmbedding.piMap h).comp IsEmbedding.subtypeVal)

/-- They consist of the operations that discard no member. -/
theorem mem_range_ofConfig_iff {j : ℕ} {F : OperadicNerve.Fam.copies (points E) continuous_comp j
    PUnit.unit ⟶ OperadicNerve.Fam.copies (points E) continuous_comp 1 PUnit.unit} :
    F ∈ Set.range ofConfig ↔ ∀ i, OperadicNerve.Fam.Hom.index F i ≠ none := by
  constructor
  · rintro ⟨c, rfl⟩ i
    exact Option.some_ne_none _
  · intro h
    have h' : ∀ i, ∃ d : LittleDisk E, F.1 i = Sum.inr ⟨0, d⟩ := fun i => by
      rcases hi : F.1 i with u | ⟨k, d⟩
      · refine (h i ?_).elim
        rw [OperadicNerve.Fam.Hom.index, hi]
        rfl
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        exact ⟨d, rfl⟩
    choose d hd using h'
    exact ⟨⟨d, fun i i' hne => (disjoint_range_iff (d i) (d i')).1
      (F.2.2 i i' 0 _ _ hne (hd i) (hd i'))⟩, Subtype.ext (funext fun i => (hd i).symm)⟩

end SingleDisk

end Checks.CubesAndDisks
