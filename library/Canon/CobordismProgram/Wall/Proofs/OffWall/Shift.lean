import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedField

/-!
# Moving bordisms to one side of the wall

The coordinates of `ℝ^∞` move by `x ↦ (1 - u) x + u (ε, x_0, x_1, …)`, a linear injection followed
by a translation at each time `u`.  At the end all points have first coordinate `ε`, and the points
on the side of `ε` stay there.  The times and their derivatives are kept.  So the bordisms on one
side include by a weak equivalence in all bordisms with a condition that these moves keep.

## Main definitions

* `CobordismProgram.OffWall.half ε`: the first coordinate has the sign of `ε`.
* `CobordismProgram.OffWall.shiftFamily ε u τ`: the moved family.

## Main results

* `CobordismProgram.OffWall.isWeakEquivalence_homOfLE_half`: one side is a deformation retract.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.OffWall

open CobordismLow

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} (D : FieldType n)

/-- The first coordinate has the sign of `ε`. -/
def half (ε : ℝ) : PointProperty D :=
  fun _ _ _ _ p ↦ 0 < ε * p.1.1.1 0

/-- Having a sign is a condition at the points. -/
theorem isPointProperty_half (ε : ℝ) : IsPointProperty (half D ε) where
  congr h := by simp only [half, h.fst_eq]
  isOpen _ := isOpen_lt continuous_const (continuous_const.mul (by fun_prop))

variable {D}

/-- Mixing with the preceding coordinate and translating the first one towards `ε`. -/
def shiftMove (ε : ℝ) (u : C(TopologicalSimplex a.len, I)) : AmbientMove n a.len where
  mix := u
  shift := ⟨fun s ↦ ε * u s, continuous_const.mul (continuous_subtype_val.comp u.continuous)⟩
  time _ q := q.1
  smooth_time _ := IsSmoothAlongFibres.of_contDiff (g := fun x : ℝ ↦ x) contDiff_id
  deriv_time_pos _ _ _ := by simp

/-- The move keeps every grid. -/
theorem mapsGrid_shiftMove (ε : ℝ) (u : C(TopologicalSimplex a.len, I))
    (J : IntervalGrid k a.len) : (shiftMove ε u).MapsGrid J J where
  lo_zero _ _ := rfl
  hi_last _ _ := rfl
  mem_Icc _ _ _ _ _ h := h

/-- The family moved towards the side of `ε`, with its field moved by the derivative. -/
def shiftFamily (ε : ℝ) (u : C(TopologicalSimplex a.len, I))
    (τ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  StructuredFamily.move τ (shiftMove ε u) τ.family.intervals (mapsGrid_shiftMove ε u _)

variable {ε : ℝ} {u : C(TopologicalSimplex a.len, I)}
  {τ : StructuredFamily (fieldStructure D) m k a}

/-- The point of a family under a point of the moved one, with the value there. -/
theorem exists_oldPoint (p : (shiftFamily ε u τ).family.total) :
    ∃ q : τ.family.total, p.1.2 = q.1.2 ∧ p.1.1.2 = q.1.1.2 ∧
      p.1.1.1 0 = (1 - (u q.1.2 : ℝ)) * q.1.1.1 0 + ε * u q.1.2 ∧
      Opens.value (shiftFamily ε u τ) p =
        D.map ((shiftMove ε u).tangentMap q.1) (Opens.value τ q) := by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (shiftMove ε u).apply '' τ.family.total :=
    (τ.family.total_move _ _ (mapsGrid_shiftMove ε u _)).le p.2
  refine ⟨⟨q, hq⟩, (congrArg Prod.snd hqp).symm, ?_, ?_, ?_⟩
  · exact (congrArg (fun x : Point n a.len ↦ x.1.2) hqp).symm
  · exact (congrArg (fun x : Point n a.len ↦ x.1.1 0) hqp).symm
  · refine Eq.trans ?_ (StructuredFamily.value_move τ _ _ _ q hq (hqp.symm ▸ p.2))
    exact TangentField.value_congr _ hqp.symm p.2 (hqp.symm ▸ p.2)

/-- The move at time zero changes nothing. -/
theorem shiftFamily_zero (hu : ∀ s, u s = 0) : shiftFamily ε u τ = τ :=
  StructuredFamily.move_eq_self rfl hu (fun s ↦ by simp [shiftMove, hu s]) fun _ _ _ ↦ rfl

/-- At time one all points have first coordinate `ε`. -/
theorem half_shiftFamily_one (hε : ε ≠ 0) (hu : ∀ s, u s = 1)
    (p : (shiftFamily ε u τ).family.total) : half D ε (shiftFamily ε u τ) p := by
  obtain ⟨q, -, -, h0, -⟩ := exists_oldPoint p
  rw [half, h0, hu]
  simp [mul_self_pos.2 hε]

/-- The points on the side of `ε` stay there. -/
theorem half_shiftFamily (hε : ε ≠ 0) (h : ∀ p, half D ε τ p)
    (p : (shiftFamily ε u τ).family.total) : half D ε (shiftFamily ε u τ) p := by
  obtain ⟨q, -, -, h0, -⟩ := exists_oldPoint p
  have hq : 0 < ε * q.1.1.1 0 := h q
  obtain ⟨hu0, hu1⟩ := (u q.1.2).2
  rw [half, h0]
  rcases eq_or_lt_of_le hu0 with e | e
  · rw [← e]
    simpa using hq
  · nlinarith [mul_nonneg (sub_nonneg.2 hu1) hq.le, mul_pos e (mul_self_pos.2 hε)]

/-- The move commutes with changes of the parameters. -/
theorem shiftFamily_reindex (τ : StructuredFamily (fieldStructure D) m k b)
    (v : C(TopologicalSimplex b.len, I)) (f : a ⟶ b) :
    shiftFamily ε (v.comp (TopologicalSimplex.map f)) (τ.reindex some (fun _ ↦ OrderHom.id) f) =
      (shiftFamily ε v τ).reindex some (fun _ ↦ OrderHom.id) f :=
  StructuredFamily.move_reindex τ _ _ (mapsGrid_shiftMove ε v _) _ f _ _
    (mapsGrid_shiftMove ε _ _) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ _ _ ↦ rfl

variable (D ε) in
/-- The homotopy of the moves at an index. -/
def shiftMap (d : Local.Index n) : (Opens.fieldBord D).obj d ⊗ Δ[1] ⟶ (Opens.fieldBord D).obj d
    where
  app L := ↾fun z ↦
    shiftFamily ε (edgeParam z.2) (z.1 : StructuredFamily (fieldStructure D) _ _ _)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (shiftFamily_reindex (ε := ε)
      (z.1 : StructuredFamily (fieldStructure D) _ _ _) (edgeParam z.2) f.unop)
    exact congrArg (fun v ↦ shiftFamily ε v _) (edgeParam_map f z.2)

/-- **One side of the wall is a deformation retract** of every class of bordisms with fields that
the moves keep. -/
theorem isWeakEquivalence_homOfLE_half (hε : ε ≠ 0) (T : Local.Sub (Opens.fieldBord D))
    (hT : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (z : ((Opens.fieldBord D).obj d).obj L) (v : C(TopologicalSimplex L.unop.len, I)),
      T.Mem z → T.Mem (d := d) (l := L)
        (shiftFamily ε v (z : StructuredFamily (fieldStructure D) _ _ _)))
    (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE
      (Local.Sub.inter_le_right (pointSub (isPointProperty_half D ε)) T)).app d) := by
  let S := (Local.Sub.inter (pointSub (isPointProperty_half D ε)) T).set d
  let U := T.set d
  let i : (S : SSet.{0}) ⟶ (U : SSet.{0}) :=
    (Local.Sub.homOfLE (Local.Sub.inter_le_right (pointSub (isPointProperty_half D ε)) T)).app d
  let r : (U : SSet.{0}) ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (U.ι ≫ SSet.ι₁ ≫ shiftMap D ε d) (by
      rintro L - ⟨z, rfl⟩
      exact ⟨half_shiftFamily_one hε fun s ↦ Subtype.ext (edgeParam_ι₁ z.1 s), hT _ _ z.2⟩)
  let H : (S : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (S.ι ▷ _ ≫ shiftMap D ε d) (by
      rintro L - ⟨z, rfl⟩
      exact ⟨half_shiftFamily hε z.1.2.1, hT _ _ z.1.2.2⟩)
  let K : (U : SSet.{0}) ⊗ Δ[1] ⟶ (U : SSet.{0}) :=
    Subfunctor.lift (U.ι ▷ _ ≫ shiftMap D ε d) (by
      rintro L - ⟨z, rfl⟩
      exact hT _ _ z.1.2)
  have hi : i ≫ U.ι = S.ι := rfl
  have hr : r ≫ S.ι = U.ι ≫ SSet.ι₁ ≫ shiftMap D ε d := Subfunctor.lift_ι _ _
  have hH : H ≫ S.ι = S.ι ▷ _ ≫ shiftMap D ε d := Subfunctor.lift_ι _ _
  have hK : K ≫ U.ι = U.ι ▷ _ ≫ shiftMap D ε d := Subfunctor.lift_ι _ _
  have h0 : SSet.ι₀ ≫ shiftMap D ε d = 𝟙 _ :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      shiftFamily_zero fun s ↦ Subtype.ext (edgeParam_ι₀ z s)
  refine isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := i ≫ r)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, h0]
      simp
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hr)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi))).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r ≫ i)
      { h := K
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono U.ι, Category.assoc, hK, SSet.ι₀_comp_assoc, h0]
      simp
    · rw [← cancel_mono U.ι, Category.assoc, hK, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hi)).trans hr).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- The moved value of a frame keeps its times. -/
theorem snd_tangentMap_shiftMove (p : Point n a.len) (v : Ambient n) :
    ((shiftMove ε u).tangentMap p v).2 = v.2 :=
  funext fun i ↦ by simp [AmbientMove.tangentMap, shiftMove]

end CobordismProgram.OffWall
