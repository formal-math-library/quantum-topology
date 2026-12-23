/-
Little disks deform to little disks whose cubes are disjoint.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Common
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Members

/-!
# Little disks deform to little disks with disjoint cubes

Little disks that do not overlap can be made smaller about their centres until the images of the
cube are disjoint.  The factor is a continuous function that is `1` if they are disjoint already.

## Main result

* `Checks.CubesAndDisks.isEquivalence_toDisks`: the operadic nerve of the little disks with disjoint
  images of the cube is equivalent to that of the little disks.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Operad Topology ChainFactorization
open FurtherNotions

noncomputable section

namespace Checks.CubesAndDisks

variable {n : ℕ}

/-- The families of copies of the ball, with little disks that do not overlap. -/
abbrev DiskFam (n : ℕ) : Type 1 :=
  Fam (SingleDisk.points (EuclideanSpace ℝ (Fin n))) SingleDisk.continuous_comp

/-- The families of copies of the ball, with little disks that have disjoint images of the cube. -/
abbrev CommonFam (n : ℕ) : Type 1 :=
  Fam (cubePoints n) SingleDisk.continuous_comp

section Contraction

variable {X Y : DiskFam n}

/-- The little disk that a morphism of families uses for a member, with the whole ball for a
discarded member. -/
def memberDisk (F : X ⟶ Y) (i : Fin X.1) : LittleDisk (EuclideanSpace ℝ (Fin n)) :=
  memberValue (𝟙 (X.2 i)) i (fun _ d => d) F

/-- The little disk depends continuously on the morphism. -/
theorem continuous_memberDisk (i : Fin X.1) : Continuous fun F : X ⟶ Y => memberDisk F i :=
  continuous_memberValue _ i fun _ => continuous_id

open Classical in
/-- The factor by which two little disks in the same member have to be made smaller. -/
def pairFactor (F : X ⟶ Y) (p : Fin X.1 × Fin X.1) : ℝ :=
  if p.1 ≠ p.2 ∧ ∃ j, Fam.Hom.index F p.1 = some j ∧ Fam.Hom.index F p.2 = some j then
    min 1 (‖(memberDisk F p.1).centre.ofLp - (memberDisk F p.2).centre.ofLp‖ /
      ((memberDisk F p.1).radius + (memberDisk F p.2).radius))
  else 1

/-- The factor of a pair depends continuously on the morphism. -/
theorem continuous_pairFactor (p : Fin X.1 × Fin X.1) :
    Continuous fun F : X ⟶ Y => pairFactor F p := by
  classical
  refine continuous_iff_continuousAt.2 fun F => ?_
  have hF := (IsLocallyConstant.iff_eventually_eq _).1 (Fam.isLocallyConstant_hom_index X Y) F
  by_cases h : p.1 ≠ p.2 ∧ ∃ j, Fam.Hom.index F p.1 = some j ∧ Fam.Hom.index F p.2 = some j
  · refine ContinuousAt.congr (Continuous.continuousAt (f := fun F : X ⟶ Y =>
      min 1 (‖(memberDisk F p.1).centre.ofLp - (memberDisk F p.2).centre.ofLp‖ /
        ((memberDisk F p.1).radius + (memberDisk F p.2).radius))) ?_) ?_
    · have hc : ∀ i, Continuous fun F : X ⟶ Y => (memberDisk F i).centre.ofLp := fun i =>
        (PiLp.continuous_ofLp 2 _).comp
          (LittleDisk.continuous_centre.comp (continuous_memberDisk i))
      have hr : ∀ i, Continuous fun F : X ⟶ Y => (memberDisk F i).radius := fun i =>
        LittleDisk.continuous_radius.comp (continuous_memberDisk i)
      exact continuous_const.min ((((hc p.1).sub (hc p.2)).norm).div ((hr p.1).add (hr p.2))
        fun F => (add_pos (memberDisk F p.1).radius_pos (memberDisk F p.2).radius_pos).ne')
    · filter_upwards [hF] with F' hF'
      exact (if_pos (by rwa [show Fam.Hom.index F' = Fam.Hom.index F from hF'])).symm
  · refine ContinuousAt.congr (continuousAt_const (y := (1 : ℝ))) ?_
    filter_upwards [hF] with F' hF'
    exact (if_neg (by rwa [show Fam.Hom.index F' = Fam.Hom.index F from hF'])).symm

/-- The factor of a pair is at most `1`. -/
theorem pairFactor_le_one (F : X ⟶ Y) (p : Fin X.1 × Fin X.1) : pairFactor F p ≤ 1 := by
  unfold pairFactor
  split_ifs
  exacts [min_le_left _ _, le_rfl]

/-- The little disk of a member that is kept. -/
theorem memberDisk_eq {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, f⟩) : memberDisk F i = f :=
  memberValue_eq _ _ h

/-- Little disks in the same member do not overlap. -/
theorem apart_memberDisk {F : X ⟶ Y} {p : Fin X.1 × Fin X.1}
    (h : p.1 ≠ p.2 ∧ ∃ j, Fam.Hom.index F p.1 = some j ∧ Fam.Hom.index F p.2 = some j) :
    (memberDisk F p.1).Apart (memberDisk F p.2) := by
  obtain ⟨hp, j, h₁, h₂⟩ := h
  obtain ⟨f, hf⟩ := index_eq_some_iff.1 h₁
  obtain ⟨g, hg⟩ := index_eq_some_iff.1 h₂
  rw [memberDisk_eq hf, memberDisk_eq hg]
  exact (SingleDisk.disjoint_range_iff f g).1 (F.2.2 _ _ j f g hp hf hg)

/-- The factor of a pair is positive. -/
theorem pairFactor_pos (F : X ⟶ Y) (p : Fin X.1 × Fin X.1) : 0 < pairFactor F p := by
  unfold pairFactor
  split_ifs with h
  · have hr := add_pos (memberDisk F p.1).radius_pos (memberDisk F p.2).radius_pos
    have ha := (LittleDisk.apart_iff _ _).1 (apart_memberDisk h)
    refine lt_min one_pos (div_pos (norm_pos_iff.2 fun h₀ => ?_) hr)
    have h₁ : (memberDisk F p.1).centre = (memberDisk F p.2).centre :=
      (WithLp.ofLp_injective 2) (sub_eq_zero.1 h₀)
    rw [h₁, sub_self, norm_zero] at ha
    exact absurd ha hr.not_ge
  · exact one_pos

/-- The factor by which the little disks of a morphism have to be made smaller for the images of
the cube to be disjoint. -/
def factor (F : X ⟶ Y) : ℝ :=
  ∏ p, pairFactor F p

/-- The factor depends continuously on the morphism. -/
theorem continuous_factor : Continuous fun F : X ⟶ Y => factor F :=
  continuous_finsetProd _ fun p _ => continuous_pairFactor p

/-- The factor is positive. -/
theorem factor_pos (F : X ⟶ Y) : 0 < factor F :=
  Finset.prod_pos fun p _ => pairFactor_pos F p

/-- The factor is at most `1`. -/
theorem factor_le_one (F : X ⟶ Y) : factor F ≤ 1 :=
  Finset.prod_le_one (fun p _ => (pairFactor_pos F p).le) fun p _ => pairFactor_le_one F p

/-- The factor is at most that of each pair. -/
theorem factor_le_pairFactor (F : X ⟶ Y) (p : Fin X.1 × Fin X.1) : factor F ≤ pairFactor F p := by
  rw [factor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  exact mul_le_of_le_one_right (pairFactor_pos F p).le
    (Finset.prod_le_one (fun q _ => (pairFactor_pos F q).le) fun q _ => pairFactor_le_one F q)

/-- The factor is `1` if the images of the cube are disjoint. -/
theorem factor_eq_one {F : X ⟶ Y} (h : ∀ p : Fin X.1 × Fin X.1,
    (p.1 ≠ p.2 ∧ ∃ j, Fam.Hom.index F p.1 = some j ∧ Fam.Hom.index F p.2 = some j) →
      Disjoint (toRect (memberDisk F p.1)).image (toRect (memberDisk F p.2)).image) :
    factor F = 1 := by
  refine Finset.prod_eq_one fun p _ => ?_
  unfold pairFactor
  split_ifs with hp
  · have hr := add_pos (memberDisk F p.1).radius_pos (memberDisk F p.2).radius_pos
    exact min_eq_left ((one_le_div hr).2 (disjoint_image_toRect_iff.1 (h p hp)))
  · rfl

/-- In dimension zero no two little disks are in the same member. -/
theorem factor_eq_one_of_subsingleton (F : X ⟶ Y) (h : Subsingleton (EuclideanSpace ℝ (Fin n))) :
    factor F = 1 := by
  refine factor_eq_one fun p hp => ?_
  have ha := (LittleDisk.apart_iff _ _).1 (apart_memberDisk hp)
  rw [Subsingleton.elim (_ - _) 0, norm_zero] at ha
  exact absurd ha (add_pos (memberDisk F p.1).radius_pos (memberDisk F p.2).radius_pos).not_ge

/-- The little disk about the origin by which a morphism is composed at a time. -/
def stage (q : unitInterval × (X ⟶ Y)) : LittleDisk (EuclideanSpace ℝ (Fin n)) :=
  concentric (1 - q.1 + q.1 * factor q.2)
    (by nlinarith [q.1.2.1, q.1.2.2, factor_pos q.2, factor_le_one q.2])
    (by nlinarith [q.1.2.1, factor_le_one q.2])
    fun h => by rw [factor_eq_one_of_subsingleton q.2 h]; ring

/-- All little disks are made smaller about their centres. -/
def shrink (X Y : DiskFam n) : C(unitInterval × (X ⟶ Y), X ⟶ Y) where
  toFun q := onMembers (fun _ => stage q) (fun i => SingleDisk.injective_map (a := X.2 i) _) ≫ q.2
  continuous_toFun := by
    refine (Fam.continuous_comp_hom X X Y).comp ((continuous_onMembers (fun q i =>
      SingleDisk.injective_map (a := X.2 i) (b := X.2 i) (stage q)) fun _ => ?_).prodMk
        continuous_snd)
    have h₁ : Continuous fun q : unitInterval × (X ⟶ Y) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact LittleDisk.continuous_iff.2 ⟨(continuous_const.sub h₁).add
      (h₁.mul (continuous_factor.comp continuous_snd)), continuous_const⟩

/-- A morphism stays as it is when the little disk by which it is composed is the whole ball. -/
theorem shrink_eq {q : unitInterval × (X ⟶ Y)} (h : 1 - q.1 + q.1 * factor q.2 = 1) :
    shrink X Y q = q.2 := by
  refine (congrArg (· ≫ q.2) (onMembers_id _ fun i => ?_)).trans (Category.id_comp q.2)
  exact LittleDisk.ext h rfl

/-- The little disks at a time. -/
theorem shrink_apply_inr {q : unitInterval × (X ⟶ Y)} {i : Fin X.1} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (h : (shrink X Y q).1 i = Sum.inr ⟨j, f⟩) :
    ∃ g : X.2 i ⟶ Y.2 j, q.2.1 i = Sum.inr ⟨j, g⟩ ∧ f = LittleDisk.comp g (stage q) := by
  obtain ⟨g, hg, rfl⟩ := onMembers_comp_apply_inr h
  exact ⟨g, hg, rfl⟩

end Contraction

variable {X Y : CommonFam n}

/-- Disjoint images of the cube in a member are disjoint boxes. -/
theorem disjoint_toRect {f g : LittleDisk (EuclideanSpace ℝ (Fin n))} {i i' : Fin X.1}
    {j : Fin Y.1} : Disjoint (Set.range ((cubePoints n).map (show X.2 i ⟶ Y.2 j from f)))
      (Set.range ((cubePoints n).map (show X.2 i' ⟶ Y.2 j from g))) ↔
        Disjoint (toRect f).image (toRect g).image :=
  SingleCube.disjoint_range_iff _ _

/-- At the end the images of the cube are disjoint. -/
theorem isHom_shrink_one (F : (familyFunctor (hC' := SingleDisk.continuous_comp)
    (keepsDisjoint_id n)).obj X ⟶ (familyFunctor (keepsDisjoint_id n)).obj Y) :
    Fam.IsHom (X := X) (Y := Y) (shrink _ _ (1, F)).1 := by
  refine ⟨fun i j f _ x y h => Subtype.ext ((toRect f).toFun_injective (congrArg Subtype.val h)),
    fun i i' j f f' hne hi hi' => disjoint_toRect.2 (disjoint_image_toRect_iff.2 ?_)⟩
  obtain ⟨g, hg, rfl⟩ := shrink_apply_inr hi
  obtain ⟨g', hg', rfl⟩ := shrink_apply_inr hi'
  have h := factor_le_pairFactor F (i, i')
  rw [pairFactor, if_pos ⟨hne, j, index_eq_some_iff.2 ⟨g, hg⟩, index_eq_some_iff.2 ⟨g', hg'⟩⟩,
    memberDisk_eq hg, memberDisk_eq hg'] at h
  have h' := (le_div_iff₀ (add_pos (LittleDisk.radius_pos g) (LittleDisk.radius_pos g'))).1
    (h.trans (min_le_right _ _))
  simpa [LittleDisk.comp, stage, ← add_mul, mul_comm] using h'

/-- The operadic nerve of the little disks with disjoint images of the cube is equivalent to that of
the little disks. -/
theorem isEquivalence_toDisks (n : ℕ) :
    IsEquivalence (operadicNerveMap (hC := SingleDisk.continuous_comp)
      (hC' := SingleDisk.continuous_comp) (keepsDisjoint_id n) fun _ _ => continuous_id) := by
  refine isEquivalence_operadicNerveMap (keepsDisjoint_id n) (fun _ _ => IsEmbedding.id)
    Function.surjective_id fun X Y => ⟨shrink _ _, fun F => shrink_eq (by simp), fun F => ?_,
      fun E => shrink_eq ?_⟩
  · refine ⟨⟨(shrink _ _ (1, F)).1, isHom_shrink_one F⟩, Subtype.ext (funext fun i => ?_)⟩
    change Sum.map id (Sigma.map id fun _ f => f) ((shrink _ _ (1, F)).1 i) = _
    rcases (shrink _ _ (1, F)).1 i with c | c <;> rfl
  · rw [factor_eq_one, Set.Icc.coe_one, one_mul, sub_self, zero_add]
    rintro p ⟨hp, j, h₁, h₂⟩
    obtain ⟨f, hf⟩ := index_eq_some_iff.1 h₁
    obtain ⟨g, hg⟩ := index_eq_some_iff.1 h₂
    obtain ⟨f, hf', rfl⟩ := exists_of_componentMap_eq_inr hf
    obtain ⟨g, hg', rfl⟩ := exists_of_componentMap_eq_inr hg
    rw [memberDisk_eq hf, memberDisk_eq hg]
    exact disjoint_toRect.1 (E.2.2 _ _ j f g hp hf' hg')

end Checks.CubesAndDisks
