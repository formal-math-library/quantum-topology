/-
Little cubes deform to little disks.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Disks

/-!
# Little cubes deform to little disks with disjoint cubes

The image of the cube under a rectilinear embedding can be made a cube with the same centre.  After
this, all the cubes of a morphism are moved towards the origin, until they come from little disks.
The factor is a continuous function that is `1` if they come from little disks already.

## Main result

* `Checks.CubesAndDisks.isEquivalence_toCubes`: the operadic nerve of the little disks with disjoint
  images of the cube is equivalent to that of the cube.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Operad Topology ChainFactorization
open FurtherNotions

noncomputable section

namespace Checks.CubesAndDisks

variable {n : ℕ}

/-- The rectilinear embedding with given factors that keeps the origin. -/
def centred (a : Fin n → ℝ) (h₀ : ∀ i, 0 < a i) (h₁ : ∀ i, a i ≤ 1) : RectEmb n :=
  RectEmb.ofCoeff a 0 h₀ fun i => by
    rw [Pi.zero_apply]
    constructor <;> linarith [h₀ i, h₁ i]

/-- The factor by which the cube with the same centre in the image of a rectilinear embedding has to
be moved to come from a little disk. -/
def reach (c : RectEmb n) : ℝ :=
  min 1 (1 / (core c + ‖WithLp.toLp 2 c.shift‖))

/-- The factor is positive. -/
theorem reach_pos (c : RectEmb n) : 0 < reach c :=
  lt_min one_pos (one_div_pos.2 (add_pos_of_pos_of_nonneg (core_pos c) (norm_nonneg _)))

/-- The factor depends continuously on the rectilinear embedding. -/
theorem continuous_reach : Continuous (reach : RectEmb n → ℝ) :=
  continuous_const.min (continuous_const.div
    (continuous_core.add ((PiLp.continuous_toLp 2 _).comp RectEmb.continuous_shift).norm)
      fun c => (add_pos_of_pos_of_nonneg (core_pos c) (norm_nonneg _)).ne')

/-- The factor is `1` for the rectilinear embedding of a little disk. -/
theorem reach_toRect (d : LittleDisk (EuclideanSpace ℝ (Fin n))) : reach (toRect d) = 1 := by
  have h : core (toRect d) + ‖WithLp.toLp 2 (toRect d).shift‖ = d.radius + ‖d.centre‖ :=
    congrArg (· + _) (core_toRect d)
  rw [reach, h]
  exact min_eq_left ((one_le_div (add_pos_of_pos_of_nonneg d.radius_pos (norm_nonneg _))).2
    d.radius_add_norm_le)

/-- In dimension zero every rectilinear embedding comes from a little disk. -/
theorem exists_toRect_eq (h : Subsingleton (EuclideanSpace ℝ (Fin n))) (c : RectEmb n) :
    ∃ d, toRect d = c := by
  have h' : Subsingleton (Fin n → ℝ) := (WithLp.toLp_injective 2).subsingleton
  exact ⟨concentric 1 one_pos le_rfl fun _ => rfl,
    RectEmb.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- At a time, the image of a rectilinear embedding is partly made a cube. -/
def thin (s : unitInterval) (c : RectEmb n) : RectEmb n :=
  centred (fun i => 1 - s + s * (core c / c.scale i))
    (fun i => by
      have h := div_pos (core_pos c) (c.scale_pos i)
      have h' := (div_le_one (c.scale_pos i)).2 (core_le_scale c i)
      nlinarith [s.2.1, s.2.2])
    fun i => by
      have h' := (div_le_one (c.scale_pos i)).2 (core_le_scale c i)
      nlinarith [s.2.1]

/-- A cube needs no change. -/
theorem thin_eq_id {s : unitInterval} {c : RectEmb n} (h : ∀ i, s * (core c / c.scale i) = s) :
    thin s c = RectEmb.id n :=
  RectEmb.ext (funext fun i => (congrArg (1 - (s : ℝ) + ·) (h i)).trans (sub_add_cancel _ _)) rfl

/-- The change depends continuously on the time and the rectilinear embedding. -/
theorem continuous_thin : Continuous fun q : unitInterval × RectEmb n => thin q.1 q.2 := by
  have h : Continuous fun q : unitInterval × RectEmb n => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const) _
  exact (continuous_const.sub h).add (h.mul ((continuous_core.comp continuous_snd).div
    ((continuous_apply i).comp (RectEmb.continuous_scale.comp continuous_snd))
      fun q => (q.2.scale_pos i).ne'))

/-- A cube that is close enough to the origin comes from a little disk. -/
theorem exists_toRect_eq_comp {c e : RectEmb n} {t : ℝ} (h₀ : 0 < t) (ht : t ≤ reach c)
    (h₁ : ∀ i, e.scale i = t) (h₂ : ∀ i, e.shift i = 0) :
    ∃ d, toRect d = e.comp (c.comp (thin 1 c)) := by
  by_cases h : Subsingleton (EuclideanSpace ℝ (Fin n))
  · exact exists_toRect_eq h _
  · have hc := add_pos_of_pos_of_nonneg (core_pos c) (norm_nonneg (WithLp.toLp 2 c.shift))
    refine ⟨⟨t * core c, t • WithLp.toLp 2 c.shift, mul_pos h₀ (core_pos c), ?_,
      fun h' => (h h').elim⟩, RectEmb.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · rw [norm_smul, Real.norm_of_nonneg h₀.le, ← mul_add]
      exact (le_div_iff₀ hc).1 (ht.trans (min_le_right _ _))
    · change t * core c = e.scale i * (c.scale i * (1 - 1 + 1 * (core c / c.scale i)))
      rw [h₁, sub_self, zero_add, one_mul, mul_div_cancel₀ _ (c.scale_pos i).ne']
    · change t * c.shift i = e.scale i * (c.scale i * 0 + c.shift i) + e.shift i
      rw [h₁, h₂, mul_zero, zero_add, add_zero]

section Contraction

variable {X Y : SingleCube.Families n}

/-- The rectilinear embedding that a morphism of families uses for a member, with the identity for a
discarded member. -/
def memberCube (F : X ⟶ Y) (i : Fin X.1) : RectEmb n :=
  memberValue (𝟙 (X.2 i)) i (fun _ c => c) F

/-- The rectilinear embedding depends continuously on the morphism. -/
theorem continuous_memberCube (i : Fin X.1) : Continuous fun F : X ⟶ Y => memberCube F i :=
  continuous_memberValue _ i fun _ => continuous_id

/-- The rectilinear embedding of a member that is kept. -/
theorem memberCube_eq {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {c : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, c⟩) : memberCube F i = c :=
  memberValue_eq _ _ h

/-- The factor by which the cubes of a morphism have to be moved to come from little disks. -/
def cubeFactor (F : X ⟶ Y) : ℝ :=
  ∏ i, reach (memberCube F i)

/-- The factor depends continuously on the morphism. -/
theorem continuous_cubeFactor : Continuous fun F : X ⟶ Y => cubeFactor F :=
  continuous_finsetProd _ fun i _ => continuous_reach.comp (continuous_memberCube i)

/-- The factor is positive. -/
theorem cubeFactor_pos (F : X ⟶ Y) : 0 < cubeFactor F :=
  Finset.prod_pos fun _ _ => reach_pos _

/-- The factor is at most `1`. -/
theorem cubeFactor_le_one (F : X ⟶ Y) : cubeFactor F ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (reach_pos _).le) fun _ _ => min_le_left _ _

/-- The factor is at most that of each little cube. -/
theorem cubeFactor_le_reach (F : X ⟶ Y) (i : Fin X.1) : cubeFactor F ≤ reach (memberCube F i) := by
  rw [cubeFactor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (reach_pos _).le
    (Finset.prod_le_one (fun _ _ => (reach_pos _).le) fun _ _ => min_le_left _ _)

/-- At a time, all cubes are moved towards the origin. -/
def pull (q : unitInterval × (X ⟶ Y)) : RectEmb n :=
  centred (fun _ => 1 - q.1 + q.1 * cubeFactor q.2)
    (fun _ => by nlinarith [q.1.2.1, q.1.2.2, cubeFactor_pos q.2, cubeFactor_le_one q.2])
    fun _ => by nlinarith [q.1.2.1, cubeFactor_le_one q.2]

/-- Nothing moves at the beginning, and never if the factor is `1`. -/
theorem pull_eq_id {q : unitInterval × (X ⟶ Y)} (h : q.1 * cubeFactor q.2 = q.1) :
    pull q = RectEmb.id n :=
  RectEmb.ext (funext fun _ => (congrArg (1 - (q.1 : ℝ) + ·) h).trans (sub_add_cancel _ _)) rfl

/-- The movement depends continuously on the time and the morphism. -/
theorem continuous_pull : Continuous fun q : unitInterval × (X ⟶ Y) => pull q := by
  have h : Continuous fun q : unitInterval × (X ⟶ Y) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun _ =>
    (continuous_const.sub h).add (h.mul (continuous_cubeFactor.comp continuous_snd)))
      continuous_const) _

/-- The map of a rectilinear embedding is injective. -/
theorem injective_map {a b : SingleCube n} (c : a ⟶ b) :
    Function.Injective ((SingleCube.points n).map c) := fun _ _ h =>
  Subtype.ext (RectEmb.toFun_injective c (congrArg Subtype.val h))

/-- The little cubes get equal sides and are moved towards the origin. -/
def round (X Y : SingleCube.Families n) : C(unitInterval × (X ⟶ Y), X ⟶ Y) where
  toFun q := onMembers (fun i => thin q.1 (memberCube q.2 i))
      (fun i => injective_map (a := X.2 i) (b := X.2 i) _) ≫ q.2 ≫
    onMembers (fun _ => pull q) fun i => injective_map (a := Y.2 i) (b := Y.2 i) _
  continuous_toFun := by
    have h₁ := continuous_onMembers (X := X)
      (fun (q : unitInterval × (X ⟶ Y)) i => injective_map (a := X.2 i) (b := X.2 i) _)
        fun i => continuous_thin.comp
          (continuous_fst.prodMk ((continuous_memberCube i).comp continuous_snd))
    have h₂ := continuous_onMembers (X := Y)
      (fun (q : unitInterval × (X ⟶ Y)) i => injective_map (a := Y.2 i) (b := Y.2 i) _)
        fun i => continuous_pull
    exact (OperadicNerve.Fam.continuous_comp_hom X X Y).comp
      (h₁.prodMk ((OperadicNerve.Fam.continuous_comp_hom X Y Y).comp (continuous_snd.prodMk h₂)))

/-- A morphism stays as it is if nothing moves and the little cubes need no change. -/
theorem round_eq {q : unitInterval × (X ⟶ Y)} (h : q.1 * cubeFactor q.2 = q.1)
    (h' : ∀ i, thin q.1 (memberCube q.2 i) = RectEmb.id n) : round X Y q = q.2 := by
  refine (congrArg₂ (fun f g => f ≫ q.2 ≫ g) (onMembers_id _ h')
    (onMembers_id _ fun _ => pull_eq_id h)).trans ?_
  rw [Category.comp_id, Category.id_comp]

/-- The rectilinear embeddings at a time. -/
theorem round_apply_inr {q : unitInterval × (X ⟶ Y)} {i : Fin X.1} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (h : (round X Y q).1 i = Sum.inr ⟨j, f⟩) :
    ∃ g : X.2 i ⟶ Y.2 j, q.2.1 i = Sum.inr ⟨j, g⟩ ∧
      f = (pull q).comp (RectEmb.comp g (thin q.1 g)) := by
  obtain ⟨e, he, rfl⟩ := onMembers_comp_apply_inr h
  obtain ⟨g, hg, rfl⟩ := comp_onMembers_apply_inr he
  refine ⟨g, hg, ?_⟩
  rw [memberCube_eq hg]
  exact (RectEmb.comp_assoc _ _ _)

end Contraction

variable {X Y : CommonFam n}

/-- At the end the little cubes come from little disks. -/
theorem exists_map_eq_round_one (F : (familyFunctor (hC' := SingleCube.continuous_comp)
    (keepsDisjoint_toCubes n)).obj X ⟶ (familyFunctor (keepsDisjoint_toCubes n)).obj Y) :
    ∃ E : X ⟶ Y, (familyFunctor (keepsDisjoint_toCubes n)).map E = round _ _ (1, F) := by
  have h : ∀ i, ∃ c : Fam.Component X Y i, componentMap (toCubes n) c = (round _ _ (1, F)).1 i := by
    intro i
    rcases hi : (round _ _ (1, F)).1 i with c | ⟨j, f⟩
    · exact ⟨Sum.inl c, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := round_apply_inr hi
      have hr := cubeFactor_le_reach F i
      rw [memberCube_eq hg] at hr
      have hs : 1 - 1 + 1 * cubeFactor F = cubeFactor F := by rw [sub_self, zero_add, one_mul]
      obtain ⟨d, hd⟩ := exists_toRect_eq_comp (e := pull (1, F)) (cubeFactor_pos F) hr (fun _ => hs)
        fun _ => rfl
      exact ⟨Sum.inr ⟨j, d⟩, hd ▸ rfl⟩
  choose E hE using h
  refine ⟨⟨E, fun i j f hf => ?_, fun i i' j f f' hne hf hf' => ?_⟩, Subtype.ext (funext hE)⟩
  · exact injective_map ((toCubes n).map f)
  · exact (round _ _ (1, F)).2.2 i i' j ((toCubes n).map f) ((toCubes n).map f') hne
      ((hE i).symm.trans (congrArg (componentMap (toCubes n)) hf))
      ((hE i').symm.trans (congrArg (componentMap (toCubes n)) hf'))

/-- The rectilinear embeddings of a morphism that comes from little disks come from little disks. -/
theorem exists_toRect_eq_memberCube (E : X ⟶ Y) (i : Fin X.1) : ∃ d, toRect d =
    memberCube ((familyFunctor (hC' := SingleCube.continuous_comp) (keepsDisjoint_toCubes n)).map E)
      i := by
  rcases hi : E.1 i with c | ⟨j, d⟩
  · exact ⟨𝟙 (X.2 i), (memberValue_of_inl _ _ (congrArg (componentMap (toCubes n)) hi)).symm⟩
  · exact ⟨d, (memberCube_eq (congrArg (componentMap (toCubes n)) hi)).symm⟩

/-- The operadic nerve of the little disks with disjoint images of the cube is equivalent to that of
the cube. -/
theorem isEquivalence_toCubes (n : ℕ) :
    IsEquivalence (operadicNerveMap (hC := SingleDisk.continuous_comp)
      (hC' := SingleCube.continuous_comp) (keepsDisjoint_toCubes n)
        fun a b => (isEmbedding_toCubes_map a b).continuous) := by
  refine isEquivalence_operadicNerveMap (keepsDisjoint_toCubes n) isEmbedding_toCubes_map
    (fun _ => ⟨PUnit.unit, rfl⟩) fun X Y => ⟨round _ _, fun F => round_eq (by simp) fun i =>
      thin_eq_id fun _ => by simp, exists_map_eq_round_one, fun E => round_eq ?_ fun i => ?_⟩
  · refine (mul_eq_left₀ one_ne_zero).2 (Finset.prod_eq_one fun i _ => ?_)
    obtain ⟨d, hd⟩ := exists_toRect_eq_memberCube E i
    exact hd ▸ reach_toRect d
  · obtain ⟨d, hd⟩ := exists_toRect_eq_memberCube E i
    refine (congrArg (thin 1) hd.symm).trans (thin_eq_id fun l => ?_)
    rw [core_toRect]
    exact (congrArg _ (div_self d.radius_pos.ne')).trans (mul_one _)

end Checks.CubesAndDisks
