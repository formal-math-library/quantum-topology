/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistedPullback.Untwisted
import Canon.Lemmas.KTheory.PointClasses
import Canon.Lemmas.FurtherNotions.RepresentationClass.Ring

/-!
# Tests for `Canon.KTheory.TwistedPullback.Untwisted`

The fibres of the trivial twisting have dimension one, its frames have a section that the group
respects, and it pulls back to the trivial twisting.

The classes of representations are additive and pull back to those of the restricted
representations; their values at fixed points have the characters of the representations.  For a
point the group is the representation ring, and the class of a representation is its class there; it
is also the class of a twisted representation for the trivial twisting.  The powers of the standard
representation of the circle have different classes.
-/

noncomputable section

open KTheory CompactOperatorBundle

namespace Supplements.UntwistedSanity

variable {G : Type} [Group G] [TopologicalSpace G]

section twisting

variable (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The fibres of the bundle of algebras have dimension one. -/
theorem finrank_fibre : Module.finrank ℂ (untwisted G X).Fibre = 1 :=
  Module.finrank_self ℂ

/-- **The twisting is trivial**: its frames have a continuous section that the group respects. -/
theorem exists_equivariant_section : ∃ s : X → (untwisted G X).Frames, Continuous s ∧
    (∀ x, (untwisted G X).bundle.proj (s x) = x) ∧ ∀ (g : G) x, g • s x = s (g • x) :=
  ⟨fun x => (x, Frame.one), continuous_id.prodMk continuous_const, fun _ => rfl,
    fun g _ => smul_trivialTwisting g _⟩

end twisting

section space

variable {G' X Y : Type} [Group G'] [TopologicalSpace G'] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y] {φ : G' →ₜ* G}
  (f : EquivariantMap G' Y (Along φ X))

/-- The trivial twisting pulls back to the trivial twisting. -/
theorem isBundleMap_untwisted :
    IsBundleMap (untwisted G' Y).bundle ((untwisted G X).bundle.along φ) f.1
      (fun p => Along.mk _ ((f.1 p.1).out, p.2)) where
  continuous_map := (f.1.continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (f.2 g p.1) rfl

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']
  [CompactSpace X] [CompactSpace Y] {k l : ℕ} (V : G →ₜ* Matrix (Fin k) (Fin k) ℂ)

/-- **The class of a representation pulls back** to the class of the representation, restricted to
the group that acts. -/
theorem classMap_representationClass [T2Space X] :
    (isBundleMap_untwisted f).classMap f.1.continuous.isProperMap 0 (representationClass X V) =
      representationClass Y (V.comp φ) := by
  refine Subtype.ext ((equivariantK0.map_of _ _ _).trans (congrArg equivariantK0.of ?_))
  refine EquivariantIdempotent.mk_congr (Matrix.ext fun (i j : Fin k) => ?_)
  refine (apply_ite (IsBundleMap.unitMap _ _) (i = j) _ _).trans (if_congr Iff.rfl ?_ (map_zero _))
  exact DFunLike.congr_fun (Unitization.lift.symm_apply_apply _) _

/-- **The class of a direct sum** is the sum of the classes. -/
theorem representationClass_add (W : G →ₜ* Matrix (Fin l) (Fin l) ℂ)
    (U : G →ₜ* Matrix (Fin (k + l)) (Fin (k + l)) ℂ)
    (hU : ∀ g, U g = (Matrix.fromBlocks (V g) 0 0 (W g)).reindex finSumFinEquiv finSumFinEquiv) :
    representationClass X U = representationClass X V + representationClass X W := by
  refine Subtype.ext (Eq.trans (equivariantK0.of_eq_of_equivalent
    (EquivariantIdempotent.equivalent_of_reindex (P := trivialBundle X U)
      (Q := (trivialBundle X V).sum (trivialBundle X W)) (.refl (Fin (k + l))) ?_
        fun g => (hU g).symm)) (equivariantK0.of_sum (trivialBundle X V) (trivialBundle X W)))
  refine Eq.trans ?_ (Matrix.submatrix_id_id _).symm
  refine (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv)
    (Matrix.fromBlocks_diagonal _ _)).trans ((Matrix.submatrix_diagonal_equiv _ _).trans
      (congrArg Matrix.diagonal (funext fun i => ?_)))
  rw [Function.comp_apply]
  cases finSumFinEquiv.symm i <;> rfl

/-- **The value at a fixed point** of the class of `V` has the character of `V`. -/
theorem character_restrictPoint (p : (trivialTwisting G X ℂ).PullbackFrames
      (EquivariantMap.fst : EquivariantMap G (Suspended G X 0) X))
    (hp : ∀ g : G, g • p.1.1 = p.1.1) (g : G) :
    equivariantK0.character g (((trivialTwisting G X ℂ).suspension 0).restrictPoint p hp
      (representationClass X V).val) = (V g).trace := by
  refine (congrArg _ (equivariantK0.map_of _ _ _)).trans ((equivariantK0.character_of _ _).trans ?_)
  refine congrArg Matrix.trace ((congrArg (V g * ·) (Matrix.ext fun (i j : Fin k) => ?_)).trans
    (mul_one (V g)))
  refine (apply_ite (valueAt _ p) (i = j) _ _).trans
    ((if_congr Iff.rfl ?_ (map_zero _)).trans Matrix.one_apply.symm)
  exact (valueAt_apply _ p _).trans (zero_add 1)

end space

section point

variable [IsTopologicalGroup G] [CompactSpace G] {k : ℕ} (V : G →ₜ* Matrix (Fin k) (Fin k) ℂ)

/-- A frame of the trivial twisting over a point. -/
def pointFrame : (untwisted G Unit).bundle.PullbackFrames
    (EquivariantMap.fst : EquivariantMap G (Suspended G Unit 0) Unit) :=
  ⟨(default, ((), Frame.one)), rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The group fixes it. -/
theorem smul_pointFrame (g : G) :
    g • pointFrame (G := G) = ((untwisted G Unit).bundle.suspension 0).act pointFrame 1 :=
  (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (smul_trivialTwisting g _))).trans
    (((untwisted G Unit).bundle.suspension 0).act_one _).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The entries of the matrix of the trivial bundle have no scalar part. -/
theorem fst_trivialBundle (i j) : ((trivialBundle Unit V).matrix i j).fst = 0 := by
  refine (apply_ite (Unitization.fstHom ℂ _) (i = j) _ _).trans ?_
  split_ifs <;> rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- At each frame the image of the matrix of the trivial bundle is the whole space. -/
theorem range_trivialBundle (p : (untwisted G Unit).bundle.PullbackFrames
    (EquivariantMap.fst : EquivariantMap G (Suspended G Unit 0) Unit)) :
    Set.range (LinearMap.id : (Fin k → ℂ) →ₗ[ℂ] Fin k → ℂ) = Set.range
      fun (x : Fin k → ℂ) i => ∑ j : Fin k, ((trivialBundle Unit V).matrix i j).snd.1 p (x j) := by
  refine Set.range_id.trans (Set.range_eq_univ.2 fun x => ⟨x, funext fun i => ?_⟩).symm
  have hm (j : Fin k) : (trivialBundle Unit V).matrix i j = if i = j then
      Unitization.inr ⟨1, ((trivialTwisting G Unit ℂ).suspension 0).isSection_one⟩ else 0 := rfl
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans ?_
  · rw [hm, if_neg hj.symm]
    rfl
  · rw [hm, if_pos rfl]
    rfl

/-- The class of `V` at the frame. -/
theorem isClassFor_representationClass : FurtherNotions.RepresentationClass.IsClassFor
    ((untwisted G Unit).bundle.suspension 0) pointFrame 1 (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (representationClass Unit V).val :=
  ⟨trivialBundle Unit V, LinearMap.id, fst_trivialBundle V, rfl, fun _ _ h => h,
    range_trivialBundle V pointFrame, fun _ _ _ => rfl⟩

/-- **The untwisted group of a point is the representation ring**, and the class of a representation
is its class there. -/
theorem exists_addEquiv_representationClass [T2Space G] :
    ∃ Φ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ (untwisted G Unit).bundle.TwistedKDegree 0,
      ∀ {k : ℕ} (V : G →ₜ* Matrix (Fin k) (Fin k) ℂ), representationClass Unit V =
        Φ (equivariantK0.of (EquivariantIdempotent.ofRep 1 (V : G →* Matrix (Fin k) (Fin k) ℂ)
          V.continuous_toFun)) := by
  have : Unique (Suspended G Unit 0) :=
    ⟨⟨default⟩, fun _ => Prod.ext rfl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩
  obtain ⟨Φ, hΦ⟩ := FurtherNotions.RepresentationClass.exists_addEquiv_isClassFor (π := 1)
    (fun _ => continuous_const) (smul_pointFrame (G := G))
  exact ⟨Φ, fun V => Subtype.ext ((hΦ _ _ _).1 (isClassFor_representationClass V))⟩

/-- Two representations have the same class if and only if they have the same character. -/
theorem representationClass_eq_iff [T2Space G] {l : ℕ} (W : G →ₜ* Matrix (Fin l) (Fin l) ℂ) :
    representationClass Unit V = representationClass Unit W ↔
      ∀ g, (V g).trace = (W g).trace := by
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · have hp (g : G) : g • (pointFrame (G := G)).1.1 = (pointFrame (G := G)).1.1 := rfl
    rw [← character_restrictPoint V pointFrame hp, h, character_restrictPoint W pointFrame hp]
  · obtain ⟨Φ, hΦ⟩ := exists_addEquiv_representationClass (G := G)
    rw [hΦ V, hΦ W]
    refine congrArg Φ (equivariantK0.eq_of_character_eq fun g => ?_)
    exact (equivariantK0.character_of_ofRep _ _ _).trans
      ((h g).trans (equivariantK0.character_of_ofRep _ _ _).symm)

/-- **The class of the library for twisted representations**: without a twisting the extension of
the group consists of pairs `(g, a)` with `a` of absolute value one, and the class of `V` is that of
the representation of the extension by `a V(g)`. -/
theorem isRepresentationClass_representationClass [Unique (Suspended G Unit 0)]
    {p : (untwisted G Unit).bundle.PullbackFrames
      (EquivariantMap.fst : EquivariantMap G (Suspended G Unit 0) Unit)}
    {W : ((untwisted G Unit).bundle.suspension 0).FrameExtension p →* Matrix (Fin k) (Fin k) ℂ}
    (hW : ∀ z, W z = (show ℂ from ((untwisted G Unit).bundle.suspension 0).frameRep p z (1 : ℂ)) •
      V (((untwisted G Unit).bundle.suspension 0).frameHom p z)) :
    ((untwisted G Unit).bundle.suspension 0).IsRepresentationClass p W
      (representationClass Unit V) := by
  refine ⟨trivialBundle Unit V, LinearMap.id, fst_trivialBundle V, rfl, fun _ _ h => h,
    range_trivialBundle V p, fun z v (i : Fin k) => ?_⟩
  refine (congrFun (congrArg (Matrix.mulVec · v) (hW z)) i).trans ?_
  refine (congrFun (Matrix.smul_mulVec _ _ v) i).trans (Finset.mul_sum _ _ _ |>.trans ?_)
  refine Finset.sum_congr rfl fun j _ => (mul_left_comm _ _ _).trans (congrArg (V _ i j * ·) ?_)
  exact (clm_apply_eq_mul (((trivialTwisting G Unit ℂ).suspension 0).frameRep p z) (v j)).symm

end point

/-- The representation `z ↦ z^n` of the circle. -/
def circlePower (n : ℤ) : Circle →ₜ* Matrix (Fin 1) (Fin 1) ℂ where
  toFun z := Matrix.diagonal fun _ => ((z ^ n : Circle) : ℂ)
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow, Matrix.diagonal_mul_diagonal]
  continuous_toFun := (continuous_pi fun _ =>
    continuous_subtype_val.comp (continuous_zpow n)).matrix_diagonal

/-- Its character. -/
theorem trace_circlePower (n : ℤ) (z : Circle) :
    (circlePower n z).trace = ((z ^ n : Circle) : ℂ) :=
  Matrix.trace_fin_one _

/-- **Example.**  The representations `z ↦ z^n` of the circle have different classes. -/
theorem injective_representationClass_circlePower :
    Function.Injective fun n : ℤ => representationClass Unit (circlePower n) := fun n m h => by
  by_contra hnm
  let z := Circle.exp (Real.pi / (n - m : ℤ))
  have h₁ : z ^ n = z ^ m := Circle.ext <| by
    rw [← trace_circlePower, ← trace_circlePower, (representationClass_eq_iff _ _).1 h]
  have h₂ : (n - m) • (Real.pi / (n - m : ℤ)) = Real.pi := by
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (sub_ne_zero.2 hnm))]
  have h₃ : Circle.exp ((n - m) • (Real.pi / (n - m : ℤ))) = 1 :=
    (congrArg Additive.toMul (map_zsmul Circle.expHom _ _)).trans
      ((zpow_sub z n m).trans (by rw [h₁, mul_inv_cancel]))
  rw [h₂] at h₃
  have h₄ : (-1 : ℂ) = 1 := by simpa using congrArg (fun z : Circle => (z : ℂ)) h₃
  norm_num at h₄

end Supplements.UntwistedSanity

end
