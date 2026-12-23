/-
The map of Hochschild complexes of an A∞ functor.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.Blocks

/-!
# The Hochschild complex is functorial

An A∞ functor sends a closed path to the sum over all ways to cut it cyclically into blocks, with
the functor applied to each block.  The block that contains the first arrow comes first and may
run past the end of the path; it has the sign of moving the end to the front.

* `ChainFactorization.blockWord`: the map of bar constructions, on one path.
* `ChainFactorization.loopMap`: the map of Hochschild chains.
* `ChainFactorization.boundaryMap_loopMap`: it commutes with the boundary.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  (F : AInfinityFunctor A B)

/-- The sum over all ways to cut a path into blocks of the tensor product of their images. -/
def blockWord {X Y : Q.Obj} (t : Path X Y) : TensorAlgebra K (Arrows R) := blockSum F t pathWord

theorem blockWord_nil (X : Q.Obj) : blockWord F (.nil : Path X X) = 1 := rfl

theorem mul_blockSum {S : Type*} [Ring S] {X Y : Q.Obj} (t : Path X Y) (a : S)
    (H : Path (F.obj X) (F.obj Y) → S) : a * blockSum F t H = blockSum F t fun q => a * H q :=
  blockSum_map F (AddMonoidHom.mulLeft a) t H

theorem blockSum_mul {S : Type*} [Ring S] {X Y : Q.Obj} (t : Path X Y) (a : S)
    (H : Path (F.obj X) (F.obj Y) → S) : blockSum F t H * a = blockSum F t fun q => H q * a :=
  blockSum_map F (AddMonoidHom.mulRight a) t H

/-- The image of a path, its blocks sorted by the one that contains a marked arrow. -/
theorem blockWord_cons_comp {X Y Z W : Q.Obj} (p : Path X Y) (e : Y ⟶ Z) (s : Path Z W) :
    blockWord F ((p.cons e).comp s) = splitSum p fun _ a x => splitSum s fun _ u b =>
      blockWord F a * letter R _ _ (F.map ((x.cons e).comp u)) * blockWord F b := by
  have hne : ∀ {V : Q.Obj} (a : Path Z V), ((Path.nil.cons e).comp a).length ≠ 0 := fun a => by
    rw [Path.length_comp, Path.length_cons]; omega
  rw [blockWord, cons_comp, blockSum_comp F p _ (hne s)]
  refine splitSum_congr p fun V a x => ?_
  rw [splitSum_cons_comp, splitSum_nil, if_pos Path.length_nil, zero_add]
  refine splitSum_congr s fun U u b => ?_
  rw [if_neg (hne u), ← cons_comp]
  simp only [blockWord]
  rw [blockSum_mul, blockSum_mul]
  simp only [pathWord_comp, pathWord, mul_blockSum]

/-- **The map of bar constructions commutes with the differentials.** -/
theorem blockWord_bar {X Y : Q.Obj} (t : Path X Y) :
    (splitSum t fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
      (blockWord F a * letter R _ _ (blockSum F b B.μ) * blockWord F c)) =
    splitSum t fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
      blockWord F ((a.cons (muArrow A b)).comp c) := by
  let G : ∀ U V W Z : Q.Obj, Path X U → Path U V → Path V W → Path W Z → Path Z Y →
      TensorAlgebra K (Arrows R) := fun _ _ _ _ a d g h c =>
    ((shiftedSign (a.comp d)).negOnePow : ℤ) •
      (blockWord F a * letter R _ _ (F.map ((d.cons (muArrow A g)).comp h)) * blockWord F c)
  have h₂ : ∀ Z (a : Path X Z) W (g : Path Z W) (c : Path W Y),
      ((shiftedSign a).negOnePow : ℤ) • blockWord F ((a.cons (muArrow A g)).comp c) =
        splitSum a fun U a₁ d => splitSum c fun V h c₁ => G U Z W V a₁ d g h c₁ := by
    intro Z a W g c
    rw [blockWord_cons_comp]
    change DistribSMul.toAddMonoidHom _ _ _ = _
    rw [splitSum_map]
    refine splitSum_congr_mem a fun U a₁ d hd => ?_
    rw [splitSum_map, ← hd]
    rfl
  have h₁ : ∀ U (a : Path X U) Z (q : Path U Z) (c : Path Z Y),
      ((shiftedSign a).negOnePow : ℤ) •
        (blockWord F a * letter R _ _ (blockSum F q B.μ) * blockWord F c) =
        splitSum q fun V d q' => splitSum q' fun W g h => G U V W Z a d g h c := by
    intro U a Z q c
    let L : R.Hom (F.obj U) (F.obj Z) →+ TensorAlgebra K (Arrows R) :=
      (DistribSMul.toAddMonoidHom _ ((shiftedSign a).negOnePow : ℤ)).comp
        ((AddMonoidHom.mulRight (blockWord F c)).comp
          ((AddMonoidHom.mulLeft (blockWord F a)).comp (letter R _ _).toAddMonoidHom))
    change L (blockSum F q B.μ) = _
    rw [blockSum_mu, splitSum_map]
    refine splitSum_congr q fun V d q' => ?_
    rw [splitSum_map]
    refine splitSum_congr q' fun W g h => ?_
    rw [map_zsmul]
    exact (negOnePow_smul_smul _ _ _).trans (by rw [add_comm, ← shiftedSign_comp]; rfl)
  rw [splitSum_congr t fun U a r => splitSum_congr r fun Z q c => h₁ U a Z q c,
    splitSum_congr t fun Z a r => splitSum_congr r fun W g c => h₂ Z a W g c]
  exact (splitSum_reshape_middle t G).symm

theorem isArrowLinear_map {X Y : Q.Obj} : IsArrowLinear (F.map : Path X Y → _) :=
  fun _ _ _ p c f g s => by rw [F.map_add p (c • f) g s, F.map_smul p c f s]

theorem isArrowLinear_map_comp_left {X Y Z : Q.Obj} (u : Path Y Z) :
    IsArrowLinear fun x : Path X Y => F.map (x.comp u) := fun _ _ _ p c f g s => by
  beta_reduce
  simp only [Path.comp_assoc]
  exact (isArrowLinear_map F).map_combination p c f g (s.comp u)

theorem isArrowLinear_map_comp_right {X Y Z : Q.Obj} (x : Path X Y) :
    IsArrowLinear fun u : Path Y Z => F.map (x.comp u) := fun _ _ _ p c f g s => by
  beta_reduce
  simp only [← Path.comp_assoc, Path.comp_cons]
  exact (isArrowLinear_map F).map_combination (x.comp p) c f g s

theorem isArrowLinear_blockWord {X Y : Q.Obj} :
    IsArrowLinear (blockWord F : Path X Y → _) := fun _ _ _ p c f g s => by
  simp only [blockWord_cons_comp]
  rw [← splitSum_smul, ← splitSum_add]
  refine splitSum_congr p fun V a x => ?_
  rw [← splitSum_smul, ← splitSum_add]
  refine splitSum_congr s fun U u b => ?_
  rw [(isArrowLinear_map F).map_combination x c f g u, map_add, map_smul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc]

/-- The summand of the image of a closed path in which the block that contains the first arrow
begins with the end `x` of the path and ends with its non-empty beginning `u`. -/
def loopTerm {X Z W : Q.Obj} (x : Path Z X) (u : Path X W) (v : Path W Z) :
    TensorAlgebra K (Arrows R) :=
  if u.length = 0 then 0 else
    ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
      (letter R _ _ (F.map (x.comp u)) * blockWord F v)

/-- The image of a closed path. -/
def loopImage {X : Q.Obj} (t : Path X X) : TensorAlgebra K (Arrows R) :=
  splitSum t fun _ P x => splitSum P fun _ u v => loopTerm F x u v

theorem isArrowLinear_loopTerm_left {X Z W : Q.Obj} (x : Path Z X) (v : Path W Z) :
    IsArrowLinear fun u : Path X W => loopTerm F x u v := by
  refine IsArrowLinear.iteLength (fun _ _ _ p c f g s => ?_)
  rw [shiftedSign_comp _ v, shiftedSign_comp _ v, shiftedSign_comp _ v,
    shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
  exact (isArrowLinear_const_smul ((isArrowLinear_map_comp_right F x).map
    (LinearMap.mulRight K (blockWord F v) ∘ₗ letter R _ _)) _).map_combination p c f g s

theorem isArrowLinear_loopTerm_right {X Z W : Q.Obj} (x : Path Z X) (u : Path X W) :
    IsArrowLinear fun v : Path W Z => loopTerm F x u v := by
  by_cases h : u.length = 0
  · simp only [loopTerm, if_pos h]
    exact isArrowLinear_zero
  · refine fun _ _ _ p c f g s => ?_
    beta_reduce
    simp only [loopTerm, if_neg h, shiftedSign_comp u]
    rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
    exact (isArrowLinear_const_smul ((isArrowLinear_blockWord F).map
      (LinearMap.mulLeft K (letter R _ _ (F.map (x.comp u))))) _).map_combination p c f g s

theorem isArrowLinear_loopTerm_end {X Z W : Q.Obj} (u : Path X W) (v : Path W Z) :
    IsArrowLinear fun x : Path Z X => loopTerm F x u v := by
  by_cases h : u.length = 0
  · simp only [loopTerm, if_pos h]
    exact isArrowLinear_zero
  · refine fun _ _ _ p c f g s => ?_
    beta_reduce
    simp only [loopTerm, if_neg h]
    rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
    exact (isArrowLinear_const_smul ((isArrowLinear_map_comp_left F u).map
      (LinearMap.mulRight K (blockWord F v) ∘ₗ letter R _ _)) _).map_combination p c f g s

theorem isArrowLinear_loopImage {X : Q.Obj} : IsArrowLinear (loopImage F : Path X X → _) :=
  isArrowLinear_splitSum
    (fun _ x => isArrowLinear_splitSum (fun _ v => isArrowLinear_loopTerm_left F x v)
      (fun _ u => isArrowLinear_loopTerm_right F x u))
    fun _ P => isArrowLinear_splitSum_const P fun _ u v => isArrowLinear_loopTerm_end F u v

open Classical in
/-- The map of Hochschild chains, on tensors of arrows; it is zero on paths that are not closed. -/
def loopMap : TensorAlgebra K (Arrows Q) →ₗ[K] TensorAlgebra K (Arrows R) :=
  extend ⟨fun q => q.elim 0 fun ⟨X, Y, t⟩ =>
      if h : Y = X then loopImage F (h ▸ t : Path X X) else 0,
    fun X Y => by
      by_cases h : Y = X
      · subst h
        simp only [Option.elim_some, dif_pos]
        exact isArrowLinear_loopImage F
      · simp only [Option.elim_some, dif_neg h]
        exact isArrowLinear_zero⟩

theorem loopMap_pathWord {X : Q.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    loopMap F (pathWord t) = loopImage F t := by
  rcases t with _ | ⟨p, e⟩
  · exact absurd rfl ht
  · exact (extend_pathWord p e _).trans (by simp)

/-- The image of a closed path, sorted by the place of a marked arrow. -/
theorem loopImage_cons_comp {X Z W : Q.Obj} (u : Path X Z) (e : Z ⟶ W) (x : Path W X) :
    loopImage F ((u.cons e).comp x) =
      (splitSum x fun _ a r => splitSum r fun _ V y =>
          loopTerm F y ((u.cons e).comp a) V) +
      (splitSum u fun _ U V => splitSum x fun _ V' y =>
          loopTerm F y U ((V.cons e).comp V')) +
      splitSum u fun _ U r => splitSum r fun _ V y => loopTerm F ((y.cons e).comp x) U V := by
  rw [loopImage, splitSum_cons_comp]
  simp only [splitSum_cons_comp, splitSum_add]
  rw [splitSum_assoc u fun _ _ U V y => loopTerm F ((y.cons e).comp x) U V,
    splitSum_assoc x fun _ _ a V y => loopTerm F y ((u.cons e).comp a) V, splitSum_comm x u]
  abel

theorem shiftedSign_single {X Y : Q.Obj} (e : X ⟶ Y) :
    shiftedSign (Path.nil.cons e) = e.1 - 1 := by
  simp [shiftedSign, pathDeg]

theorem blockWord_mul_blockWord {X Y Z W X' Y' : Q.Obj} (a : Path X Y) (b : Path Z W)
    (c : Path X' Y') (H : Path (F.obj Z) (F.obj W) → TensorAlgebra K (Arrows R)) :
    blockWord F a * blockSum F b H * blockWord F c = blockSum F a fun q => blockSum F b fun q' =>
      blockSum F c fun q'' => pathWord q * H q' * pathWord q'' := by
  rw [blockWord, blockSum_mul, blockSum_mul]
  refine congrArg _ (funext fun q => ?_)
  rw [mul_blockSum, blockSum_mul]
  refine congrArg _ (funext fun q' => ?_)
  rw [blockWord, mul_blockSum]

theorem zsmul_blockSum {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y) (n : ℤ)
    (H : Path (F.obj X) (F.obj Y) → M) : n • blockSum F t H = blockSum F t fun q => n • H q :=
  blockSum_map F (DistribSMul.toAddMonoidHom M n) t H

theorem letter_blockSum {X Y : Q.Obj} {Z W : R.Obj} (t : Path X Y)
    (H : Path (F.obj X) (F.obj Y) → R.Hom Z W) :
    letter R Z W (blockSum F t H) = blockSum F t fun q => letter R Z W (H q) :=
  blockSum_map F (letter R Z W).toAddMonoidHom t H

/-- The parts of the boundary of the image of a closed path that avoid the block with the first
arrow. -/
theorem blockSum_blockTerm {X Z : Q.Obj} {Y : R.Obj} (f : Y ⟶ F.obj X) (v : Path X Z) :
    (blockSum F v fun q => splitSum q fun _ a r => splitSum r fun _ b c =>
      blockTerm B ((Path.nil.cons f).comp a) b c) =
    ((f.1 - 1).negOnePow : ℤ) • (letter R _ _ f.2.1 *
      splitSum v fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
        blockWord F ((a.cons (muArrow A b)).comp c)) := by
  let L : TensorAlgebra K (Arrows R) →+ TensorAlgebra K (Arrows R) :=
    (DistribSMul.toAddMonoidHom _ ((f.1 - 1).negOnePow : ℤ)).comp
      (AddMonoidHom.mulLeft (letter R _ _ f.2.1))
  have hL : ∀ y, L y = ((f.1 - 1).negOnePow : ℤ) • (letter R _ _ f.2.1 * y) := fun _ => rfl
  rw [← blockWord_bar, blockSum_splitSum_splitSum F v fun _ _ a b c =>
    blockTerm B ((Path.nil.cons f).comp a) b c]
  rw [← hL, splitSum_map]
  refine splitSum_congr v fun U a r => ?_
  rw [splitSum_map]
  refine splitSum_congr r fun V b c => ?_
  rw [map_zsmul, letter_blockSum, blockWord_mul_blockWord, hL, negOnePow_smul_smul, mul_blockSum,
    zsmul_blockSum]
  refine blockSum_congr F a fun q hq _ _ => ?_
  rw [mul_blockSum, zsmul_blockSum]
  refine congrArg _ (funext fun q' => ?_)
  rw [mul_blockSum, zsmul_blockSum]
  refine congrArg _ (funext fun q'' => ?_)
  rw [blockTerm, ← hq, pathWord_comp, pathWord, pathWord, one_mul, shiftedSign_comp,
    shiftedSign_single, add_comm]
  simp only [mul_assoc]

/-- The parts of the boundary of the image of a closed path that contain the block with the first
arrow. -/
theorem blockSum_wrapTerm {X Z : Q.Obj} (f : F.obj Z ⟶ F.obj X) (v : Path X Z) :
    (blockSum F v fun q => splitSum q fun _ c r => splitSum r fun _ V y =>
      wrapTerm B y ((Path.nil.cons f).comp c) V) =
    splitSum v fun _ c r => splitSum r fun _ V y =>
      ((shiftedSign y * (f.1 - 1 + shiftedSign (c.comp V))).negOnePow : ℤ) •
        (letter R _ _ (blockSum F y fun q => blockSum F c fun q' =>
          B.μ ((q.cons f).comp q')) * blockWord F V) := by
  rw [blockSum_splitSum_splitSum F v fun _ _ c V y => wrapTerm B y ((Path.nil.cons f).comp c) V]
  refine splitSum_congr v fun U c r => splitSum_congr r fun W V y => ?_
  simp only [blockSum_comm F V y]
  rw [blockSum_comm F c y, letter_blockSum, blockSum_mul, zsmul_blockSum]
  refine blockSum_congr F y fun q hq _ _ => ?_
  rw [letter_blockSum, blockSum_mul, zsmul_blockSum]
  refine blockSum_congr F c fun q' hq' _ _ => ?_
  rw [blockWord, mul_blockSum, zsmul_blockSum]
  refine blockSum_congr F V fun q'' hq'' _ _ => ?_
  rw [wrapTerm_of_pos B q _ q'' (by rw [Path.length_comp, Path.length_cons]; omega), ← cons_comp,
    hq, shiftedSign_comp, shiftedSign_comp, shiftedSign_comp, shiftedSign_single, hq', hq'',
    add_assoc]

/-- The boundary of one summand of the image of a closed path. -/
theorem boundaryMap_loopTerm {X Z W : Q.Obj} (x : Path Z X) (u : Path X W) (v : Path W Z) :
    boundaryMap B (loopTerm F x u v) =
      (if u.length = 0 then 0 else
        ((shiftedSign x * shiftedSign (u.comp v) + shiftedSign (x.comp u)).negOnePow : ℤ) •
          (letter R _ _ (F.map (x.comp u)) *
            splitSum v fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
              blockWord F ((a.cons (muArrow A b)).comp c))) +
      if u.length = 0 then 0 else
        ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
          splitSum v fun _ c r => splitSum r fun _ V y =>
            ((shiftedSign y * (shiftedSign (x.comp u) + shiftedSign (c.comp V))).negOnePow : ℤ) •
              (letter R _ _ (blockSum F y fun q => blockSum F c fun q' =>
                B.μ ((q.cons (mapArrow F (x.comp u))).comp q')) * blockWord F V) := by
  rw [loopTerm]
  split_ifs with hu
  · rw [map_zero, add_zero]
  have hf : (mapArrow F (x.comp u)).1 - 1 = shiftedSign (x.comp u) := by
    simp only [shiftedSign]; ring
  have h := blockSum_map F (boundaryMap B).toAddMonoidHom v
    fun q => pathWord ((Path.nil.cons (mapArrow F (x.comp u))).comp q)
  have hp : (blockSum F v fun q => pathWord ((Path.nil.cons (mapArrow F (x.comp u))).comp q)) =
      letter R _ _ (F.map (x.comp u)) * blockWord F v := by
    rw [blockWord, mul_blockSum]
    simp only [pathWord_comp, pathWord, one_mul]
  have hb : ∀ q : Path (F.obj W) (F.obj Z),
      boundaryMap B (pathWord ((Path.nil.cons (mapArrow F (x.comp u))).comp q)) =
        boundary B ((Path.nil.cons (mapArrow F (x.comp u))).comp q) := fun q =>
    boundaryMap_pathWord B _ (by rw [Path.length_comp, Path.length_cons]; omega)
  simp only [LinearMap.toAddMonoidHom_coe, hp, hb, boundary_nil_cons_comp, blockSum_add] at h
  rw [map_zsmul, h, blockSum_blockTerm, blockSum_wrapTerm, smul_add, negOnePow_smul_smul, hf]

theorem loopTerm_of_length_eq_zero {X Z W : Q.Obj} (x : Path Z X) {u : Path X W}
    (hu : u.length = 0) (v : Path W Z) : loopTerm F x u v = 0 :=
  if_pos hu

/-- The image of a summand of the boundary of a closed path, for a block that avoids the first
arrow. -/
theorem loopMap_blockTerm {X Z W : Q.Obj} (u : Path X Z) (v : Path Z W) (x : Path W X) :
    loopMap F (if u.length = 0 then 0 else blockTerm A u v x) =
      (splitSum x fun _ a r => splitSum r fun _ V y => if u.length = 0 then 0 else
        ((shiftedSign u).negOnePow : ℤ) • loopTerm F y ((u.cons (muArrow A v)).comp a) V) +
      (splitSum u fun _ U V => splitSum x fun _ V' y =>
        ((shiftedSign u).negOnePow : ℤ) • loopTerm F y U ((V.cons (muArrow A v)).comp V')) +
      splitSum u fun _ U r => splitSum r fun _ V y =>
        ((shiftedSign u).negOnePow : ℤ) • loopTerm F ((y.cons (muArrow A v)).comp x) U V := by
  by_cases hu : u.length = 0
  · have hz : ∀ {C : Q.Obj} (a : Path X C) (b : Path C Z), a.comp b = u → a.length = 0 :=
      fun a b h => Nat.le_zero.1 ((length_le_of_comp_eq h).trans hu.le)
    rw [if_pos hu, map_zero, splitSum_congr_mem u fun C U V h => splitSum_congr x fun _ V' y =>
        (congrArg _ (loopTerm_of_length_eq_zero F y (hz U V h) _)).trans (smul_zero _),
      splitSum_congr_mem u fun C U r h => splitSum_congr r fun _ V y =>
        (congrArg _ (loopTerm_of_length_eq_zero F _ (hz U r h) _)).trans (smul_zero _)]
    simp only [if_pos hu, splitSum_zero, add_zero]
  · simp only [if_neg hu]
    rw [blockTerm_eq, map_zsmul,
      loopMap_pathWord F _ (by rw [Path.length_comp, Path.length_cons]; omega),
      loopImage_cons_comp]
    change DistribSMul.toAddMonoidHom _ _ _ = _
    simp only [map_add, splitSum_map, DistribSMul.toAddMonoidHom_apply]

/-- The image of a closed path that begins with a marked arrow. -/
theorem loopImage_nil_cons_comp {X W : Q.Obj} (e : X ⟶ W) (v : Path W X) :
    loopImage F ((Path.nil.cons e).comp v) = splitSum v fun _ a r => splitSum r fun _ V y =>
      loopTerm F y ((Path.nil.cons e).comp a) V := by
  have h₀ : ∀ {C D : Q.Obj} (x : Path C D) (v : Path D C), loopTerm F x .nil v = 0 :=
    fun x v => if_pos Path.length_nil
  rw [loopImage_cons_comp, splitSum_nil, splitSum_nil, splitSum_nil]
  simp only [h₀, splitSum_zero, add_zero]

/-- The image of a summand of the boundary of a closed path, for a block that contains the first
arrow. -/
theorem loopMap_wrapTerm {X Z W : Q.Obj} (x : Path Z X) (u : Path X W) (v : Path W Z) :
    loopMap F (wrapTerm A x u v) = splitSum v fun _ a r => splitSum r fun _ V y =>
      if u.length = 0 then 0 else ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
        loopTerm F y ((Path.nil.cons (muArrow A (x.comp u))).comp a) V := by
  rw [wrapTerm_eq]
  by_cases hu : u.length = 0
  · simp only [if_pos hu, map_zero, splitSum_zero]
  · simp only [if_neg hu]
    rw [map_zsmul, loopMap_pathWord F _ (by rw [Path.length_comp, Path.length_cons]; omega),
      loopImage_nil_cons_comp]
    change DistribSMul.toAddMonoidHom _ _ _ = _
    simp only [splitSum_map, DistribSMul.toAddMonoidHom_apply]

/-- An operation on the images of some blocks after the one with the first arrow. -/
theorem splitSum_blockTerm {X : Q.Obj} (t : Path X X) :
    (splitSum t fun _ P x => splitSum P fun _ u v => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp v) + shiftedSign (x.comp u)).negOnePow : ℤ) •
        (letter R _ _ (F.map (x.comp u)) *
          splitSum v fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
            blockWord F ((a.cons (muArrow A b)).comp c))) =
    splitSum t fun _ u r => splitSum r fun _ v x => splitSum u fun _ U V =>
      splitSum x fun _ V' y =>
        ((shiftedSign u).negOnePow : ℤ) • loopTerm F y U ((V.cons (muArrow A v)).comp V') := by
  rw [splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr_mem u
      fun B U V h => splitSum_congr x fun C V' y =>
        show _ = ((shiftedSign (U.comp V)).negOnePow : ℤ) •
          loopTerm F y U ((V.cons (muArrow A v)).comp V') by rw [h],
    splitSum_reshape_middle t fun _ _ _ _ U V v V' y => ((shiftedSign (U.comp V)).negOnePow : ℤ) •
      loopTerm F y U ((V.cons (muArrow A v)).comp V'),
    splitSum_assoc t fun _ _ u v x => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp v) + shiftedSign (x.comp u)).negOnePow : ℤ) •
        (letter R _ _ (F.map (x.comp u)) *
          splitSum v fun _ a r => splitSum r fun _ b c => ((shiftedSign a).negOnePow : ℤ) •
            blockWord F ((a.cons (muArrow A b)).comp c))]
  refine splitSum_congr t fun B u s => splitSum_congr s fun C q y => ?_
  split_ifs with hu
  · simp only [loopTerm_of_length_eq_zero F _ hu, smul_zero, splitSum_zero]
  · let L : TensorAlgebra K (Arrows R) →+ TensorAlgebra K (Arrows R) :=
      (DistribSMul.toAddMonoidHom _ ((shiftedSign y * shiftedSign (u.comp q) +
        shiftedSign (y.comp u)).negOnePow : ℤ)).comp
          (AddMonoidHom.mulLeft (letter R _ _ (F.map (y.comp u))))
    have hL : ∀ w, L w = ((shiftedSign y * shiftedSign (u.comp q) +
        shiftedSign (y.comp u)).negOnePow : ℤ) • (letter R _ _ (F.map (y.comp u)) * w) :=
      fun _ => rfl
    rw [← hL, splitSum_map]
    refine splitSum_congr_mem q fun D a r ha => ?_
    rw [splitSum_map]
    refine splitSum_congr_mem r fun E b c hb => ?_
    rw [map_zsmul, hL, negOnePow_smul_smul, loopTerm, if_neg hu, negOnePow_smul_smul, ← ha, ← hb]
    refine congrArg (· • _) (negOnePow_eq_of_even ?_)
    simp only [shiftedSign_comp, shiftedSign_muArrow]
    exact ⟨0, by ring⟩

/-- The operations on blocks that contain the one with the first arrow, sorted by the part of the
path that they cover: it begins with the end `x` of the path and ends with its beginning `u`. -/
theorem splitSum_wrapTerm {X : Q.Obj} (t : Path X X) :
    (splitSum t fun _ P x => splitSum P fun _ u v => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
        splitSum v fun _ c r => splitSum r fun _ V y =>
          ((shiftedSign y * (shiftedSign (x.comp u) + shiftedSign (c.comp V))).negOnePow : ℤ) •
            (letter R _ _ (blockSum F y fun q => blockSum F c fun q' =>
              B.μ ((q.cons (mapArrow F (x.comp u))).comp q')) * blockWord F V)) =
    splitSum t fun _ u s => splitSum s fun _ V x => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ) •
        (letter R _ _ (blockSum F (x.comp u) B.μ) * blockWord F V) := by
  let G : ∀ B C D E : Q.Obj, Path X B → Path B C → Path C D → Path D E → Path E X →
      TensorAlgebra K (Arrows R) := fun _ _ _ _ u c V y x => if u.length = 0 then 0 else
    ((shiftedSign (y.comp x) * shiftedSign (u.comp (c.comp V))).negOnePow : ℤ) •
      (letter R _ _ (blockSum F y fun q => blockSum F c fun q' =>
        B.μ ((q.cons (mapArrow F (x.comp u))).comp q')) * blockWord F V)
  have h₁ : ∀ Z (P : Path X Z) (x : Path Z X) W (u : Path X W) (v : Path W Z),
      (if u.length = 0 then 0 else
        ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
          splitSum v fun _ c r => splitSum r fun _ V y =>
            ((shiftedSign y * (shiftedSign (x.comp u) + shiftedSign (c.comp V))).negOnePow : ℤ) •
              (letter R _ _ (blockSum F y fun q => blockSum F c fun q' =>
                B.μ ((q.cons (mapArrow F (x.comp u))).comp q')) * blockWord F V)) =
      splitSum v fun C c r => splitSum r fun D V y => G W C D Z u c V y x := by
    intro Z P x W u v
    by_cases hu : u.length = 0
    · simp only [G, if_pos hu, splitSum_zero]
    · simp only [G, if_neg hu]
      change DistribSMul.toAddMonoidHom _ _ _ = _
      rw [splitSum_map]
      refine splitSum_congr_mem v fun C c r hc => ?_
      rw [splitSum_map]
      refine splitSum_congr_mem r fun D V y hV => ?_
      rw [DistribSMul.toAddMonoidHom_apply, negOnePow_smul_smul, ← hc, ← hV]
      refine congrArg (· • _) (negOnePow_eq_of_even ?_)
      simp only [shiftedSign_comp]
      exact ⟨shiftedSign x * shiftedSign y, by ring⟩
  have h₂ : ∀ W (u : Path X W) D (V : Path W D) (x : Path D X), (if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ) •
        (letter R _ _ (blockSum F (x.comp u) B.μ) * blockWord F V)) =
      splitSum x fun E y x' => splitSum u fun C u' c => G C W D E u' c V y x' := by
    intro W u D V x
    split_ifs with hu
    · refine ((splitSum_congr x fun E y x' => ?_).trans (splitSum_zero x)).symm
      exact (splitSum_congr_mem u fun C u' c h => if_pos
        (Nat.le_zero.1 ((length_le_of_comp_eq h).trans hu.le))).trans (splitSum_zero u)
    · let L : R.Hom (F.obj D) (F.obj W) →+ TensorAlgebra K (Arrows R) :=
        (DistribSMul.toAddMonoidHom _ ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ)).comp
          ((AddMonoidHom.mulRight (blockWord F V)).comp (letter R _ _).toAddMonoidHom)
      change L _ = _
      rw [blockSum_comp F x u hu, splitSum_map]
      refine splitSum_congr_mem x fun E y x' hx => ?_
      rw [splitSum_map]
      refine splitSum_congr_mem u fun C u' c h => ?_
      simp only [G]
      split_ifs with hu'
      · exact map_zero L
      · subst hx h
        rw [← Path.comp_assoc u']
        rfl
  rw [splitSum_congr t fun Z P x => splitSum_congr P fun W u v => h₁ Z P x W u v,
    splitSum_congr t fun W u s => splitSum_congr s fun D V x => h₂ W u D V x,
    splitSum_reshape_right t G, splitSum_reshape_outer t G]

/-- The law of an A∞ functor on the part of a path that runs past its end: the operation of `A` is
applied before the end, across it, or after it. -/
theorem letter_blockSum_comp {X Z W : Q.Obj} (x : Path Z X) (u : Path X W) :
    letter R _ _ (blockSum F (x.comp u) B.μ) =
      (splitSum x fun _ d r => splitSum r fun _ g h => ((shiftedSign d).negOnePow : ℤ) •
        letter R _ _ (F.map (((d.cons (muArrow A g)).comp h).comp u))) +
      (splitSum x fun _ d r => splitSum u fun _ g h => if g.length = 0 then 0 else
        ((shiftedSign d).negOnePow : ℤ) •
          letter R _ _ (F.map ((d.cons (muArrow A (r.comp g))).comp h))) +
      splitSum u fun _ d r => splitSum r fun _ g h => if d.length = 0 then 0 else
        ((shiftedSign (x.comp d)).negOnePow : ℤ) •
          letter R _ _ (F.map (((x.comp d).cons (muArrow A g)).comp h)) := by
  rw [blockSum_mu]
  change (letter R _ _).toAddMonoidHom _ = _
  simp only [splitSum_comp, splitSum_add, ite_splitSum, map_add, splitSum_map,
    apply_ite (letter R (F.obj Z) (F.obj W)).toAddMonoidHom, map_zero, map_zsmul,
    LinearMap.toAddMonoidHom_coe, Path.comp_assoc]

/-- The operations on blocks that contain the one with the first arrow are the images of three
kinds of summands of the boundary: an operation after the first arrow, one before the end, and one
that contains the first arrow. -/
theorem splitSum_wrapTerm_eq {X : Q.Obj} (t : Path X X) :
    (splitSum t fun _ u s => splitSum s fun _ V x => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ) •
        (letter R _ _ (blockSum F (x.comp u) B.μ) * blockWord F V)) =
    (splitSum t fun _ u r => splitSum r fun _ v x => splitSum x fun _ a r' =>
      splitSum r' fun _ V y => if u.length = 0 then 0 else ((shiftedSign u).negOnePow : ℤ) •
        loopTerm F y ((u.cons (muArrow A v)).comp a) V) +
    (splitSum t fun _ u r => splitSum r fun _ v x => splitSum u fun _ U r' =>
      splitSum r' fun _ V y => ((shiftedSign u).negOnePow : ℤ) •
        loopTerm F ((y.cons (muArrow A v)).comp x) U V) +
    splitSum t fun _ P x => splitSum P fun _ u v => splitSum v fun _ a r =>
      splitSum r fun _ V y => if u.length = 0 then 0 else
        ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
          loopTerm F y ((Path.nil.cons (muArrow A (x.comp u))).comp a) V := by
  let T : ∀ {Z W : Q.Obj}, Path Z W → Path W Z → TensorAlgebra K (Arrows R) := fun p V =>
    letter R _ _ (F.map p) * blockWord F V
  let G₁ : ∀ C D E H : Q.Obj, Path X C → Path C D → Path D E → Path E H → Path H X →
      TensorAlgebra K (Arrows R) := fun _ _ _ _ u V d g h => if u.length = 0 then 0 else
    ((shiftedSign (d.comp (g.comp h)) * shiftedSign (u.comp V) + shiftedSign d).negOnePow : ℤ) •
      T (((d.cons (muArrow A g)).comp h).comp u) V
  let G₂ : ∀ C D E H : Q.Obj, Path X C → Path C D → Path D E → Path E H → Path H X →
      TensorAlgebra K (Arrows R) := fun _ _ _ _ g h V d r => if g.length = 0 then 0 else
    ((shiftedSign (d.comp r) * shiftedSign ((g.comp h).comp V) + shiftedSign d).negOnePow : ℤ) •
      T ((d.cons (muArrow A (r.comp g))).comp h) V
  let G₃ : ∀ C D E H : Q.Obj, Path X C → Path C D → Path D E → Path E H → Path H X →
      TensorAlgebra K (Arrows R) := fun _ _ _ _ d g h V x => if d.length = 0 then 0 else
    ((shiftedSign x * shiftedSign ((d.comp (g.comp h)).comp V) +
      shiftedSign (x.comp d)).negOnePow : ℤ) • T (((x.comp d).cons (muArrow A g)).comp h) V
  have h₀ : ∀ C (u : Path X C) D (V : Path C D) (x : Path D X),
      (if u.length = 0 then 0 else ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ) •
        (letter R _ _ (blockSum F (x.comp u) B.μ) * blockWord F V)) =
      (splitSum x fun E d r => splitSum r fun H g h => G₁ C D E H u V d g h) +
      (splitSum x fun H d r => splitSum u fun E g h => G₂ E C D H g h V d r) +
      splitSum u fun E d r => splitSum r fun H g h => G₃ E H C D d g h V x := by
    intro C u D V x
    have hz : ∀ {E : Q.Obj} (a : Path X E) (b : Path E C), a.comp b = u → u.length = 0 →
        a.length = 0 := fun a b h hu => Nat.le_zero.1 ((length_le_of_comp_eq h).trans hu.le)
    by_cases hu : u.length = 0
    · rw [if_pos hu, splitSum_congr x fun H d r => splitSum_congr_mem u fun E g h hg =>
          show G₂ E C D H g h V d r = 0 from if_pos (hz g h hg hu),
        splitSum_congr_mem u fun E d r hd => splitSum_congr r fun H g h =>
          show G₃ E H C D d g h V x = 0 from if_pos (hz d r hd hu)]
      simp only [G₁, if_pos hu, splitSum_zero, add_zero]
    · let L : TensorAlgebra K (Arrows R) →+ TensorAlgebra K (Arrows R) :=
        (DistribSMul.toAddMonoidHom _ ((shiftedSign x * shiftedSign (u.comp V)).negOnePow : ℤ)).comp
          (AddMonoidHom.mulRight (blockWord F V))
      have hL : ∀ (i : ℤ) w, L ((i.negOnePow : ℤ) • w) =
          ((shiftedSign x * shiftedSign (u.comp V) + i).negOnePow : ℤ) • (w * blockWord F V) :=
        fun i w => by
          rw [map_zsmul, add_comm, ← negOnePow_smul_smul]
          rfl
      rw [if_neg hu, letter_blockSum_comp]
      change L _ = _
      rw [map_add, map_add, splitSum_map, splitSum_map, splitSum_map]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · refine splitSum_congr_mem x fun E d r hd => ?_
        rw [splitSum_map]
        refine splitSum_congr_mem r fun H g h hg => ?_
        rw [hL, ← hd, ← hg]
        exact (if_neg hu).symm
      · refine splitSum_congr_mem x fun E d r hd => ?_
        rw [splitSum_map]
        refine splitSum_congr_mem u fun H g h hg => ?_
        subst hd hg
        rw [apply_ite L, map_zero, hL]
      · refine splitSum_congr_mem u fun E d r hd => ?_
        rw [splitSum_map]
        refine splitSum_congr_mem r fun H g h hg => ?_
        subst hg hd
        rw [apply_ite L, map_zero, hL]
  have hne : ∀ {C D E : Q.Obj} (u : Path X C) (e : C ⟶ D) (a : Path D E),
      ((u.cons e).comp a).length ≠ 0 := fun u e a => by
    rw [Path.length_comp, Path.length_cons]; omega
  rw [splitSum_congr t fun C u s => splitSum_congr s fun D V x => h₀ C u D V x]
  simp only [splitSum_add]
  rw [splitSum_reshape_outer t fun B C D E g h V d r => G₂ B C D E g h V d r,
    splitSum_reshape_left t fun B C D E d g h V x => G₃ B C D E d g h V x,
    splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr_mem u
      fun B U r' h₁ => splitSum_congr_mem r' fun C V y h₂ =>
        show ((shiftedSign u).negOnePow : ℤ) • loopTerm F ((y.cons (muArrow A v)).comp x) U V =
          ((shiftedSign (U.comp (V.comp y))).negOnePow : ℤ) •
            loopTerm F ((y.cons (muArrow A v)).comp x) U V by rw [h₂, h₁],
    splitSum_reshape_left t fun _ _ _ _ U V y v x =>
      ((shiftedSign (U.comp (V.comp y))).negOnePow : ℤ) •
        loopTerm F ((y.cons (muArrow A v)).comp x) U V,
    splitSum_congr t fun Z P x => splitSum_congr P fun W u v => splitSum_congr_mem v
      fun B a r h₁ => splitSum_congr_mem r fun C V y h₂ =>
        show (if u.length = 0 then 0 else
            ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
              loopTerm F y ((Path.nil.cons (muArrow A (x.comp u))).comp a) V) =
          if u.length = 0 then 0 else
            ((shiftedSign x * shiftedSign (u.comp (a.comp (V.comp y)))).negOnePow : ℤ) •
              loopTerm F y ((Path.nil.cons (muArrow A (x.comp u))).comp a) V by rw [h₂, h₁],
    splitSum_reshape_right t fun _ _ _ _ u a V y x => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp (a.comp (V.comp y)))).negOnePow : ℤ) •
        loopTerm F y ((Path.nil.cons (muArrow A (x.comp u))).comp a) V]
  refine (add_rotate _ _ _).symm.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · refine splitSum_congr t fun B u s => splitSum_congr s fun C v s₂ =>
      splitSum_congr s₂ fun D a r => splitSum_congr r fun E V y => ?_
    simp only [G₃, T]
    split_ifs with hu
    · rfl
    · rw [loopTerm, if_neg (hne u _ a), negOnePow_smul_smul, ← Path.comp_assoc y, Path.comp_cons]
      refine congrArg (· • _) (negOnePow_eq_of_even ?_)
      simp only [shiftedSign_comp, shiftedSign_muArrow]
      exact ⟨0, by ring⟩
  · refine splitSum_congr t fun B U s => splitSum_congr s fun C V s₂ =>
      splitSum_congr s₂ fun D y r => splitSum_congr r fun E v x => ?_
    simp only [G₁, T, loopTerm]
    split_ifs with hU
    · rw [smul_zero]
    · rw [negOnePow_smul_smul]
      refine congrArg (· • _) (negOnePow_eq_of_even ?_)
      simp only [shiftedSign_comp, shiftedSign_muArrow]
      exact ⟨-(shiftedSign U + shiftedSign V), by ring⟩
  · refine splitSum_congr t fun B u s => splitSum_congr s fun C a s₂ =>
      splitSum_congr s₂ fun D V s₃ => splitSum_congr s₃ fun E y x => ?_
    simp only [G₂, T]
    split_ifs with hu
    · rfl
    · rw [loopTerm, if_neg (by rw [Path.length_comp, Path.length_cons]; omega),
        negOnePow_smul_smul, ← cons_comp]
      refine congrArg (· • _) (negOnePow_eq_of_even ?_)
      simp only [shiftedSign_comp, shiftedSign_muArrow,
        show ∀ Z : Q.Obj, shiftedSign (Path.nil : Path Z Z) = 0 from fun _ => rfl]
      exact ⟨-(shiftedSign x * shiftedSign y), by ring⟩

/-- **The map of Hochschild chains of an A∞ functor commutes with the boundary**, on one closed
path. -/
theorem boundaryMap_loopImage {X : Q.Obj} (t : Path X X) :
    boundaryMap B (loopImage F t) = loopMap F (boundary A t) := by
  have hR : loopMap F (boundary A t) =
      (splitSum t fun _ u r => splitSum r fun _ v x =>
        loopMap F (if u.length = 0 then 0 else blockTerm A u v x)) +
      splitSum t fun _ P x => splitSum P fun _ u v => loopMap F (wrapTerm A x u v) := by
    rw [boundary_eq, map_add]
    change (loopMap F).toAddMonoidHom _ + (loopMap F).toAddMonoidHom _ = _
    simp only [splitSum_map, LinearMap.toAddMonoidHom_coe]
  have hL : boundaryMap B (loopImage F t) = splitSum t fun _ P x => splitSum P fun _ u v =>
      boundaryMap B (loopTerm F x u v) := by
    rw [loopImage]
    change (boundaryMap B).toAddMonoidHom _ = _
    simp only [splitSum_map, LinearMap.toAddMonoidHom_coe]
  rw [hL, hR]
  simp only [boundaryMap_loopTerm, loopMap_blockTerm, loopMap_wrapTerm, splitSum_add]
  rw [splitSum_blockTerm, splitSum_wrapTerm, splitSum_wrapTerm_eq]
  abel

end

end ChainFactorization
