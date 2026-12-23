/-
The leading terms of the Hochschild boundary and of the map of an A∞ functor.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.ChainMap
import Canon.Lemmas.ChainFactorization.HochschildInvariance.TensorHomotopy

/-!
# Leading terms

Up to shorter words, the Hochschild boundary applies the differential to single arrows and the map
of an A∞ functor applies its linear part to all arrows.

* `ChainFactorization.arrowD`, `ChainFactorization.arrowMap`: the differential and the linear part
  of an A∞ functor on arrows.
* `ChainFactorization.boundary_sub_mem`, `ChainFactorization.loopImage_sub_mem`: the statements.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  {M : Type*} [AddCommGroup M] [Module K M]

open Classical in
/-- A linear map on the sum of all morphism modules, given on homogeneous morphisms. -/
def ofArrows (φ : ∀ X Y n, Q.homDeg X Y n →ₗ[K] M) : Arrows Q →ₗ[K] M :=
  DirectSum.toModule K _ _ fun p => DirectSum.toModule K ℤ _ (φ p.1 p.2) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q.homDeg p.1 p.2))
      (Q.isInternal p.1 p.2)).symm.toLinearMap

theorem ofArrows_incl (φ : ∀ X Y n, Q.homDeg X Y n →ₗ[K] M) {X Y : Q.Obj} (e : X ⟶ Y) :
    ofArrows φ (arrowsIncl Q X Y e.2.1) = φ X Y e.1 e.2 := by
  classical
  rw [ofArrows, arrowsIncl, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (LinearEquiv.symm_apply_eq _).mpr
      (by erw [LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of] :
        e.2.1 = LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q.homDeg X Y)) (Q.isInternal X Y)
          (DirectSum.lof K ℤ (fun n => Q.homDeg X Y n) e.1 e.2)),
    DirectSum.toModule_lof]

/-- Linear maps on all morphisms agree if they agree on homogeneous ones. -/
theorem arrows_ext {f g : Arrows Q →ₗ[K] M}
    (h : ∀ (X Y : Q.Obj) (e : X ⟶ Y), f (arrowsIncl Q X Y e.2.1) = g (arrowsIncl Q X Y e.2.1)) :
    f = g := by
  classical
  refine DirectSum.linearMap_ext K fun p => LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ n, Q.homDeg p.1 p.2 n :=
    (Q.isInternal p.1 p.2).submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun x => (f ∘ₗ DirectSum.lof K _ (fun p : Q.Obj × Q.Obj => Q.Hom p.1 p.2) p) x =
      (g ∘ₗ DirectSum.lof K _ (fun p : Q.Obj × Q.Obj => Q.Hom p.1 p.2) p) x) hx
    (fun n x hx => h p.1 p.2 ⟨n, x, hx⟩) ?_ fun x y hx hy => ?_
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hx, hy]

variable (Q) in
/-- The sign of the suspended degree of an arrow. -/
def arrowSign : Arrows Q →ₗ[K] Arrows Q :=
  ofArrows fun X Y n => ((n - 1).negOnePow : ℤ) • (arrowsIncl Q X Y ∘ₗ (Q.homDeg X Y n).subtype)

theorem arrowSign_incl {X Y : Q.Obj} (e : X ⟶ Y) : arrowSign Q (arrowsIncl Q X Y e.2.1) =
    ((e.1 - 1).negOnePow : ℤ) • arrowsIncl Q X Y e.2.1 :=
  ofArrows_incl _ e

variable (A) in
/-- The differential of the morphisms. -/
def arrowD : Arrows Q →ₗ[K] Arrows Q :=
  ofArrows fun X Y n => arrowsIncl Q X Y ∘ₗ A.mu1 X Y n

theorem arrowD_incl {X Y : Q.Obj} (e : X ⟶ Y) :
    arrowD A (arrowsIncl Q X Y e.2.1) = arrowsIncl Q X Y (A.μ (Path.nil.cons e)) :=
  ofArrows_incl _ e

variable (F : AInfinityFunctor A B)

/-- The linear part of an A∞ functor. -/
def arrowMap : Arrows Q →ₗ[K] Arrows R :=
  ofArrows fun X Y n => arrowsIncl R (F.obj X) (F.obj Y) ∘ₗ
    { toFun f := F.map (Path.nil.cons ⟨n, f⟩)
      map_add' f g := F.map_add .nil f g .nil
      map_smul' c f := F.map_smul .nil c f .nil }

theorem arrowMap_incl {X Y : Q.Obj} (e : X ⟶ Y) : arrowMap F (arrowsIncl Q X Y e.2.1) =
    arrowsIncl R (F.obj X) (F.obj Y) (F.map (Path.nil.cons e)) :=
  ofArrows_incl _ e

/-- The differential of tensors of arrows. -/
abbrev wordD (A : AInfinityCategory Q) :
    TensorAlgebra K (Arrows Q) →ₗ[K] TensorAlgebra K (Arrows Q) :=
  letterMap (arrowSign Q) LinearMap.id (arrowD A)

theorem pathWord_mem_shortWords {X Y : Q.Obj} (t : Path X Y) {n : ℕ} (h : t.length < n) :
    pathWord t ∈ shortWords K (Arrows Q) n := by
  refine shortWords_mono h ?_
  clear h
  induction t with
  | nil => exact one_mem_shortWords 0
  | cons t e ih => exact mul_ι_mem ih _

theorem lettersMap_arrowSign {X Y : Q.Obj} (t : Path X Y) :
    lettersMap (arrowSign Q) (pathWord t) = ((shiftedSign t).negOnePow : ℤ) • pathWord t := by
  induction t with
  | nil => simp [pathWord, shiftedSign, pathDeg]
  | @cons Y Z t e ih =>
    rw [pathWord, map_mul, ih, letter, LinearMap.comp_apply, lettersMap_ι, arrowSign_incl,
      map_zsmul, smul_mul_smul_comm, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun i : ℤ => ((i.negOnePow : ℤ)) • _) ?_
    simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- A sum over the ways to cut a path is the last summand up to `S` if the others lie in `S`. -/
theorem splitSum_sub_last_mem (S : Submodule K M) {X Y : Q.Obj} (t : Path X Y)
    {G : ∀ U, Path X U → Path U Y → M}
    (h : ∀ U a b, a.comp b = t → b.length ≠ 0 → G U a b ∈ S) :
    splitSum t G - G Y t .nil ∈ S := by
  rcases t with _ | ⟨t, e⟩
  · rw [splitSum_nil, sub_self]
    exact zero_mem S
  · rw [splitSum_cons_last, add_sub_cancel_right]
    exact splitSum_mem S t fun U a b hab => h U a _ (congrArg (Path.cons · e) hab)
      (Nat.succ_ne_zero _)

/-- A sum over the ways to cut a path is the first summand up to `S` if the others lie in `S`. -/
theorem splitSum_sub_first_mem (S : Submodule K M) {X Y : Q.Obj} (t : Path X Y) :
    ∀ {G : ∀ U, Path X U → Path U Y → M},
      (∀ U a b, a.comp b = t → a.length ≠ 0 → G U a b ∈ S) → splitSum t G - G X .nil t ∈ S := by
  induction t with
  | nil =>
    intro G _
    rw [splitSum_nil, sub_self]
    exact zero_mem S
  | cons t e ih =>
    intro G h
    rw [splitSum_cons_last, add_sub_right_comm]
    exact add_mem (ih (G := fun U a b => G U a (b.cons e))
      fun U a b hab ha => h U a _ (congrArg (Path.cons · e) hab) ha)
      (h _ _ _ rfl (Nat.succ_ne_zero _))

theorem blockTerm_nil_eq_zero {X Z Y : Q.Obj} (u : Path X Z) (x : Path Z Y) :
    blockTerm A u .nil x = 0 := by
  rw [blockTerm, A.μ_nil, map_zero, mul_zero, zero_mul, smul_zero]

/-- The differential of bar constructions applies, up to shorter words, the differential to single
arrows. -/
theorem splitSum_blockTerm_sub_mem {X Y : Q.Obj} (t : Path X Y) :
    (splitSum t fun _ u r => splitSum r fun _ v x => blockTerm A u v x) - wordD A (pathWord t) ∈
      shortWords K (Arrows Q) t.length := by
  induction t with
  | nil =>
    rw [splitSum_nil, splitSum_nil, blockTerm_nil_eq_zero, pathWord, letterMap_one, sub_self]
    exact zero_mem _
  | @cons Y Z t e ih =>
    have h₁ : (splitSum (t.cons e) fun _ u r => splitSum r fun _ v x => blockTerm A u v x) =
        (splitSum t fun _ u r => splitSum r fun _ v x => blockTerm A u v x) * letter Q Y Z e.2.1 +
          splitSum t fun _ u r => blockTerm A u (r.cons e) .nil := by
      rw [splitSum_cons_last, splitSum_nil, blockTerm_nil_eq_zero, add_zero]
      simp only [splitSum_cons_last, splitSum_add]
      refine congrArg (· + _) ?_
      change _ = AddMonoidHom.mulRight (letter Q Y Z e.2.1) _
      simp only [splitSum_map, AddMonoidHom.mulRight_apply, blockTerm, pathWord, smul_mul_assoc,
        mul_assoc]
    have h₂ := splitSum_sub_last_mem (shortWords K (Arrows Q) (t.cons e).length) t
      (G := fun _ u r => blockTerm A u (r.cons e) .nil) fun U a b hab hb => by
        rw [blockTerm_eq]
        refine zsmul_mem (pathWord_mem_shortWords _ ?_) _
        rw [← hab]
        simp only [Path.length_comp, Path.length_cons, Path.length_nil]
        omega
    have h₃ : wordD A (pathWord (t.cons e)) = blockTerm A t (Path.nil.cons e) .nil +
        wordD A (pathWord t) * letter Q Y Z e.2.1 := by
      rw [pathWord, wordD, letterMap_mul, letter, LinearMap.comp_apply, letterMap_ι, arrowD_incl,
        lettersMap_id, lettersMap_arrowSign, blockTerm, pathWord, mul_one, smul_mul_assoc]
      rfl
    rw [h₁, h₃, add_comm (blockTerm A t _ _), add_sub_add_comm, ← sub_mul]
    exact add_mem (mul_ι_mem ih _) h₂

theorem exists_eq_cons_comp {X Y : Q.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    ∃ (Z : Q.Obj) (e : X ⟶ Z) (s : Path Z Y), t = (Path.nil.cons e).comp s := by
  induction t with
  | nil => exact absurd rfl ht
  | cons t e ih =>
    rcases t with _ | ⟨t, e'⟩
    · exact ⟨_, e, .nil, rfl⟩
    · obtain ⟨Z, e₀, s, hs⟩ := ih (Nat.succ_ne_zero _)
      exact ⟨Z, e₀, s.cons e, congrArg (Path.cons · e) hs⟩

/-- **The Hochschild boundary** applies, up to shorter words, the differential to single arrows. -/
theorem boundary_sub_mem {X : Q.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    boundary A t - wordD A (pathWord t) ∈ shortWords K (Arrows Q) t.length := by
  obtain ⟨Z, e, s, rfl⟩ := exists_eq_cons_comp t ht
  have hl : ((Path.nil.cons e).comp s).length = s.length + 1 := by
    rw [Path.length_comp, Path.length_cons, Path.length_nil, zero_add, add_comm]
  have hp : pathWord ((Path.nil.cons e).comp s) = letter Q X Z e.2.1 * pathWord s := by
    rw [pathWord_comp, pathWord, pathWord, one_mul]
  have h₁ : (splitSum s fun _ a r => splitSum r fun _ b c =>
      blockTerm A ((Path.nil.cons e).comp a) b c) = ((e.1 - 1).negOnePow : ℤ) •
        (letter Q X Z e.2.1 * splitSum s fun _ a r => splitSum r fun _ b c =>
          blockTerm A a b c) := by
    change _ = DistribSMul.toAddMonoidHom _ _ (AddMonoidHom.mulLeft (letter Q X Z e.2.1) _)
    simp only [splitSum_map, AddMonoidHom.coe_mulLeft, DistribSMul.toAddMonoidHom_apply,
      blockTerm, pathWord_comp, pathWord, one_mul, shiftedSign_comp, shiftedSign_single,
      ← negOnePow_smul_smul, mul_smul_comm, mul_assoc]
  have h₂ : wordD A (letter Q X Z e.2.1 * pathWord s) =
      ((e.1 - 1).negOnePow : ℤ) • (letter Q X Z e.2.1 * wordD A (pathWord s)) +
        letter Q X Z (A.μ (Path.nil.cons e)) * pathWord s := by
    rw [wordD, letterMap_mul, letter, LinearMap.comp_apply, letterMap_ι, arrowD_incl,
      lettersMap_id, lettersMap_ι, arrowSign_incl, map_zsmul, smul_mul_assoc]
    rfl
  rw [boundary_nil_cons_comp, hp, h₁, h₂, add_sub_add_comm, ← smul_sub, ← mul_sub, hl]
  refine add_mem (zsmul_mem (ι_mul_mem _ (splitSum_blockTerm_sub_mem s)) _) ?_
  have hmem : ∀ {U V : Q.Obj} (c : Path Z U) (W : Path U V) (y : Path V X),
      W.length < s.length → wrapTerm A y ((Path.nil.cons e).comp c) W ∈
        shortWords K (Arrows Q) (s.length + 1) := fun c W y hW => by
    rw [wrapTerm_eq]
    split_ifs
    · exact zero_mem _
    · refine zsmul_mem (pathWord_mem_shortWords _ ?_) _
      rw [Path.length_comp, Path.length_cons, Path.length_nil]
      omega
  have h₃ := splitSum_sub_first_mem (shortWords K (Arrows Q) (s.length + 1)) s
    (G := fun _ c r => splitSum r fun _ W y => wrapTerm A y ((Path.nil.cons e).comp c) W)
    fun U c r hc hc₀ => splitSum_mem _ r fun V W y hW => hmem c W y (by
      rw [← hc, ← hW, Path.length_comp, Path.length_comp]
      omega)
  have h₄ := splitSum_sub_last_mem (shortWords K (Arrows Q) (s.length + 1)) s
    (G := fun _ W y => wrapTerm A y ((Path.nil.cons e).comp .nil) W)
    fun V W y hW hy => hmem .nil W y (by
      rw [← hW, Path.length_comp]
      omega)
  have h₅ : wrapTerm A .nil ((Path.nil.cons e).comp .nil) s =
      letter Q X Z (A.μ (Path.nil.cons e)) * pathWord s := by
    rw [Path.comp_nil, wrapTerm_of_pos A _ (Path.nil.cons e) _ (Nat.succ_ne_zero _),
      show shiftedSign (.nil : Path X X) = 0 from rfl, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul, Path.nil_comp]
  rw [← h₅]
  simpa only [sub_add_sub_cancel] using add_mem h₃ h₄

theorem blockWord_cons {X Y Z : Q.Obj} (t : Path X Y) (e : Y ⟶ Z) :
    blockWord F (t.cons e) = splitSum t fun _ a b =>
      blockWord F a * letter R _ _ (F.map (b.cons e)) := by
  rw [blockWord, blockSum_cons]
  exact splitSum_congr t fun _ a b => (blockSum_mul F a _ _).symm

/-- The map of bar constructions applies, up to shorter words, the linear part to all arrows. -/
theorem blockWord_sub_mem {X Y : Q.Obj} (t : Path X Y) :
    blockWord F t - lettersMap (arrowMap F) (pathWord t) ∈ shortWords K (Arrows R) t.length := by
  refine path_induction (P := fun Y t => blockWord F t - lettersMap (arrowMap F) (pathWord t) ∈
    shortWords K (Arrows R) t.length) ?_ (fun Y Z t e ih => ?_) t
  · rw [blockWord_nil, pathWord, map_one, sub_self]
    exact zero_mem _
  · have h := splitSum_sub_last_mem (shortWords K (Arrows R) (t.length + 1)) t
      (G := fun _ a b => blockWord F a * letter R _ _ (F.map (b.cons e))) fun U a b hab hb => by
        have hl : a.length + 1 ≤ t.length := by
          rw [← hab, Path.length_comp]
          omega
        refine mul_ι_mem (shortWords_mono hl ?_) _
        have h₁ := add_mem (shortWords_succ _ (ih U a (length_le_of_comp_eq hab)))
          (lettersMap_mem (arrowMap F) (pathWord_mem_shortWords a (Nat.lt_succ_self _)))
        rwa [sub_add_cancel] at h₁
    have h₂ : lettersMap (arrowMap F) (pathWord (t.cons e)) =
        lettersMap (arrowMap F) (pathWord t) * letter R _ _ (F.map (Path.nil.cons e)) := by
      rw [pathWord, map_mul, letter, LinearMap.comp_apply, lettersMap_ι, arrowMap_incl]
      rfl
    have h₃ : (blockWord F t - lettersMap (arrowMap F) (pathWord t)) *
        letter R _ _ (F.map (Path.nil.cons e)) ∈ shortWords K (Arrows R) (t.length + 1) :=
      mul_ι_mem (ih Y t le_rfl) _
    rw [blockWord_cons, h₂, Path.length_cons]
    simpa only [sub_mul, sub_add_sub_cancel] using add_mem h h₃

/-- **The map of an A∞ functor** applies, up to shorter words, the linear part to all arrows. -/
theorem loopImage_sub_mem {X : Q.Obj} (t : Path X X) (ht : t.length ≠ 0) :
    loopImage F t - lettersMap (arrowMap F) (pathWord t) ∈
      shortWords K (Arrows R) t.length := by
  obtain ⟨Z, e, s, rfl⟩ := exists_eq_cons_comp t ht
  have hl : ((Path.nil.cons e).comp s).length = s.length + 1 := by
    rw [Path.length_comp, Path.length_cons, Path.length_nil, zero_add, add_comm]
  have hp : lettersMap (arrowMap F) (pathWord ((Path.nil.cons e).comp s)) =
      letter R _ _ (F.map (Path.nil.cons e)) * lettersMap (arrowMap F) (pathWord s) := by
    rw [pathWord_comp, pathWord, pathWord, one_mul, map_mul, letter, LinearMap.comp_apply,
      lettersMap_ι, arrowMap_incl]
    rfl
  have hmem : ∀ {U V : Q.Obj} (a : Path Z U) (W : Path U V) (y : Path V X),
      W.length < s.length → loopTerm F y ((Path.nil.cons e).comp a) W ∈
        shortWords K (Arrows R) (s.length + 1) := fun a W y hW => by
    rw [loopTerm]
    split_ifs
    · exact zero_mem _
    · refine zsmul_mem (ι_mul_mem _ (shortWords_mono hW ?_)) _
      have h := add_mem (shortWords_succ _ (blockWord_sub_mem F W))
        (lettersMap_mem (arrowMap F) (pathWord_mem_shortWords W (Nat.lt_succ_self _)))
      rwa [sub_add_cancel] at h
  have h₃ := splitSum_sub_first_mem (shortWords K (Arrows R) (s.length + 1)) s
    (G := fun _ a r => splitSum r fun _ W y => loopTerm F y ((Path.nil.cons e).comp a) W)
    fun U a r ha ha₀ => splitSum_mem _ r fun V W y hW => hmem a W y (by
      rw [← ha, ← hW, Path.length_comp, Path.length_comp]
      omega)
  have h₄ := splitSum_sub_last_mem (shortWords K (Arrows R) (s.length + 1)) s
    (G := fun _ W y => loopTerm F y ((Path.nil.cons e).comp .nil) W)
    fun V W y hW hy => hmem .nil W y (by
      rw [← hW, Path.length_comp]
      omega)
  have h₅ : loopTerm F .nil ((Path.nil.cons e).comp .nil) s =
      letter R _ _ (F.map (Path.nil.cons e)) * blockWord F s := by
    have he : (Path.nil.cons e).length ≠ 0 := Nat.succ_ne_zero _
    rw [Path.comp_nil, loopTerm, if_neg he,
      show shiftedSign (.nil : Path X X) = 0 from rfl, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul, Path.nil_comp]
  have h₆ : letter R _ _ (F.map (Path.nil.cons e)) *
      (blockWord F s - lettersMap (arrowMap F) (pathWord s)) ∈
        shortWords K (Arrows R) (s.length + 1) := ι_mul_mem _ (blockWord_sub_mem F s)
  rw [mul_sub, ← h₅] at h₆
  rw [loopImage_nil_cons_comp, hp, hl]
  simpa only [sub_add_sub_cancel] using add_mem (add_mem h₃ h₄) h₆

end

end ChainFactorization
