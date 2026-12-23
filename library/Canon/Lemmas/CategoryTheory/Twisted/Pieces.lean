/-
Unions of twisted direct sums with a closed morphism.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Rank
import Canon.Lemmas.CategoryTheory.Twisted.SumsUnion

/-!
# Unions with the summands of a twisted direct sum

Let `a : U ⟶ Y` be a closed morphism of twisted direct sums and `X` a twisted direct sum whose twist
lowers a rank.  If the unions of `a` with the summands of `X` induce quasi-isomorphisms on
morphisms, so does the union of `a` with `X`.

## Main results

* `CategoryTheory.Twisted.HasRank.tensor`: the rank of a union.
* `CategoryTheory.Twisted.isHomologyIso_leftComp_union`,
  `CategoryTheory.Twisted.isHomologyIso_rightComp_union`
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
  DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

namespace Sums

/-- The inclusion of a summand. -/
def incl (X : Sums.{t} R C) (i : X.ι) : of (X.obj i) ⟶ X :=
  ⟨diag (U := of (X.obj i)) (fun _ => i) fun _ => 𝟙 (X.obj i),
    matDeg_le_bounded 0 (diag_mem fun _ => id_mem _)⟩

/-- The projection to a summand. -/
def proj (X : Sums.{t} R C) (i : X.ι) : X ⟶ of (X.obj i) :=
  ⟨fun j => single (of (X.obj i)) PUnit.unit (one X j i), matDeg_le_bounded 0 fun j =>
    single_apply_mem (Y := of (X.obj i)) (one_mem j i)⟩

theorem mul_proj_apply {Z : C} {X : Sums.{t} R C} (i : X.ι) (x : Row Z X) :
    mul (proj X i).1 x PUnit.unit = x i :=
  lift_ext (F := DirectSum.component R PUnit (fun _ => Z ⟶ X.obj i) PUnit.unit ∘ₗ mul (proj X i).1)
    (G := DirectSum.component R X.ι _ i) (fun j a => by
      refine (congrArg (fun y => y PUnit.unit) (mul_single (proj X i).1 j a)).trans ?_
      refine (congrArg (a ≫ ·) (single_apply_self (Y := of (X.obj i)) PUnit.unit
        (one X j i))).trans ?_
      change a ≫ one X j i = single X j a i
      by_cases h : i = j
      · subst h
        rw [one, single_apply_self, single_apply_self, Category.comp_id]
      · rw [one, single_apply_of_ne h, single_apply_of_ne h, Limits.comp_zero]) x

theorem d_proj (X : Sums.{t} R C) (i : X.ι) : d X (of (X.obj i)) (proj X i) = 0 :=
  Subtype.ext (funext fun j => (rowD_single (Y := of (X.obj i)) _ _).trans
    ((congrArg _ (congrArg (fun f => f.1 j i) (d_id X))).trans (map_zero _)))

end Sums

namespace Twisted

open Sums

variable [DGSymmetricMonoidalCategory R C] {U X Y Z : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ}

theorem HasRank.tensor {s : Y.obj.ι → ℕ} (hX : X.HasRank r) (hY : Y.HasRank s) :
    HasRank (tensorObj X Y) fun i : X.obj.ι × Y.obj.ι => r i.1 + s i.2 := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have h₁ : rowTensor X.obj Y.obj (X.twist.1 i) (one Y.obj k) (j, l) = 0 := by
    rw [rowTensor_apply]
    by_cases hl : l = k
    · subst hl
      rw [hX i j (by simpa using h), map_zero, LinearMap.zero_apply]
    · rw [one, single_apply_of_ne hl, map_zero]
  have h₂ : rowTensor X.obj Y.obj (one X.obj i) (Y.twist.1 k) (j, l) = 0 := by
    rw [rowTensor_apply]
    by_cases hj : j = i
    · subst hj
      rw [hY k l (by simpa using h), map_zero]
    · rw [one, single_apply_of_ne hj, map_zero, LinearMap.zero_apply]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)

section Summand

omit [DGSymmetricMonoidalCategory R C]

variable (X) in
/-- The inclusion of a summand, which need not be closed. -/
def summandIncl (i : X.obj.ι) : of R (X.obj.obj i) ⟶ X := Sums.incl X.obj i

theorem summandIncl_mem (i : X.obj.ι) : summandIncl X i ∈ homDeg (of R (X.obj.obj i)) X 0 :=
  diag_mem (U := Sums.of (X.obj.obj i)) fun _ => id_mem _

theorem d_summandIncl_apply (i : X.obj.ι) :
    (d _ _ (summandIncl X i)).1 PUnit.unit = X.twist.1 i := by
  have h : d (Sums.of (X.obj.obj i)) X.obj (Sums.incl X.obj i) = 0 :=
    Subtype.ext (funext (rowD_diag (U := Sums.of (X.obj.obj i)) fun _ => d_id _))
  have h' := diff_ofObj (Sums.of (X.obj.obj i)) X (Sums.incl X.obj i)
  rw [h, zero_add] at h'
  exact (congrArg (fun g => g.1 PUnit.unit) h').trans (one_mul X.twist.1 i)

end Summand

variable (X Y) in
/-- The inclusion of the union with a summand. -/
def inclTensor (i : X.obj.ι) : tensorObj Y (of R (X.obj.obj i)) ⟶ tensorObj Y X :=
  tensorHom (𝟙 Y) (summandIncl X i)

theorem inclTensor_mem (i : X.obj.ι) : inclTensor X Y i ∈ homDeg _ _ 0 := by
  simpa only [add_zero] using! tensorHom_mem (id_mem Y) (summandIncl_mem i)

theorem inclTensor_comp_apply (i : X.obj.ι) (f : tensorObj Y X ⟶ Z) (j : Y.obj.ι) :
    (inclTensor X Y i ≫ f).1 (j, PUnit.unit) = f.1 (j, i) := by
  have h : (inclTensor X Y i).1 (j, PUnit.unit) = one (Y.obj.tensor X.obj) (j, i) :=
    (rowTensor_single (U := Y.obj) (V := X.obj) j (𝟙 _) i (𝟙 _)).trans
      (congrArg (single (Y.obj.tensor X.obj) (j, i)) (tensorHom_id _ _))
  exact (congrArg (mul f.1) h).trans (one_mul f.1 (j, i))

theorem d_inclTensor_apply (i : X.obj.ι) (j : Y.obj.ι) :
    (d _ _ (inclTensor X Y i)).1 (j, PUnit.unit) =
      rowTensor Y.obj X.obj (one Y.obj j) (X.twist.1 i) := by
  rw [inclTensor, d_tensorHom _ (id_mem Y), d_id, map_zero, LinearMap.zero_apply, zero_add,
    Int.negOnePow_zero, one_smul, ← d_summandIncl_apply]
  rfl

theorem isProduct_tensor (hX : X.HasRank r) (Y Z : Twisted R (Sums.{t} R C)) :
    (GComplex.hom (tensorObj Y X) Z).IsProduct r
      (fun i => GComplex.hom (tensorObj Y (of R (X.obj.obj i))) Z)
      (fun i => Linear.leftComp R Z (inclTensor X Y i)) where
  mem hf i := comp_mem_of_left (inclTensor_mem i) hf
  eq_zero {n f} hf h := Subtype.ext (funext fun i =>
    (inclTensor_comp_apply i.2 f i.1).symm.trans
      (congrArg (fun g => g.1 (i.1, PUnit.unit)) (h i.2)))
  exists_mem {n f} hf :=
    let g : tensorObj Y X ⟶ Z := ⟨fun i => (f i.2).1 (i.1, PUnit.unit),
      matDeg_le_bounded n fun i => hf i.2 (i.1, PUnit.unit)⟩
    ⟨g, fun i => hf i.2 (i.1, PUnit.unit), fun i => Subtype.ext (funext fun j =>
      inclTensor_comp_apply i g j.1)⟩
  ev_d {n f} i hf h := by
    have h₀ : d _ _ (inclTensor X Y i) ≫ f = 0 := Subtype.ext (funext fun j => row_ext fun k => by
      refine (congrArg (fun x => mul f.1 x k) (d_inclTensor_apply i j.1)).trans
        (mul_apply_eq_zero fun l => ?_)
      refine (le_or_gt (r i) (r l.2)).imp (fun h' => ?_) fun h' => ?_
      · refine (rowTensor_apply (one Y.obj j.1) (X.twist.1 i) l.1 l.2).trans ?_
        rw [hX i l.2 h', map_zero]
        rfl
      · exact (congrArg (fun x => x k) (inclTensor_comp_apply l.2 f l.1)).symm.trans
          (congrArg (fun g => g.1 (l.1, PUnit.unit) k) (h l.2 h')))
    refine Eq.symm ((d_comp (inclTensor X Y i) hf).trans ?_)
    rw [h₀, smul_zero, add_zero]
    rfl

/-- **Unions with the summands, on the left.** If composition with the unions of `a` with the
summands of `X` is a quasi-isomorphism on the morphisms to `Z`, so is composition with the union of
`a` with `X`. -/
theorem isHomologyIso_leftComp_union (hX : X.HasRank r) {a : U ⟶ Y} (ha : closedDegZero _ a)
    (h : ∀ i, IsHomologyIso (d (tensorObj Y (of R (X.obj.obj i))) Z)
      (d (tensorObj U (of R (X.obj.obj i))) Z) (Linear.leftComp R Z (tensorHom a (𝟙 _)))) :
    IsHomologyIso (d (tensorObj Y X) Z) (d (tensorObj U X) Z)
      (Linear.leftComp R Z (tensorHom a (𝟙 X))) := by
  have ha' (V : Twisted R (Sums.{t} R C)) : closedDegZero _ (tensorHom a (𝟙 V)) :=
    closedDegZero_tensorHom ha ((closedDegZero _).id_mem V)
  refine (isProduct_tensor hX Y Z).isHomologyIso (isProduct_tensor hX U Z)
    (fun hf => comp_mem_of_left (ha' X).1 hf)
    (LinearMap.ext fun f => (d_comp_of_left (ha' X) f).symm)
    (fun i _ _ hf => comp_mem_of_left (ha' _).1 hf) (fun i f _ => ?_) h
  simp only [Linear.leftComp_apply, inclTensor, ← Category.assoc]
  rw [tensorHom_comp_of_left _ _ _ (id_mem U), tensorHom_comp_of_left _ _ _ ha.1]
  simp only [Category.id_comp, Category.comp_id]

section Summand

omit [DGSymmetricMonoidalCategory R C]

theorem diff_ofObj_right {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    [ChainDGCategory R C] (X : Twisted R C) (Z : C) {f : X.obj ⟶ Z} (hf : f ∈ homDeg X.obj Z 0) :
    diff X (ofObj R C Z) f = d X.obj Z f - X.twist ≫ f :=
  (diff_apply (Y := ofObj R C Z) hf).trans (congrArg₂ (· - ·)
    (add_eq_left.2 (Limits.comp_zero (C := C))) (by rw [Int.negOnePow_zero, one_smul]; rfl))

variable (X) in
/-- The projection to a summand, which need not be closed. -/
def proj (i : X.obj.ι) : X ⟶ of R (X.obj.obj i) := Sums.proj X.obj i

theorem proj_mem (i : X.obj.ι) : proj X i ∈ homDeg X (of R (X.obj.obj i)) 0 :=
  fun j => single_apply_mem (Y := Sums.of (X.obj.obj i)) (one_mem j i)

theorem d_proj_apply (i j : X.obj.ι) :
    (d _ _ (proj X i)).1 j PUnit.unit = -X.twist.1 j i := by
  have h := diff_ofObj_right X (Sums.of (X.obj.obj i)) (f := Sums.proj X.obj i) (proj_mem i)
  rw [Sums.d_proj, zero_sub] at h
  exact (congrArg (fun g => g.1 j PUnit.unit) h).trans
    (congrArg Neg.neg (mul_proj_apply i (X.twist.1 j)))

end Summand

variable (X Y) in
/-- The projection to the union with a summand. -/
def projTensor (i : X.obj.ι) : tensorObj Y X ⟶ tensorObj Y (of R (X.obj.obj i)) :=
  tensorHom (𝟙 Y) (proj X i)

theorem projTensor_mem (i : X.obj.ι) : projTensor X Y i ∈ homDeg _ _ 0 := by
  simpa only [add_zero] using! tensorHom_mem (id_mem Y) (proj_mem i)

theorem projTensor_apply (i j : X.obj.ι) (k l : Y.obj.ι) :
    (projTensor X Y i).1 (k, j) (l, PUnit.unit) = one (Y.obj.tensor X.obj) (k, j) (l, i) := by
  refine (rowTensor_apply (one Y.obj k) ((proj X i).1 j) l PUnit.unit).trans ?_
  refine (congrArg (tensorHom (one Y.obj k l)) (single_apply_self (Y := Sums.of (X.obj.obj i)) _
    (one X.obj j i))).trans ((rowTensor_apply (one Y.obj k) (one X.obj j) l i).symm.trans ?_)
  exact congrArg (fun f : Y.obj.tensor X.obj ⟶ Y.obj.tensor X.obj => f.1 (k, j) (l, i))
    (tensorHom_id Y.obj X.obj)

theorem mul_projTensor_apply {Z : C} (i : X.obj.ι) (x : Row Z (Y.obj.tensor X.obj)) (k : Y.obj.ι) :
    mul (projTensor X Y i).1 x (k, PUnit.unit) = x (k, i) := by
  refine lift_ext (F := DirectSum.component R (Y.obj.ι × PUnit) _ (k, PUnit.unit) ∘ₗ
    mul (projTensor X Y i).1) (G := DirectSum.component R (Y.obj.ι × X.obj.ι) _ (k, i))
    (fun j a => ?_) x
  refine (congrArg (fun y => y (k, PUnit.unit)) (mul_single (projTensor X Y i).1 j a)).trans ?_
  refine (congrArg (a ≫ ·) (projTensor_apply i j.2 j.1 k)).trans ?_
  exact congrArg (fun y => y (k, i)) ((precomp_single (Y := Y.obj.tensor X.obj) a j (𝟙 _)).trans
    (congrArg _ (Category.comp_id a)))

theorem d_projTensor_apply (i j : X.obj.ι) (k l : Y.obj.ι) :
    (d _ _ (projTensor X Y i)).1 (k, j) (l, PUnit.unit) =
      -tensorHom (one Y.obj k l) (X.twist.1 j i) := by
  have h : d _ _ (projTensor X Y i) = tensorHom (𝟙 Y) (d _ _ (proj X i)) := by
    rw [projTensor, d_tensorHom _ (id_mem Y), d_id, map_zero, LinearMap.zero_apply, zero_add,
      Int.negOnePow_zero, one_smul]
  refine (congrArg (fun f => f.1 (k, j) (l, PUnit.unit)) h).trans ?_
  refine (rowTensor_apply (one Y.obj k) ((d _ _ (proj X i)).1 j) l PUnit.unit).trans ?_
  exact (congrArg (tensorHom (one Y.obj k l)) (d_proj_apply i j)).trans (map_neg _ _)

theorem isSum_tensor (hX : X.HasRank r) (Y : Twisted R (Sums.{t} R C)) (W : C) :
    (GComplex.hom (of R W) (tensorObj Y X)).IsSum r
      (fun i => GComplex.hom (of R W) (tensorObj Y (of R (X.obj.obj i))))
      (fun i => Linear.rightComp R (of R W) (projTensor X Y i)) where
  eq_zero {f} hf := Subtype.ext (funext fun _ => row_ext fun j =>
    (mul_projTensor_apply j.2 (f.1 PUnit.unit) j.1).symm.trans
      (congrArg (fun g => g.1 PUnit.unit (j.1, PUnit.unit)) (hf j.2)))
  finite f := by
    refine ((DFinsupp.finite_support (f.1 PUnit.unit)).image _root_.Prod.snd).subset fun i hi => ?_
    by_contra h
    refine hi (Subtype.ext (funext fun _ => row_ext fun k => ?_))
    exact (mul_projTensor_apply i (f.1 PUnit.unit) k.1).trans (not_not.1 fun h' =>
      h ⟨(k.1, i), h', rfl⟩)
  exists_eq {y} hy := by
    classical
    have hs : {k : Y.obj.ι × X.obj.ι | (y k.2).1 PUnit.unit (k.1, PUnit.unit) ≠ 0}.Finite := by
      refine Set.Finite.subset (s := ⋃ i ∈ {i | y i ≠ 0}, (fun k : Y.obj.ι × PUnit => (k.1, i)) ''
        {k | (y i).1 PUnit.unit k ≠ 0}) (hy.biUnion fun i _ =>
          (DFinsupp.finite_support ((y i).1 PUnit.unit)).image _) fun k hk => Set.mem_iUnion₂.2 ?_
      exact ⟨k.2, fun h => hk (by rw [h]; rfl), (k.1, PUnit.unit), hk, rfl⟩
    let x : Row W (Y.obj.tensor X.obj) := DFinsupp.mk hs.toFinset fun k =>
      (y k.1.2).1 PUnit.unit (k.1.1, PUnit.unit)
    refine ⟨⟨_, mem_bounded x⟩, fun i => Subtype.ext (funext fun _ => row_ext fun k => ?_)⟩
    refine (mul_projTensor_apply i x k.1).trans ((DFinsupp.mk_apply : x (k.1, i) = _).trans ?_)
    exact ite_eq_left_iff.2 fun h => Eq.symm (not_not.1 fun h' => h (hs.mem_toFinset.2 h'))
  ev_d i f h := by
    have h₀ : f ≫ d _ _ (projTensor X Y i) = 0 := Subtype.ext (funext fun _ => row_ext fun l => by
      refine mul_apply_eq_zero fun k => (lt_or_ge (r i) (r k.2)).imp (fun h' => ?_) fun h' => ?_
      · exact (mul_projTensor_apply k.2 (f.1 PUnit.unit) k.1).symm.trans
          (congrArg (fun g => g.1 PUnit.unit (k.1, PUnit.unit)) (h k.2 h'))
      · refine (d_projTensor_apply i k.2 k.1 l.1).trans ?_
        rw [hX k.2 i h', map_zero, neg_zero]
        rfl)
    refine Eq.symm ((d_comp f (projTensor_mem i)).trans ?_)
    rw [h₀, zero_add, Int.negOnePow_zero, one_smul]
    rfl

/-- **Unions with the summands, on the right.** If composition with the unions of `a` with the
summands of `X` is a quasi-isomorphism on the morphisms from the summands of `W`, composition with
the union of `a` with `X` is one on the morphisms from `W`. -/
theorem isHomologyIso_rightComp_union {W : Twisted R (Sums.{t} R C)} {s : W.obj.ι → ℕ}
    (hW : W.HasRank s) (hX : X.HasRank r) {a : U ⟶ Y} (ha : closedDegZero _ a)
    (h : ∀ i j, IsHomologyIso (d (of R (W.obj.obj i)) (tensorObj U (of R (X.obj.obj j))))
      (d (of R (W.obj.obj i)) (tensorObj Y (of R (X.obj.obj j))))
        (Linear.rightComp R _ (tensorHom a (𝟙 _)))) :
    IsHomologyIso (d W (tensorObj U X)) (d W (tensorObj Y X))
      (Linear.rightComp R W (tensorHom a (𝟙 X))) := by
  have ha' (V : Twisted R (Sums.{t} R C)) : closedDegZero _ (tensorHom a (𝟙 V)) :=
    closedDegZero_tensorHom ha ((closedDegZero _).id_mem V)
  refine isHomologyIso_rightComp hW (ha' X) fun i => (isSum_tensor hX U _).isHomologyIso
    (isSum_tensor hX Y _) (LinearMap.ext fun f => (d_comp_of_right f (ha' X)).symm)
    (fun j f _ => ?_) (h i)
  simp only [Linear.rightComp_apply, projTensor, Category.assoc]
  rw [tensorHom_comp_of_left _ _ _ (id_mem U), tensorHom_comp_of_left _ _ _ ha.1]
  simp only [Category.id_comp, Category.comp_id]

end Twisted

end CategoryTheory

end
