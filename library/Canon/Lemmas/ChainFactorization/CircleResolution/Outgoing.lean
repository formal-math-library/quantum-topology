/-
Morphisms to the union with the twisted complex of cyclic words.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Arrow
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor

/-!
# Cyclic words as a model of an outgoing circle, in twisted complexes

The closed morphism from the twisted complex of cyclic words to the circle induces
quasi-isomorphisms on the morphisms from objects without circles, also beside every other object.

* `ChainFactorization.CircleResolution.isHomologyIso_rightComp_annuli`
-/

universe t w v u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau DerivedExtension
  AnnulusFreeness ClosedSector

section Rows

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] (Z : C)

/-- A row as a morphism. -/
def rowHom (T : Sums.{t} R C) : Sums.Row Z T ≃ₗ[R] (Sums.of Z ⟶ T) where
  toFun r := ⟨fun _ => r, Sums.mem_bounded r⟩
  invFun f := f.1 PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Composition with a morphism from a twisted direct sum to a direct sum, on rows. -/
theorem isHomologyIso_rightComp_of_rows {T T' : Twisted R (Sums.{t} R C)} (hT' : T'.twist = 0)
    (g : T ⟶ T') {δ : Sums.Mat T.obj T.obj} (hδ : T.twist.1 = δ)
    (h : IsHomologyIso (Sums.rowD Z T.obj + Sums.mul δ) (Sums.rowD Z T'.obj) (Sums.mul g.1)) :
    IsHomologyIso (ChainDGCategory.d (Twisted.of R Z) T) (ChainDGCategory.d (Twisted.of R Z) T')
      (Linear.rightComp R (Twisted.of R Z) g) := by
  subst hδ
  exact h.conj (rowHom Z T.obj).symm (rowHom Z T'.obj).symm
    (fun f => congrArg (fun g => g.1 PUnit.unit) (Twisted.diff_ofObj (Sums.of Z) T f))
    (fun f => congrArg (fun g => g.1 PUnit.unit)
      (Twisted.diff_eq_d R _ (X := Twisted.of R Z) rfl hT' f)) fun _ => rfl

end Rows

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} (Z Y : Shifted (OpenClosed K d L))

variable (K d L) in
/-- The union of the cyclic words with an object. -/
abbrev wordsBeside : Sums.{u} K (Shifted (OpenClosed K d L)) :=
  (closedWordSum K d L).tensor (Sums.of Y)

/-- A value at a word as a morphism of formal shifts. -/
def toBeside (W : ClosedWord L) : (besideModule Z.obj Y.obj).obj (wordObject W) →ₗ[K]
    (Z ⟶ (wordsBeside K d L Y).obj (W, PUnit.unit)) :=
  (beside Z.obj Y.obj (wordObject W)).toLinearMap

/-- The values at all words as a row. -/
def besideRow : Words (besideModule Z.obj Y.obj) →ₗ[K] Sums.Row Z (wordsBeside K d L Y) :=
  onWords _ fun W => Sums.single (wordsBeside K d L Y) (W, PUnit.unit) ∘ₗ toBeside Z Y W

theorem besideRow_incl (W : ClosedWord L) (x : (besideModule Z.obj Y.obj).obj (wordObject W)) :
    besideRow Z Y (incl _ W x) =
      Sums.single (wordsBeside K d L Y) (W, PUnit.unit) (toBeside Z Y W x) :=
  onWords_incl _ _ W x

theorem besideRow_apply (r : Words (besideModule Z.obj Y.obj)) (W : ClosedWord L) :
    besideRow Z Y r (W, PUnit.unit) = toBeside Z Y W (component _ W r) := by
  refine LinearMap.congr_fun (f := DirectSum.component K _ _ (W, PUnit.unit) ∘ₗ besideRow Z Y)
    (g := toBeside Z Y W ∘ₗ component _ W) (words_ext fun V x => ?_) r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, besideRow_incl]
  rcases eq_or_ne V W with rfl | h
  · rw [component_incl_self]
    exact Sums.single_apply_self (Y := wordsBeside K d L Y) (V, PUnit.unit) _
  · rw [component_incl_of_ne _ h, map_zero]
    exact Sums.single_apply_of_ne (Y := wordsBeside K d L Y)
      (fun e => h (congrArg Prod.fst e).symm) _

theorem besideRow_bijective : Function.Bijective (besideRow (K := K) (d := d) (L := L) Z Y) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ext_component fun W => ?_, ?_⟩
  · rw [map_zero]
    exact (besideRow_apply Z Y r W).symm.trans (congrArg (fun y => y (W, PUnit.unit)) hr)
  · refine LinearMap.range_eq_top.1 (top_le_iff.1 fun y _ => ?_)
    refine Sums.row_induction (R := K) (P := fun y => y ∈ LinearMap.range (besideRow Z Y))
      (S := fun _ => ⊤) (fun _ => Submodule.mem_top) (zero_mem _) (fun _ _ => add_mem)
        fun j a _ => ⟨incl _ j.1 ((beside _ _ _).symm a), ?_⟩
    rw [besideRow_incl]
    rfl

/-- Linear maps that agree on the homogeneous values at words agree on those of total degree. -/
theorem eq_of_mem_totalDeg {N : LeftModule.{u, u, u, u} K (Open K d L)} {M : Type*} [AddCommGroup M]
    [Module K M] {q : ℤ} {F G : Words N →ₗ[K] M}
    (h : ∀ W, ∀ x ∈ N.deg (wordObject W) (q + 1 - W.size), F (incl N W x) = G (incl N W x))
    {x : Words N} (hx : x ∈ totalDeg N q) : F x = G x := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun W _ => h W _ (mem_totalDeg.1 hx W)

/-- A morphism beside an object, with the sign of the shift of that object. -/
theorem tensorHom_shifted {W V : ClosedWord L} {φ : (wordObject W : Open K d L) ⟶ wordObject V}
    (hφ : φ ∈ homDeg _ _ ((W.size : ℤ) - 2 + 1 - V.size)) :
    tensorHom (X := (closedWordSum K d L).obj W) (X' := (closedWordSum K d L).obj V)
      ((openInclusion K d L).map φ) (𝟙 Y) =
        Y.shift.negOnePow • (tensorHom ((openInclusion K d L).map φ) (𝟙 Y.obj) :
          tensorObj ((openInclusion K d L).obj (wordObject W)) Y.obj ⟶
            tensorObj ((openInclusion K d L).obj (wordObject V)) Y.obj) := by
  refine (Shifted.tensor_apply (p := -1) (q := 0) (s := W.size - 1) (s' := V.size - 1)
    (t := Y.shift) (t' := Y.shift)
    (Shifted.mem_homDeg (C := OpenClosed K d L) ((openInclusion K d L).map_mem hφ) (by ring))
    (Shifted.mem_homDeg (C := OpenClosed K d L) (id_mem Y.obj) (by ring))).trans
      (congrArg (· • _) ?_)
  rw [sub_self, add_zero, mul_zero, add_zero, neg_one_mul, Int.negOnePow_neg]

theorem precomp_rowTensor_toRow (W : ClosedWord L)
    (x : (besideModule Z.obj Y.obj).obj (wordObject W))
    {r : Words (representable (wordObject W : Open K d L))}
    (hr : r ∈ totalDeg (representable (wordObject W : Open K d L)) ((W.size : ℤ) - 2)) :
    Sums.precomp (wordsBeside K d L Y) (toBeside Z Y W x)
      (Sums.rowTensor (closedWordSum K d L) (Sums.of Y)
        (Sums.rowMap (Shifted.map (openInclusion K d L).toFunctor) (wordSum K d L)
          (toRow ((wordSum K d L).obj W) r)) (Sums.one (Sums.of Y) PUnit.unit)) =
      ((Y.shift.negOnePow : ℤ) : K) • besideRow Z Y (mapWords (besideAct _ _ x) r) := by
  refine eq_of_mem_totalDeg (F := Sums.precomp (wordsBeside K d L Y) (toBeside Z Y W x) ∘ₗ
      (Sums.rowTensor (closedWordSum K d L) (Sums.of Y)).flip (Sums.one (Sums.of Y) PUnit.unit) ∘ₗ
        Sums.rowMap (Shifted.map (openInclusion K d L).toFunctor) (wordSum K d L) ∘ₗ
          toRow ((wordSum K d L).obj W))
    (G := ((Y.shift.negOnePow : ℤ) : K) • besideRow Z Y ∘ₗ mapWords (besideAct _ _ x))
    (fun V φ hφ => ?_) hr
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply]
  rw [toRow_incl, Sums.rowMap_single, mapWords_incl, besideRow_incl]
  refine (congrArg (Sums.precomp (wordsBeside K d L Y) (toBeside Z Y W x))
    (Sums.rowTensor_single (U := closedWordSum K d L) (V := Sums.of Y) V _ PUnit.unit _)).trans ?_
  refine (Sums.precomp_single (Y := wordsBeside K d L Y) _ (V, PUnit.unit) _).trans ?_
  rw [← map_smul]
  refine congrArg _ ((congrArg (toBeside Z Y W x ≫ ·) (tensorHom_shifted Y hφ)).trans ?_)
  rw [negOnePow_smul_cast]
  exact Linear.comp_units_smul (C := OpenClosed K d L) (beside Z.obj Y.obj (wordObject W) x)
    Y.shift.negOnePow (tensorHom ((openInclusion K d L).map φ) (𝟙 Y.obj))

variable (K d L) in
/-- The twist of the union of the cyclic words with an object. -/
def besideTwist : Sums.Mat (wordsBeside K d L Y) (wordsBeside K d L Y) := fun i =>
  Sums.rowTensor (closedWordSum K d L) (Sums.of Y)
    (Sums.rowMap (Shifted.map (openInclusion K d L).toFunctor) (wordSum K d L)
      (twistMat K d L i.1)) (Sums.one (Sums.of Y) i.2)

theorem precomp_besideTwist (W : ClosedWord L)
    (x : (besideModule Z.obj Y.obj).obj (wordObject W)) :
    Sums.precomp (wordsBeside K d L Y) (toBeside Z Y W x) (besideTwist K d L Y (W, PUnit.unit)) =
      ((Y.shift.negOnePow : ℤ) : K) • besideRow Z Y (mergeSum _ W.size (incl _ W x)) := by
  have h := mapWords_mergeSum (besideAct_act x) W.size (incl _ W (reprId (wordObject W)))
  rw [mapWords_incl, besideAct_reprId] at h
  rw [← h]
  exact precomp_rowTensor_toRow Z Y W x (mergeSum_reprId_mem W)

theorem besideRow_boundary (r : Words (besideModule Z.obj Y.obj)) :
    Sums.rowD Z (wordsBeside K d L Y) (besideRow Z Y r) +
      Sums.mul (besideTwist K d L Y) (besideRow Z Y r) =
        ((Y.shift.negOnePow : ℤ) : K) • besideRow Z Y ((wordBar _).boundary r) := by
  refine LinearMap.congr_fun (f := (Sums.rowD Z (wordsBeside K d L Y) +
      Sums.mul (besideTwist K d L Y)) ∘ₗ besideRow Z Y)
    (g := ((Y.shift.negOnePow : ℤ) : K) • besideRow Z Y ∘ₗ (wordBar _).boundary)
    (words_ext fun W x => ?_) r
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [boundary_incl_eq, map_add, smul_add, besideRow_incl, Sums.rowD_single, Sums.mul_single,
    precomp_besideTwist]
  refine congrArg (· + _) ?_
  rw [innerD, onWords_incl, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply, besideRow_incl,
    ← Int.cast_smul_eq_zsmul K, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← map_smul, add_comm]
  rfl

variable (K d L) in
/-- The union of the circle with an object. -/
abbrev circleBeside : Sums.{u} K (Shifted (OpenClosed K d L)) :=
  (circleSum K d L).tensor (Sums.of Y)

/-- A morphism to the union of the circle with an object as a row. -/
def toCircleBeside : (Z.obj ⟶ tensorObj (oneCircle K d L) Y.obj) →ₗ[K]
    Sums.Row Z (circleBeside K d L Y) :=
  Sums.single (circleBeside K d L Y) (PUnit.unit, PUnit.unit) ∘ₗ
    (LinearMap.id : (Z.obj ⟶ tensorObj (oneCircle K d L) Y.obj) →ₗ[K]
      (Z.obj ⟶ tensorObj (oneCircle K d L) Y.obj))

theorem tensorHom_annulus (W : ClosedWord L) :
    tensorHom (X := (closedWordSum K d L).obj W) (X' := (circleSum K d L).obj PUnit.unit)
      (annulus K d W) (𝟙 Y) = (tensorHom (annulus K d W) (𝟙 Y.obj) :
        tensorObj ((openInclusion K d L).obj (wordObject W)) Y.obj ⟶
          tensorObj (oneCircle K d L) Y.obj) := by
  refine (Shifted.tensor_apply (p := 0) (q := 0) (s := W.size - 1) (s' := 0)
    (t := Y.shift) (t' := Y.shift)
    (Shifted.mem_homDeg (C := OpenClosed K d L) (annulus_mem W) (by ring))
    (Shifted.mem_homDeg (C := OpenClosed K d L) (id_mem Y.obj) (by ring))).trans ?_
  rw [sub_self, add_zero, mul_zero, add_zero, zero_mul, Int.negOnePow_zero, one_smul]

theorem besideRow_circle (r : Words (besideModule Z.obj Y.obj)) :
    Sums.mul (Sums.matTensor (annuliMat K d L) (Sums.one (Sums.of Y))) (besideRow Z Y r) =
      toCircleBeside Z Y (circle Z.obj Y.obj r) := by
  refine LinearMap.congr_fun (f := Sums.mul (Sums.matTensor (annuliMat K d L)
      (Sums.one (Sums.of Y))) ∘ₗ besideRow Z Y)
    (g := toCircleBeside Z Y ∘ₗ circle Z.obj Y.obj) (words_ext fun W x => ?_) r
  simp only [LinearMap.comp_apply]
  rw [besideRow_incl, Sums.mul_single, circle_incl]
  refine (congrArg (Sums.precomp (circleBeside K d L Y) (toBeside Z Y W x))
    (Sums.rowTensor_single (U := circleSum K d L) (V := Sums.of Y) PUnit.unit _ PUnit.unit
      _)).trans ?_
  refine (Sums.precomp_single (Y := circleBeside K d L Y) _ (PUnit.unit, PUnit.unit) _).trans ?_
  exact congrArg _ (congrArg (toBeside Z Y W x ≫ ·) (tensorHom_annulus Y W))

theorem toCircleBeside_bijective :
    Function.Bijective (toCircleBeside (K := K) (d := d) (L := L) Z Y) := by
  have h (f) : toCircleBeside (K := K) (d := d) (L := L) Z Y f (PUnit.unit, PUnit.unit) = f :=
    Sums.single_apply_self (Y := circleBeside K d L Y) _ _
  exact ⟨fun f g e => (h f).symm.trans ((congrArg (fun y => y (PUnit.unit, PUnit.unit)) e).trans
    (h g)), fun y => ⟨y (PUnit.unit, PUnit.unit), Sums.row_ext fun _ => h _⟩⟩

theorem rowD_toCircleBeside (f : Z.obj ⟶ tensorObj (oneCircle K d L) Y.obj) :
    Sums.rowD Z (circleBeside K d L Y) (toCircleBeside Z Y f) =
      toCircleBeside Z Y (((Y.shift.negOnePow : ℤ) : K) • ChainDGCategory.d _ _ f) := by
  refine (Sums.rowD_single (Y := circleBeside K d L Y) _ _).trans
    (congrArg (Sums.single (circleBeside K d L Y) (PUnit.unit, PUnit.unit)) ?_)
  change (((0 + Y.shift).negOnePow : ℤ) : K) • ChainDGCategory.d _ _ f = _
  rw [zero_add]

/-- Cyclic words compute the rows to the circle beside an object. -/
theorem isHomologyIso_mul_annuliMat (a : Open K d L) (s : ℤ) :
    IsHomologyIso (Sums.rowD ⟨(openInclusion K d L).obj a, s⟩ (wordsBeside K d L Y) +
        Sums.mul (besideTwist K d L Y))
      (Sums.rowD ⟨(openInclusion K d L).obj a, s⟩ (circleBeside K d L Y))
      (Sums.mul (Sums.matTensor (annuliMat K d L) (Sums.one (Sums.of Y)))) := by
  let Z : Shifted (OpenClosed K d L) := ⟨(openInclusion K d L).obj a, s⟩
  let e := LinearEquiv.ofBijective _ (besideRow_bijective Z Y)
  let e' := LinearEquiv.ofBijective _ (toCircleBeside_bijective Z Y)
  let c : Kˣ := Units.map (Int.castRingHom K).toMonoidHom Y.shift.negOnePow
  refine IsHomologyIso.conj e.symm e'.symm (fun x => ?_) (fun x => ?_) (fun x => ?_)
    ((isHomologyIso_circle a Y.obj).twist (LinearEquiv.smulOfUnit c) (LinearEquiv.smulOfUnit c)
      (fun x => (LinearMap.map_smul_of_tower _ c x).symm)
      (fun x => (LinearMap.map_smul_of_tower _ c x).symm)
      fun x => LinearMap.map_smul_of_tower _ c x)
  · obtain ⟨r, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply, e.symm_apply_eq]
    exact (besideRow_boundary Z Y r).trans (map_smul (besideRow Z Y) _ _).symm
  · obtain ⟨f, rfl⟩ := e'.surjective x
    rw [e'.symm_apply_apply, e'.symm_apply_eq]
    exact rowD_toCircleBeside Z Y f
  · obtain ⟨r, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply, e'.symm_apply_eq]
    exact besideRow_circle Z Y r

theorem twist_closedResolution_tensor :
    (tensorObj (closedResolution K d L) (Twisted.of K Y)).twist.1 = besideTwist K d L Y :=
  funext fun i => (congrArg (besideTwist K d L Y i + ·) (map_zero
    (Sums.rowTensor (closedWordSum K d L) (Sums.of Y)
      (Sums.one (closedWordSum K d L) i.1)))).trans (add_zero _)

/-- **Cyclic words as a model of an outgoing circle.** For `a` without circles, composition with the
annuli beside `Y` is a quasi-isomorphism on the morphisms from `a`, shifted by `s`. -/
theorem isHomologyIso_rightComp_annuli (a : Open K d L) (s : ℤ) :
    IsHomologyIso
      (ChainDGCategory.d (Twisted.of K (⟨(openInclusion K d L).obj a, s⟩ : Shifted _))
        (tensorObj (closedResolution K d L) (Twisted.of K Y)))
      (ChainDGCategory.d (Twisted.of K (⟨(openInclusion K d L).obj a, s⟩ : Shifted _))
        (tensorObj ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L))
          (Twisted.of K Y)))
      (Linear.rightComp K (Twisted.of K (⟨(openInclusion K d L).obj a, s⟩ : Shifted _))
        (tensorHom (annuli K d L) (𝟙 (Twisted.of K Y)))) :=
  isHomologyIso_rightComp_of_rows _ (Twisted.tensor_twist_zero K (circleSum K d L) (Sums.of Y))
    _ (twist_closedResolution_tensor Y) (isHomologyIso_mul_annuliMat Y a s)

end ChainFactorization.CircleResolution
