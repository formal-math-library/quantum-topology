import Canon.AlgebraicGeometry.Stack.BunG.BruhatTits
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Flat.Localization

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj Matrix

namespace AlgebraicGeometry

/-- Base change along the identity: `G ×_S S ≅ G` over `S`. -/
theorem constantGroupScheme_id_iso {S G : Scheme.{u}} (f : G ⟶ S) :
    Nonempty (constantGroupScheme f (𝟙 S) ≅ Over.mk f) := by
  let e : pullback f (𝟙 S) ≅ G :=
    { hom := pullback.fst f (𝟙 S),
      inv := pullback.lift (𝟙 G) f (by simp),
      hom_inv_id := pullback.hom_ext
        ((Category.assoc _ _ _).trans ((pullback.fst f (𝟙 S) ≫= pullback.lift_fst _ _ _).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
        ((Category.assoc _ _ _).trans ((pullback.fst f (𝟙 S) ≫= pullback.lift_snd _ _ _).trans
          (pullback.condition.trans ((Category.comp_id _).trans (Category.id_comp _).symm)))),
      inv_hom_id := pullback.lift_fst _ _ _ }
  exact ⟨Over.isoMk e (pullback.condition.trans (Category.comp_id _))⟩

/-- The `C`-points of `G ×_S C` are the `S`-morphisms `C → G`. -/
theorem constantGroupScheme_sections {S G C : Scheme.{u}} (f : G ⟶ S) (p : C ⟶ S) :
    Nonempty ((Over.mk (𝟙 C) ⟶ constantGroupScheme f p) ≃ (Over.mk p ⟶ Over.mk f)) := by
  have hs : ∀ s : Over.mk (𝟙 C) ⟶ constantGroupScheme f p, s.left ≫ pullback.snd f p = 𝟙 C :=
    fun s => Over.w s
  refine ⟨{ toFun := fun s => Over.homMk (s.left ≫ pullback.fst f p) ?_
            invFun := fun g => Over.homMk (pullback.lift g.left (𝟙 C) (by simpa using Over.w g))
              (pullback.lift_snd _ _ _)
            left_inv := fun s => ?_
            right_inv := fun g => ?_ }⟩
  · exact (Category.assoc _ _ _).trans ((s.left ≫= pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (((hs s) =≫ p).trans (Category.id_comp p))))
  · exact Over.OverMorphism.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans (hs s).symm))
  · exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)

/-- `Aut_𝒢(P/C)` acts freely: an automorphism fixing a point of the torsor is the identity. -/
theorem Scheme.Torsor.AutGroupScheme.eq_one_of_act_eq {C : Scheme.{u}} {𝒢 : Over C} [GrpObj 𝒢]
    {P : Scheme.Torsor 𝒢 (Over.mk (𝟙 C))} (A : P.AutGroupScheme) {T : Over C}
    (a : T ⟶ A.grp) (q : T ⟶ P.tot) (h : lift a q ≫ A.act = q) :
    a = toUnit T ≫ (MonObj.one : 𝟙_ (Over C) ⟶ A.grp) := by
  have := A.isIso_act
  have h1 : lift (toUnit T ≫ (MonObj.one : 𝟙_ (Over C) ⟶ A.grp)) q ≫ A.act = q := by
    have e : lift (toUnit T ≫ (MonObj.one : 𝟙_ (Over C) ⟶ A.grp)) q =
        lift (toUnit T) q ≫ (MonObj.one : 𝟙_ (Over C) ⟶ A.grp) ▷ P.tot := by simp
    rw [e, Category.assoc, A.one_act]
    simp
  have h2 : lift a q ≫ lift A.act (snd _ _) =
      lift (toUnit T ≫ (MonObj.one : 𝟙_ (Over C) ⟶ A.grp)) q ≫ lift A.act (snd _ _) := by
    simp [h, h1]
  simpa using congrArg (· ≫ fst _ _) ((cancel_mono _).mp h2)

/-- `Aut_𝒢(P/C)` commutes with `𝒢` on points: `φ(g p) = g φ(p)`. -/
theorem Scheme.Torsor.AutGroupScheme.act_smul_apply {C : Scheme.{u}} {𝒢 : Over C} [GrpObj 𝒢]
    {P : Scheme.Torsor 𝒢 (Over.mk (𝟙 C))} (A : P.AutGroupScheme) {T : Over C}
    (a : T ⟶ A.grp) (g : T ⟶ 𝒢) (q : T ⟶ P.tot) :
    lift a (lift g q ≫ ModObj.smul (M := 𝒢) (X := P.tot)) ≫ A.act =
      lift g (lift a q ≫ A.act) ≫ ModObj.smul (M := 𝒢) (X := P.tot) := by
  have := lift g (lift a q) ≫= A.act_smul
  simp only [← Category.assoc, comp_lift, lift_snd, lift_fst, lift_whiskerLeft] at this
  exact this.symm

namespace BruhatTitsSanity

/-- If `(a, p) ↦ (a · p, p) : A ⊗ P → P ⊗ P` is invertible and `P` has a global point `s`, then
`a ↦ a · s` is an isomorphism `A ≅ P`. -/
noncomputable def isoOfIsIsoLiftSnd {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    {A P : 𝒞} (act : A ⊗ P ⟶ P) [IsIso (lift act (snd A P))] (s : 𝟙_ 𝒞 ⟶ P) : A ≅ P where
  hom := lift (𝟙 A) (toUnit A ≫ s) ≫ act
  inv := lift (𝟙 P) (toUnit P ≫ s) ≫ inv (lift act (snd A P)) ≫ fst A P
  hom_inv_id := by
    have key : (lift (𝟙 A) (toUnit A ≫ s) ≫ act) ≫ lift (𝟙 P) (toUnit P ≫ s) =
        lift (𝟙 A) (toUnit A ≫ s) ≫ lift act (snd A P) := by
      ext1 <;> simp
    simp only [Category.assoc]
    rw [reassoc_of% key, IsIso.hom_inv_id_assoc, lift_fst]
  inv_hom_id := by
    have hw : (lift (𝟙 P) (toUnit P ≫ s) ≫ inv (lift act (snd A P))) ≫ lift act (snd A P) =
        lift (𝟙 P) (toUnit P ≫ s) := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hsnd := hw =≫ snd P P
    rw [Category.assoc, lift_snd, lift_snd] at hsnd
    have hact := hw =≫ fst P P
    rw [Category.assoc, lift_fst, lift_fst] at hact
    have e2 : ((lift (𝟙 P) (toUnit P ≫ s) ≫ inv (lift act (snd A P))) ≫ fst A P) ≫
        lift (𝟙 A) (toUnit A ≫ s) = lift (𝟙 P) (toUnit P ≫ s) ≫ inv (lift act (snd A P)) := by
      ext1
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, ← Category.assoc, toUnit_unique (_ ≫ toUnit A) (toUnit P),
          hsnd]
    rw [show (lift (𝟙 P) (toUnit P ≫ s) ≫ inv (lift act (snd A P)) ≫ fst A P) ≫
        lift (𝟙 A) (toUnit A ≫ s) ≫ act = (((lift (𝟙 P) (toUnit P ≫ s) ≫
          inv (lift act (snd A P))) ≫ fst A P) ≫ lift (𝟙 A) (toUnit A ≫ s)) ≫ act by
        simp only [Category.assoc], e2, hact]

end BruhatTitsSanity

/-- A torsor with a section `s` (a trivial torsor) has `Aut_𝒢(P/C) ≅ P` (and `P ≅ 𝒢`), by
`φ ↦ φ(s)`. -/
theorem Scheme.Torsor.AutGroupScheme.nonempty_iso_tot_of_section {C : Scheme.{u}} {𝒢 : Over C}
    [GrpObj 𝒢] {P : Scheme.Torsor 𝒢 (Over.mk (𝟙 C))} (A : P.AutGroupScheme)
    (s : 𝟙_ (Over C) ⟶ P.tot) : Nonempty (A.grp ≅ P.tot) :=
  have := A.isIso_act
  ⟨BruhatTitsSanity.isoOfIsIsoLiftSnd A.act s⟩

/-- The transvection `!![1, 1; 0, 1]` is never unitary (over a nonzero ring), whatever `τ`. -/
theorem transvection_not_mem_evenUnitarySubgroup {C C' : Scheme.{u}} (π : C' ⟶ C)
    (τ : Over.mk π ⟶ Over.mk π) (T : Over C) (h01 : (1 : Γ((Over.mk π ⊗ T).left, ⊤)) ≠ 0) :
    (⟨!![1, 1; 0, 1], by simp⟩ : Matrix.SpecialLinearGroup (Fin 2) Γ((Over.mk π ⊗ T).left, ⊤)) ∉
      evenUnitarySubgroup π τ 1 T := by
  intro h
  have h' : (τ ▷ T).left.appTop.hom.mapMatrix !![(1 : Γ((Over.mk π ⊗ T).left, ⊤)), 1; 0, 1] *
      (!![(1 : Γ((Over.mk π ⊗ T).left, ⊤)), 1; 0, 1])ᵀ = 1 := h
  generalize (τ ▷ T).left.appTop.hom = φ at h'
  have := congrFun (congrFun h' 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  exact h01 this

/-- `diag(v, v⁻¹)` is unitary when the deck transformation inverts `v`. -/
theorem diagonal_mem_evenUnitarySubgroup {C C' : Scheme.{u}} (π : C' ⟶ C)
    (τ : Over.mk π ⟶ Over.mk π) (T : Over C) (v : (Γ((Over.mk π ⊗ T).left, ⊤))ˣ)
    (hv : (τ ▷ T).left.appTop.hom v = ↑v⁻¹) :
    (⟨!![(v : Γ((Over.mk π ⊗ T).left, ⊤)), 0; 0, ↑v⁻¹], by simp⟩ :
      Matrix.SpecialLinearGroup (Fin 2) Γ((Over.mk π ⊗ T).left, ⊤)) ∈
      evenUnitarySubgroup π τ 1 T := by
  show (τ ▷ T).left.appTop.hom.mapMatrix !![(v : Γ((Over.mk π ⊗ T).left, ⊤)), 0; 0, ↑v⁻¹] *
      (!![(v : Γ((Over.mk π ⊗ T).left, ⊤)), 0; 0, ↑v⁻¹])ᵀ = 1
  generalize (τ ▷ T).left.appTop.hom = φ at hv ⊢
  have hv' : φ ↑v⁻¹ = ↑v := by
    calc φ ↑v⁻¹ = φ ↑v⁻¹ * φ ↑v * ↑v := by rw [hv, mul_assoc, Units.inv_mul, mul_one]
    _ = ↑v := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv, hv']

/-- Degenerate case `n = 0`: `SL_0` is trivial, so `SU_{C̃/C}(0)` is the whole (trivial) group. -/
theorem evenUnitarySubgroup_zero {C C' : Scheme.{u}} (π : C' ⟶ C) (τ : Over.mk π ⟶ Over.mk π)
    (T : Over C) : evenUnitarySubgroup π τ 0 T = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have : g = 1 := Subtype.ext (Matrix.ext fun i _ => absurd i.isLt (by simp))
  rw [this]
  exact one_mem _

namespace BruhatTitsSanity

open HopfAlgebra

/-- The root datum of the trivial group: no roots, `X = Hom(Y, ℤ) = 0`, `Y = 0`. -/
def trivialDatum : RootDatum Empty (Module.Dual ℤ PUnit.{1}) PUnit.{1} where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The (empty) base of `trivialDatum`. -/
def trivialBase : trivialDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

variable (K : Type u) [Field K]

lemma algebraMap_surjective_of_algEquiv {A : Type*} [CommRing A] [Algebra K A] (e : A ≃ₐ[K] K) :
    Function.Surjective (algebraMap K A) := fun a =>
  ⟨e a, by
    have h := e.symm.commutes (e a)
    rw [Algebra.algebraMap_self_apply, AlgEquiv.symm_apply_apply] at h
    exact h.symm⟩

/-- `Spec K` as a split reductive group of rank `0` over `K`: the trivial group. -/
noncomputable def trivialSplit :
    SplitReductiveGroup K K Empty (Module.Dual ℤ PUnit.{1}) PUnit.{1} where
  rootDatum := trivialDatum
  torus := Bialgebra.unitBialgHom K _
  torus_surjective := by
    intro a
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_algEquiv K
      (AddMonoidAlgebra.uniqueAlgEquiv K (Module.Dual ℤ PUnit.{1}) (A := K)) a
    have h := AlgHomClass.commutes
      (Bialgebra.unitBialgHom K (AddMonoidAlgebra K (Module.Dual ℤ PUnit.{1}))) c
    rw [Algebra.algebraMap_self_apply] at h
    exact ⟨c, h⟩
  exists_rootHom := by
    refine ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, trivialBase, [], [],
      List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim, ?_⟩
    refine ⟨RingHom.injective _, 1, by simp, fun a => ?_⟩
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
    obtain ⟨k, rfl⟩ := algebraMap_surjective_of_algEquiv K
      (AddMonoidAlgebra.uniqueAlgEquiv K (Module.Dual ℤ PUnit.{1}) (A := K)) c
    refine ⟨k, 0, ?_⟩
    rw [pow_zero, mul_one]
    have h := AlgHomClass.commutes (bigCellMap ((Bialgebra.unitBialgHom K
      (AddMonoidAlgebra K (Module.Dual ℤ PUnit.{1}))).toAlgHom) (fun i : Empty => i.elim) [] []) k
    rw [Algebra.algebraMap_self_apply] at h
    erw [h, MvPolynomial.algebraMap_apply]

/-- An object of `Over X` whose structure map is an isomorphism is terminal. -/
noncomputable def isTerminal_of_isIso {X : Scheme.{u}} (Y : Over X) [IsIso Y.hom] : IsTerminal Y :=
  Over.mkIdTerminal.ofIso (Over.isoMk (asIso Y.hom) (by simp)).symm

/-- The geometric fibre of the trivial group scheme is `Spec κ(x)‾` with its rank-`0` split
structure. -/
noncomputable def trivialModel (C : Scheme.{u}) (x : C) :
    SplitReductiveModel (geometricFibre (𝟙_ (Over C)) x) where
  H := AlgebraicClosure (C.residueField x)
  ι := Empty
  X := Module.Dual ℤ PUnit.{1}
  Y := PUnit.{1}
  split := trivialSplit _
  iso :=
    have : IsIso (geometricFibre (𝟙_ (Over C)) x).hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 C) _))
    have : IsIso ((Spec (.of (AlgebraicClosure (C.residueField x)))).asOver
        (Spec (.of (AlgebraicClosure (C.residueField x))))).hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    (isTerminal_of_isIso _).uniqueUpToIso (isTerminal_of_isIso _)
  isMonHom := by
    have : IsIso ((Spec (.of (AlgebraicClosure (C.residueField x)))).asOver
        (Spec (.of (AlgebraicClosure (C.residueField x))))).hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    exact ⟨(isTerminal_of_isIso _).hom_ext _ _, (isTerminal_of_isIso _).hom_ext _ _⟩

end BruhatTitsSanity

/-- A geometric fibre with a rank-`0` split model (no characters) is semisimple: `x ∉ Ram(𝒢)`. -/
theorem not_mem_ramificationLocus_of_model {C : Scheme.{u}} (𝒢 : Over C) [GrpObj 𝒢] (x : C)
    (M : SplitReductiveModel (geometricFibre 𝒢 x)) [Subsingleton M.X] :
    x ∉ ramificationLocus 𝒢 :=
  fun h => h ⟨M, fun χ => ⟨1, one_pos, by rw [Subsingleton.elim χ 0, smul_zero]; exact zero_mem _⟩⟩

/-- Degenerate case: the trivial group scheme is semisimple (of rank `0`) everywhere,
`Ram(1) = ∅`. -/
theorem ramificationLocus_trivial (C : Scheme.{u}) : ramificationLocus (𝟙_ (Over C)) = ∅ := by
  have hs : ∀ χ : Module.Dual ℤ PUnit.{1}, χ = 0 := fun χ => LinearMap.ext fun p => by
    rw [Subsingleton.elim p 0, map_zero, LinearMap.zero_apply]
  exact Set.eq_empty_of_forall_notMem fun x hx => hx ⟨BruhatTitsSanity.trivialModel C x,
    fun χ => ⟨1, one_pos, by rw [show χ = 0 from hs χ, smul_zero]; exact zero_mem _⟩⟩

/-- Non-instance: a point whose geometric fibre is not affine has no split model, so it lies in
`Ram(𝒢)`. -/
theorem mem_ramificationLocus_of_not_isAffine {C : Scheme.{u}} (𝒢 : Over C) [GrpObj 𝒢] (x : C)
    (h : ¬ IsAffine (geometricFibre 𝒢 x).left) : x ∈ ramificationLocus 𝒢 := by
  rintro ⟨M, -⟩
  have e : (geometricFibre 𝒢 x).left ≅ Spec (CommRingCat.of M.H) := (Over.forget _).mapIso M.iso
  exact h (IsAffine.of_isIso e.hom)

/-- `Bad(𝒢)` is the alias `Ram(𝒢)`. -/
theorem badLocus_eq_ramificationLocus {C : Scheme.{u}} (𝒢 : Over C) [GrpObj 𝒢] :
    badLocus 𝒢 = ramificationLocus 𝒢 :=
  rfl

/-- Degenerate case: the trivial group scheme has no bad points, `Bad(1) = ∅`. -/
theorem badLocus_trivial (C : Scheme.{u}) : badLocus (𝟙_ (Over C)) = ∅ :=
  ramificationLocus_trivial C

namespace BruhatTitsSanity

open HopfAlgebra TensorProduct ReductivePinningSanity.GL2

open scoped LaurentPolynomial

section Bor
variable (k : Type) [CommRing k]

/-- `a d` in `k[a, b, d]`. -/
def dB : MvPolynomial (Fin 3) k := MvPolynomial.X 0 * MvPolynomial.X 2

/-- `k[B] = k[a, b, d, (a d)⁻¹]`, the coordinate ring of the upper triangular Borel
`B = {(a, b; 0, d)} ⊆ GL₂`. -/
def Bor := Localization.Away (dB k)

instance : CommRing (Bor k) := inferInstanceAs (CommRing (Localization.Away (dB k)))
instance : Algebra (MvPolynomial (Fin 3) k) (Bor k) :=
  inferInstanceAs (Algebra _ (Localization.Away (dB k)))
instance : IsLocalization.Away (dB k) (Bor k) :=
  inferInstanceAs (IsLocalization.Away (dB k) (Localization.Away (dB k)))
instance : Algebra k (Bor k) :=
  ((algebraMap (MvPolynomial (Fin 3) k) (Bor k)).comp (algebraMap k _)).toAlgebra
instance : IsScalarTower k (MvPolynomial (Fin 3) k) (Bor k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The coordinate `a`, `b` or `d` (`i = 0, 1, 2`). -/
def y (i : Fin 3) : Bor k := algebraMap (MvPolynomial (Fin 3) k) (Bor k) (MvPolynomial.X i)

/-- `(a d)⁻¹`. -/
def uinv : Bor k := IsLocalization.Away.invSelf (dB k)

lemma ad_mul_uinv : y 0 * y 2 * (uinv : Bor k) = 1 := by
  have : algebraMap _ (Bor k) (dB k) = y 0 * y 2 := by simp [dB, y]
  rw [← this]; exact IsLocalization.Away.mul_invSelf (dB k)

lemma bor_ext {A : Type*} [CommRing A] [Algebra k A] {f g : Bor k →ₐ[k] A}
    (h : ∀ i, f (y i) = g (y i)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (Bor k)) =
      g.comp (IsScalarTower.toAlgHom k _ (Bor k)) :=
    MvPolynomial.algHom_ext h
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (dB k))
    (congrArg AlgHom.toRingHom this))

/-- The `k`-algebra map `k[B] → A` sending `(a, b, d) ↦ v`, for `v 0 * v 2` a unit. -/
def liftBor {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A) (hv : IsUnit (v 0 * v 2)) :
    Bor k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (dB k) (f := MvPolynomial.aeval v)
    (by simpa only [dB, map_mul, MvPolynomial.aeval_X] using hv)

@[simp] lemma liftBor_y {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A)
    (hv : IsUnit (v 0 * v 2)) (i : Fin 3) : liftBor v hv (y i : Bor k) = v i := by
  simp [liftBor, y]

lemma isUnit_y0_y2 : IsUnit (y 0 * y 2 : Bor k) := IsUnit.of_mul_eq_one _ ad_mul_uinv

/-- The comultiplication `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦ d ⊗ d`. -/
def comulBor : Bor k →ₐ[k] Bor k ⊗[k] Bor k :=
  liftBor ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact IsUnit.of_mul_eq_one (uinv ⊗ₜ uinv) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv, Algebra.TensorProduct.one_def]))

/-- The counit `a, d ↦ 1`, `b ↦ 0`. -/
def counitBor : Bor k →ₐ[k] k := liftBor ![1, 0, 1] (by simp)

lemma comulBor_y (i : Fin 3) : comulBor (y i : Bor k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := liftBor_y _ _ _

lemma counitBor_y (i : Fin 3) : counitBor (y i : Bor k) = ![1, 0, 1] i := liftBor_y _ _ _

instance : Bialgebra k (Bor k) := Bialgebra.ofAlgHom comulBor counitBor
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, tmul_add, add_tmul, add_assoc])
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, counitBor_y])
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, counitBor_y])

lemma comul_y (i : Fin 3) : Bialgebra.comulAlgHom k (Bor k) (y i) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulBor_y i

@[simp] lemma coalg_comul_y (i : Fin 3) : Coalgebra.comul (R := k) (y i : Bor k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulBor_y i

@[simp] lemma coalg_counit_y (i : Fin 3) : Coalgebra.counit (R := k) (y i : Bor k) =
    ![1, 0, 1] i := counitBor_y i

lemma counit_y (i : Fin 3) : Bialgebra.counitAlgHom k (Bor k) (y i) = ![1, 0, 1] i :=
  counitBor_y i

/-- The antipode `a ↦ a⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ d⁻¹`. -/
def antipodeBor : Bor k →ₐ[k] Bor k :=
  liftBor ![y 2 * uinv, -y 1 * uinv, y 0 * uinv]
    (IsUnit.of_mul_eq_one (y 0 * y 2) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k)))

lemma antipodeBor_y (i : Fin 3) : antipodeBor (y i : Bor k) =
    ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] i := liftBor_y _ _ _

instance : HopfAlgebra k (Bor k) := HopfAlgebra.ofAlgHom antipodeBor
  (bor_ext fun i => by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y]
    fin_cases i <;> simp [antipodeBor] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))
  (bor_ext fun i => by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y]
    fin_cases i <;> simp [antipodeBor] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))

lemma isUnit_π_det : IsUnit (y 0 * y 2 - y 1 * 0 : Bor k) := by
  simpa using isUnit_y0_y2 (k := k)

/-- The restriction `k[GL₂] → k[B]`, `(x₀₀, x₀₁, x₁₀, x₁₁) ↦ (a, b, 0, d)`. -/
def πAlg : GL2 k →ₐ[k] Bor k :=
  liftGL2 ![![y 0, y 1], ![0, y 2]] (by simpa using isUnit_π_det (k := k))

lemma πAlg_x (i j : Fin 2) : πAlg (x i j : GL2 k) = ![![y 0, y 1], ![0, y 2]] i j :=
  liftGL2_x _ _ _ _

/-- The restriction `k[GL₂] → k[B]` as a bialgebra map: `B ⊆ GL₂` is a subgroup. -/
def πBor : GL2 k →ₐc[k] Bor k := BialgHom.ofAlgHom πAlg
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, πAlg_x, counit_x]
    fin_cases i <;> fin_cases j <;> simp)
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, πAlg_x]
    fin_cases i <;> fin_cases j <;> simp [πAlg_x, Fin.sum_univ_two])

lemma πBor_apply (h : GL2 k) : πBor h = πAlg h := rfl

lemma πAlg_surjective : Function.Surjective (πAlg : GL2 k →ₐ[k] Bor k) := by
  have hX : ∀ p : MvPolynomial (Fin 3) k, algebraMap _ (Bor k) p ∈ (πAlg (k := k)).range := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap k _ a, by
        show πAlg (algebraMap k _ a) = _
        rw [AlgHom.commutes]; rfl⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact ⟨x 0 0, πAlg_x 0 0⟩
      · exact ⟨x 0 1, πAlg_x 0 1⟩
      · exact ⟨x 1 1, πAlg_x 1 1⟩
  have hu : (uinv : Bor k) ∈ (πAlg (k := k)).range := by
    refine ⟨dinv, ?_⟩
    have h1 := congrArg πAlg (det_mul_dinv (k := k))
    simp only [map_mul, map_sub, πAlg_x, map_one] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero,
      sub_zero] at h1
    linear_combination uinv * h1 - πAlg dinv * ad_mul_uinv (k := k)
  intro z
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (dB k)) z
  obtain ⟨n, hn⟩ := s.2
  have : IsLocalization.mk' (Bor k) p s = algebraMap _ _ p * uinv ^ n := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← hn, map_pow, ← mul_pow]
    simp [uinv, IsLocalization.Away.invSelf, IsLocalization.Away.mul_invSelf]
  show ∃ a, πAlg a = IsLocalization.mk' (Bor k) p s
  rw [this]
  exact mul_mem (hX p) (pow_mem hu n)

instance : Module.Flat k (Bor k) := by
  have : Module.Flat (MvPolynomial (Fin 3) k) (Bor k) :=
    IsLocalization.flat (Bor k) (Submonoid.powers (dB k))
  exact Module.Flat.trans k (MvPolynomial (Fin 3) k) (Bor k)

end Bor

section BorelPoints
variable {k : Type} [CommRing k] [IsDomain k]

lemma twoRhoCheck_gl2 : (gl2Split (k := k)).twoRhoCheck gl2Base = ((1 : ℤ), (-1 : ℤ)) := by
  show ∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i = _
  simp_rw [gl2Base_isPos_iff]
  rw [finsum_eq_single _ true (fun i hi => by simp [hi])]
  simp

variable {R : Type} [CommRing R] [Algebra k R]

/-- `λ(t) = diag(t, t⁻¹)`, `λ = 2ρ̌`, at a unit `t`. -/
lemma cocharPoint_val (t : Rˣ) (i j : Fin 2) :
    (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
      (cocharacterPoint ((gl2Split (k := k)).rootDatum.toLinearMap.flip
        ((gl2Split (k := k)).twoRhoCheck gl2Base)) t)).val.ofConv (x i j) =
      ![![(t : R), 0], ![0, ((t⁻¹ : Rˣ) : R)]] i j := by
  rw [torusPoint_val, torusAlgHom_x, twoRhoCheck_gl2]
  fin_cases i <;> fin_cases j <;> simp [cocharacterPoint, gl2Split]

/-- `λ = 2ρ̌ : 𝔾_m → T`, `t ↦ diag(t, t⁻¹)`. -/
abbrev lpt {S : Type} [CommRing S] [Algebra k S] (t : Sˣ) : Points k (GL2 k) S :=
  torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (cocharacterPoint ((gl2Split (k := k)).rootDatum.toLinearMap.flip
      ((gl2Split (k := k)).twoRhoCheck gl2Base)) t)

lemma one_val (i j : Fin 2) :
    (1 : Points k (GL2 k) R).val.ofConv (x i j) = if i = j then 1 else 0 := by
  rw [Units.val_one, AlgHom.convOne_def]
  simp only [AlgHom.comp_apply, Algebra.ofId_apply]
  rw [counit_x]
  split_ifs <;> simp

lemma lpt_inv (t : Rˣ) : (lpt t : Points k (GL2 k) R)⁻¹ = lpt t⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (point_ext fun i j => ?_)
  rw [mul_val, one_val]
  fin_cases i <;> fin_cases j <;> simp [lpt, cocharPoint_val, Fin.sum_univ_two]

lemma T_one_mul_T_neg_one : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : R[T;T⁻¹]) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

lemma T_neg_one_mul_T_neg_one :
    (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) : R[T;T⁻¹]) =
      LaurentPolynomial.T (-2) := by
  rw [← LaurentPolynomial.T_add]; norm_num

lemma universalUnit_inv : (↑(universalUnit R)⁻¹ : R[T;T⁻¹]) = LaurentPolynomial.T (-1) :=
  Units.inv_eq_of_mul_eq_one_right T_one_mul_T_neg_one

lemma conj_val (g : Points k (GL2 k) R) (i j : Fin 2) :
    ((gl2Split (k := k)).conjTwoRhoCheck gl2Base g).val.ofConv (x i j) =
      ![![LaurentPolynomial.C (g.val.ofConv (x 0 0)),
          LaurentPolynomial.T 2 * LaurentPolynomial.C (g.val.ofConv (x 0 1))],
        ![LaurentPolynomial.T (-2) * LaurentPolynomial.C (g.val.ofConv (x 1 0)),
          LaurentPolynomial.C (g.val.ofConv (x 1 1))]] i j := by
  show (lpt (universalUnit R) * pointsMap k (GL2 k)
    (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g *
      (lpt (universalUnit R))⁻¹).val.ofConv (x i j) = _
  rw [lpt_inv]
  simp only [mul_val, Fin.sum_univ_two, lpt, cocharPoint_val]
  have h := universalUnit_inv (R := R)
  simp only [universalUnit] at h
  fin_cases i <;> fin_cases j <;> simp [pointsMap, universalUnit, h]

lemma isUnit_det_point (g : Points k (GL2 k) R) :
    IsUnit (g.val.ofConv (x 0 0) * g.val.ofConv (x 1 1) -
      g.val.ofConv (x 0 1) * g.val.ofConv (x 1 0)) := by
  refine IsUnit.of_mul_eq_one (g.val.ofConv dinv) ?_
  have := congrArg g.val.ofConv (det_mul_dinv (k := k))
  simpa using this

/-- `B(R)` for `GL₂` and the base `{e₁ - e₂}`: the upper triangular matrices, `x₁₀ = 0`. -/
lemma mem_borel_iff (g : Points k (GL2 k) R) :
    g ∈ (gl2Split (k := k)).borel gl2Base R ↔ g.val.ofConv (x 1 0) = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h := hφ (x 1 0)
    rw [conj_val] at h
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h
    have h2 : Polynomial.toLaurent (Polynomial.X ^ 2 * φ (x 1 0)) =
        Polynomial.toLaurent (Polynomial.C (g.val.ofConv (x 1 0))) := by
      rw [map_mul, h, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, ← mul_assoc,
        ← LaurentPolynomial.T_add]
      norm_num
    have h3 := congrArg (Polynomial.coeff · 0) (Polynomial.toLaurent_injective h2)
    simpa using h3.symm
  · intro h0
    have hv : IsUnit (Polynomial.C (g.val.ofConv (x 0 0)) * Polynomial.C (g.val.ofConv (x 1 1)) -
        Polynomial.X ^ 2 * Polynomial.C (g.val.ofConv (x 0 1)) * 0 : Polynomial R) := by
      have := (isUnit_det_point g).map (Polynomial.C : R →+* Polynomial R)
      simpa [h0] using this
    refine ⟨fun h => liftGL2 (k := k) ![![Polynomial.C (g.val.ofConv (x 0 0)),
        Polynomial.X ^ 2 * Polynomial.C (g.val.ofConv (x 0 1))],
        ![0, Polynomial.C (g.val.ofConv (x 1 1))]] hv h, fun h => ?_⟩
    have key : ((Polynomial.toLaurentAlg (R := R)).restrictScalars k).comp (liftGL2 (k := k)
        ![![Polynomial.C (g.val.ofConv (x 0 0)),
          Polynomial.X ^ 2 * Polynomial.C (g.val.ofConv (x 0 1))],
        ![0, Polynomial.C (g.val.ofConv (x 1 1))]] hv) =
        ((gl2Split (k := k)).conjTwoRhoCheck gl2Base g).val.ofConv := by
      refine algHom_ext fun i j => ?_
      rw [AlgHom.comp_apply, conj_val]
      erw [liftGL2_x]
      fin_cases i <;> fin_cases j <;> simp [h0, Polynomial.toLaurent_X_pow]
    exact AlgHom.congr_fun key h

end BorelPoints

section BaseChange
open Limits
open scoped CategoryTheory.Obj
variable (A : Type) [CommRing A] (K : Type) [Field K] [Algebra A K]

lemma isUnit_det_tmul : IsUnit ((1 : K) ⊗ₜ[A] x 0 0 * (1 ⊗ₜ[A] x 1 1) -
    (1 ⊗ₜ[A] x 0 1) * (1 ⊗ₜ[A] x 1 0) : K ⊗[A] GL2 A) := by
  refine IsUnit.of_mul_eq_one (1 ⊗ₜ[A] dinv) ?_
  have := congrArg (Algebra.TensorProduct.includeRight (R := A) (A := K)) (det_mul_dinv (k := A))
  rw [map_mul, map_sub, map_mul, map_mul, map_one] at this
  exact this

/-- `K[GL₂] → K ⊗_A A[GL₂]`, `x_{ij} ↦ 1 ⊗ x_{ij}`. -/
def bcAlg : GL2 K →ₐ[K] K ⊗[A] GL2 A := liftGL2 (fun i j => 1 ⊗ₜ x i j) (isUnit_det_tmul A K)

lemma bcAlg_x (i j : Fin 2) : bcAlg A K (x i j) = 1 ⊗ₜ x i j := liftGL2_x _ _ _ _

/-- `K ⊗_A A[GL₂] → K[GL₂]`. -/
def bcInv : K ⊗[A] GL2 A →ₐ[K] GL2 K :=
  letI : Algebra A (GL2 K) := ((algebraMap K (GL2 K)).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K (GL2 K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId K (GL2 K))
    (liftGL2 (k := A) (fun i j => x i j) (IsUnit.of_mul_eq_one _ det_mul_dinv))
    (fun _ _ => Commute.all _ _)

lemma bcInv_tmul (c : K) (i j : Fin 2) : bcInv A K (c ⊗ₜ x i j) = algebraMap K _ c * x i j := by
  simp [bcInv]

lemma bc_comul (i j : Fin 2) : Bialgebra.comulAlgHom K (K ⊗[A] GL2 A) (1 ⊗ₜ x i j) =
    ∑ l, ((1 : K) ⊗ₜ[A] x i l) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] x l j) := by
  refine (RingHom.congr_fun
    (Bialgebra.comul_includeRight (R := A) (A := K) (B := GL2 A)) (x i j)).trans ?_
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, comul_x, map_sum,
    Algebra.TensorProduct.mapRingHom_tmul]
  rfl

lemma bc_counit (i j : Fin 2) : Bialgebra.counitAlgHom K (K ⊗[A] GL2 A) (1 ⊗ₜ x i j) =
    if i = j then 1 else 0 := by
  have := AlgHom.congr_fun
    (Bialgebra.counitAlgHom_comp_includeRight (R := A) (A := K) (B := GL2 A)) (x i j)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, counit_x] at this
  rw [this]; split_ifs <;> simp

/-- `K[GL₂] ≅ K ⊗_A A[GL₂]` is a bialgebra map: base change of `GL₂`. -/
def bcBialg : GL2 K →ₐc[K] K ⊗[A] GL2 A := BialgHom.ofAlgHom (bcAlg A K)
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, bcAlg_x, bc_counit, counit_x])
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, bcAlg_x, bc_comul]
    simp [bcAlg_x])

/-- `K[GL₂] ≅ K ⊗_A A[GL₂]`. -/
def bcEquiv : GL2 K ≃ₐ[K] K ⊗[A] GL2 A := AlgEquiv.ofAlgHom (bcAlg A K) (bcInv A K)
  (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun i j => by
    simp [bcInv_tmul, bcAlg_x]))
  (algHom_ext fun i j => by simp [bcAlg_x, bcInv_tmul])

end BaseChange

section Schemes
open Limits
open scoped CategoryTheory.Obj
variable (A : Type) [CommRing A]

/-- `GL₂` over `Spec A`. -/
abbrev GS : Over (Spec (.of A)) := (Spec (.of (GL2 A))).asOver (Spec (.of A))

/-- The upper triangular Borel `B` over `Spec A`. -/
abbrev BS : Over (Spec (.of A)) := (Spec (.of (Bor A))).asOver (Spec (.of A))

/-- The closed immersion `B ↪ GL₂` over `Spec A`. -/
abbrev iB : BS A ⟶ GS A :=
  (Spec.map (CommRingCat.ofHom (πAlg (k := A)).toRingHom)).asOver (Spec (.of A))

instance : IsMonHom (iB A) :=
  ((bialgSpec (.of A)).map (CommBialgCat.ofHom (πBor (k := A))).op).isMonHom_hom

variable (K : Type) [Field K] [Algebra A K]

/-- The base change iso `Spec T ×_{Spec A} Spec K ≅ Spec (K ⊗_A T)` over `Spec K`. -/
abbrev bcIso (T : Type) [CommRing T] [Algebra A T] :
    (Over.pullback (Spec (.of K) ↘ Spec (.of A))).obj ((Spec (.of T)).asOver (Spec (.of A))) ≅
      (Spec (.of (K ⊗[A] T))).asOver (Spec (.of K)) :=
  (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' A K T).asOver (Spec (.of K))

/-- `Spec (K ⊗_A A[GL₂]) → Spec K[GL₂]`. -/
abbrev bcHom : (Spec (.of (K ⊗[A] GL2 A))).asOver (Spec (.of K)) ⟶
    (Spec (.of (GL2 K))).asOver (Spec (.of K)) :=
  (Spec.map (CommRingCat.ofHom (bcAlg A K).toRingHom)).asOver (Spec (.of K))

instance : IsMonHom (bcHom A K) :=
  ((bialgSpec (.of K)).map (CommBialgCat.ofHom (bcBialg A K)).op).isMonHom_hom

instance : IsIso (bcHom A K) := by
  have : IsIso (CommRingCat.ofHom (bcAlg A K).toRingHom) :=
    (bcEquiv A K).toRingEquiv.toCommRingCatIso.isIso_hom
  have : IsIso (bcHom A K).left := inferInstanceAs (IsIso (Spec.map _))
  exact isIso_of_reflects_iso (bcHom A K) (Over.forget _)

/-- The geometric fibre of `GL₂` is `GL₂` over `K`, split reductive. -/
def gl2Model : SplitReductiveModel ((Over.pullback (Spec (.of K) ↘ Spec (.of A))).obj (GS A)) where
  H := GL2 K
  ι := Bool
  X := XG
  Y := ℤ × ℤ
  split := gl2Split
  iso := bcIso A K (GL2 A) ≪≫ asIso (bcHom A K)
  isMonHom := by
    rw [Iso.trans_hom, asIso_hom]
    have : IsMonHom (bcIso A K (GL2 A)).hom :=
      inferInstanceAs (IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' A K (GL2 A)).hom.asOver
        (Spec (.of K))))
    infer_instance

/-- `K ⊗_A A[GL₂] → K ⊗_A A[B]`. -/
abbrev bcπ : K ⊗[A] GL2 A →ₐ[K] K ⊗[A] Bor A :=
  Algebra.TensorProduct.map (AlgHom.id K K) (πAlg (k := A))

lemma psi_hom_fst (T : Type) [CommRing T] [Algebra A T] :
    (pullbackSpecIso' A K T).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := K) (B := T))) =
      pullback.fst _ _ := pullbackSpecIso_hom_fst A K T

lemma psi_hom_snd (T : Type) [CommRing T] [Algebra A T] :
    (pullbackSpecIso' A K T).hom ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := T)))) =
      pullback.snd _ _ := pullbackSpecIso_hom_snd A K T

lemma psi_inv_fst (T : Type) [CommRing T] [Algebra A T] :
    (pullbackSpecIso' A K T).inv ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := K) (B := T))) :=
  pullbackSpecIso_inv_fst A K T

lemma psi_inv_snd (T : Type) [CommRing T] [Algebra A T] :
    (pullbackSpecIso' A K T).inv ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := T)))) :=
  pullbackSpecIso_inv_snd A K T

lemma bc_natural_left :
    pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (πAlg (k := A)).toRingHom))
      (pullback.snd (Spec (.of (Bor A)) ↘ Spec (.of A)) (Spec (.of K) ↘ Spec (.of A)))
      (by rw [Category.assoc, ← pullback.condition]
          simp [specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) ≫
      (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' A K (GL2 A)).hom =
    (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' A K (Bor A)).hom ≫
      Spec.map (CommRingCat.ofHom (bcπ A K).toRingHom) := by
  rw [← cancel_mono (pullbackSpecIso' A K (GL2 A)).inv]
  have hL : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A)
      (A := K) (B := GL2 A)) ≫ CommRingCat.ofHom (bcπ A K).toRingHom =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    ext c; simp
  have hR : CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
      (R := A) (A := K) (B := GL2 A))) ≫ CommRingCat.ofHom (bcπ A K).toRingHom =
      CommRingCat.ofHom (πAlg (k := A)).toRingHom ≫
        CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
          (R := A) (A := K) (B := Bor A))) := by
    ext c; simp
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    simp only [psi_inv_fst, ← Spec.map_comp, hL, pullbackSymmetry_hom_comp_fst,
      pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_snd]
    rw [psi_hom_fst, pullbackSymmetry_hom_comp_fst]
  · simp only [Category.assoc]
    simp only [psi_inv_snd, ← Spec.map_comp, hR]
    simp only [Spec.map_comp, reassoc_of% (psi_hom_snd A K (Bor A)),
      pullbackSymmetry_hom_comp_snd_assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
      pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_fst_assoc]

lemma bc_natural : (Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A) ≫
    (bcIso A K (GL2 A)).hom = (bcIso A K (Bor A)).hom ≫
      (Spec.map (CommRingCat.ofHom (bcπ A K).toRingHom)).asOver (Spec (.of K)) := by
  ext1
  exact bc_natural_left A K

open scoped MonObj in
lemma bc_key {R : Type} [CommRing R] [Algebra K R] (β : K ⊗[A] Bor A →ₐ[K] R) :
    (Spec.mapMulEquiv (WithConv.toConv β) ≫ (bcIso A K (Bor A)).inv) ≫
      (Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A) ≫ (gl2Model A K).iso.hom =
      Spec.mapMulEquiv (WithConv.toConv (β.comp ((bcπ A K).comp (bcAlg A K)))) := by
  have h := bc_natural A K
  rw [← Iso.inv_comp_eq] at h
  change _ ≫ _ ≫ (bcIso A K (GL2 A)).hom ≫ bcHom A K = _
  simp only [Category.assoc]
  rw [reassoc_of% h]
  ext1
  simp only [Over.comp_left]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

open scoped MonObj in
/-- The geometric fibre of `B ↪ GL₂` is the Borel of the positive root `e₁ - e₂` of `GL₂`. -/
theorem isSplitBorel_bc :
    IsSplitBorelSubgroup ((Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A)) := by
  refine ⟨gl2Model A K, gl2Base, fun R _ _ g => ?_⟩
  refine (mem_borel_iff (k := K) (R := R) g).trans ?_
  constructor
  · intro h0
    have hu : IsUnit (![g.val.ofConv (x 0 0), g.val.ofConv (x 0 1), g.val.ofConv (x 1 1)] 0 *
        ![g.val.ofConv (x 0 0), g.val.ofConv (x 0 1), g.val.ofConv (x 1 1)] 2) := by
      have := isUnit_det_point (k := K) (R := R) g
      rw [h0, mul_zero, sub_zero] at this
      exact this
    letI : Algebra A R := ((algebraMap K R).comp (algebraMap A K)).toAlgebra
    haveI : IsScalarTower A K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let β : K ⊗[A] Bor A →ₐ[K] R := Algebra.TensorProduct.lift (Algebra.ofId K R)
      (liftBor _ hu) (fun _ _ => Commute.all _ _)
    refine ⟨Spec.mapMulEquiv (WithConv.toConv β) ≫ (bcIso A K (Bor A)).inv, ?_⟩
    rw [bc_key]
    congr 1
    refine WithConv.ofConv_injective (algHom_ext fun i j => ?_)
    simp only [AlgHom.comp_apply, bcAlg_x, WithConv.ofConv_toConv]
    simp only [bcπ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, πAlg_x, β,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [h0] <;> rfl
  · rintro ⟨y, hy⟩
    set β := (Spec.mapMulEquiv.symm (y ≫ (bcIso A K (Bor A)).hom)).ofConv
    have hyz : y = Spec.mapMulEquiv (WithConv.toConv β) ≫ (bcIso A K (Bor A)).inv := by
      have : Spec.mapMulEquiv (WithConv.toConv β) = y ≫ (bcIso A K (Bor A)).hom := by
        simp only [β, WithConv.toConv_ofConv, MulEquiv.apply_symm_apply]
      rw [this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hyz, bc_key] at hy
    have := congrArg (fun f => f.ofConv (x 1 0)) (Spec.mapMulEquiv.injective hy)
    simp only [WithConv.ofConv_toConv, AlgHom.comp_apply, bcAlg_x] at this
    rw [← this]
    simp [bcπ, πAlg_x]

end Schemes

section Instance
open Limits
open scoped CategoryTheory.Obj

lemma ker_specMap_eq_bot {R S : CommRingCat.{0}} (g : R ⟶ S) (hg : Function.Injective g) :
    (Spec.map g).ker = ⊥ := by
  rw [Scheme.ker_of_isAffine]
  have hnat := Scheme.ΓSpecIso_naturality g
  have hinj : Function.Injective (Spec.map g).appTop := by
    intro a b hab
    have h1 : (Scheme.ΓSpecIso S).hom ((Spec.map g).appTop a) =
        (Scheme.ΓSpecIso S).hom ((Spec.map g).appTop b) := by rw [hab]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hnat, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at h1
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 (hg h1)
  rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
  refine le_antisymm (Scheme.IdealSheafData.le_of_isAffine ?_) bot_le
  simp

variable (A : Type) [CommRing A] [IsDomain A]

lemma ker_fst_eq_bot (T : Type) [CommRing T] [Algebra A T]
    (h : Function.Injective (algebraMap A T)) :
    (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Bor A))))
      (Spec.map (CommRingCat.ofHom (algebraMap A T)))).ker = ⊥ := by
  rw [← pullbackSpecIso_hom_fst A (Bor A) T, Scheme.Hom.ker_comp_of_isIso]
  apply ker_specMap_eq_bot
  have hflat := Module.Flat.lTensor_preserves_injective_linearMap (M := Bor A)
    (Algebra.linearMap A T) h
  intro b c hbc
  apply (TensorProduct.rid A (Bor A)).symm.injective
  apply hflat
  simpa using hbc

theorem ker_generic_eq_bot :
    (pullback.fst (BS A).hom
      ((Spec (.of A)).fromSpecResidueField (genericPoint (Spec (.of A))))).ker = ⊥ := by
  obtain ⟨φ, hφ⟩ : ∃ φ, (Spec (.of A)).fromSpecResidueField (genericPoint (Spec (.of A))) =
      Spec.map φ := ⟨_, (Spec.map_preimage _).symm⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p⟩ : Nonempty (Spec ((Spec (.of A)).residueField (genericPoint (Spec (.of A))))) :=
      inferInstance
    have hp := Scheme.fromSpecResidueField_apply (X := Spec (.of A)) _ p
    have hp' : (Spec.map φ) p = (⊥ : PrimeSpectrum A) :=
      (hφ ▸ hp).trans (genericPoint_eq_bot_of_affine (.of A))
    have : a ∈ ((Spec.map φ) p).asIdeal := by
      show φ a ∈ p.asIdeal
      rw [ha]; exact zero_mem _
    rw [hp'] at this
    simpa using this
  rw [hφ]
  let _ : Algebra A ((Spec (.of A)).residueField (genericPoint (Spec (.of A)))) :=
    φ.hom.toAlgebra
  have := ker_fst_eq_bot A _ hinj
  exact this

end Instance

end BruhatTitsSanity

/-- Test, for `G = GL₂`: the upper triangular Borel `B ×_ℚ 𝔸¹ ⊆ GL₂ ×_ℚ 𝔸¹` over the curve
`C = 𝔸¹_ℚ = Spec ℚ[t]` is a Borel subgroup: a closed subgroup, flat over `ℚ[t]` (so the schematic
closure of its generic fibre), whose geometric generic fibre is the Borel `B(R) = {x₁₀ = 0}` of the
positive root `e₁ - e₂` (not its unipotent radical). -/
theorem isBorelSubgroup_upperTriangular_gl2 :
    IsBorelSubgroup (C := Spec (.of (Polynomial ℚ))) (BruhatTitsSanity.iB (Polynomial ℚ)) where
  isClosedImmersion := IsClosedImmersion.spec_of_surjective _ BruhatTitsSanity.πAlg_surjective
  ker_eq_bot := BruhatTitsSanity.ker_generic_eq_bot _
  isSplitBorel := by
    obtain ⟨φ, hφ⟩ : ∃ φ, geometricPointAt (Spec (.of (Polynomial ℚ)))
        (genericPoint (Spec (.of (Polynomial ℚ)))) = Spec.map φ :=
      ⟨_, (Spec.map_preimage _).symm⟩
    rw [hφ]
    let _ : Algebra (Polynomial ℚ) (AlgebraicClosure ((Spec (.of (Polynomial ℚ))).residueField
      (genericPoint (Spec (.of (Polynomial ℚ)))))) := φ.hom.toAlgebra
    exact BruhatTitsSanity.isSplitBorel_bc _ _

/-- Non-instance: a Borel subgroup contains the identity (`1 ∈ B(K)`), so an empty `ℬ` is never a
split Borel subgroup, whatever `𝒢` and its split model. -/
theorem not_isSplitBorelSubgroup_of_isEmpty {K : Type u} [Field K] {𝒢 ℬ : Over (Spec (.of K))}
    [GrpObj 𝒢] (i : ℬ ⟶ 𝒢) [IsEmpty ℬ.left] : ¬ IsSplitBorelSubgroup i := by
  rintro ⟨M, b, h⟩
  have h1 : (1 : HopfAlgebra.Points K M.H K) ∈ M.split.borel b K :=
    ⟨fun h => Polynomial.C (algebraMap K K (Coalgebra.counit h)), fun h => by
      simp [HopfAlgebra.SplitReductiveGroup.conjTwoRhoCheck]⟩
  obtain ⟨y, -⟩ := (h K 1).mp h1
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact IsEmpty.false (y.left p)

/-- Degenerate non-instance: the map `𝒢 → 1` to the trivial group is not a Borel subgroup when
`𝒢 → C` is not injective (a Borel subgroup is a closed immersion). -/
theorem not_isBorelSubgroup_toUnit {C : Scheme.{u}} [IrreducibleSpace C] {𝒢 : Over C} [GrpObj 𝒢]
    (h𝒢 : ¬ Function.Injective 𝒢.hom.base) : ¬ IsBorelSubgroup (toUnit 𝒢) := by
  intro h
  have := h.isClosedImmersion
  have e : (toUnit 𝒢).left = 𝒢.hom := by simp
  exact h𝒢 (e ▸ (toUnit 𝒢).left.isClosedEmbedding.injective)

end AlgebraicGeometry
