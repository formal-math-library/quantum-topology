/-
Khovanov's chains of formal complexes as chains of disoriented complexes.
-/
import Canon.BarNatan.GradedHomology
import Canon.Bridge.Proofs.BarNatan.KhovanovValue
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Bridge.Proofs.ClarkMorrisonWalker.GaussianHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue

/-!
# Khovanov's chains as chains of disoriented complexes

A formal complex over `Cob³/l(∅)` has two complexes of modules: that of Khovanov's field theory
over the integers, and, its cobordisms read as seamless surfaces over the Gaussian integers, that
of the tautological field theory.  Reading a labelling as the discs that it names maps the first
to the second, and makes the second the extension of the first to the Gaussian integers.

## Main definitions

* `ClarkMorrisonWalker.undottedSum`: the tautological field theory on formal sums;
* `ClarkMorrisonWalker.plainChains`: the chains of seamless surfaces over the Gaussian integers;
* `ClarkMorrisonWalker.labelledChain`: the map between the two complexes.

## Main results

* `ClarkMorrisonWalker.labelledChain_map`: naturality;
* `ClarkMorrisonWalker.isGaussianExtension_labelledChain`.
-/

noncomputable section

open CategoryTheory
open BarNatan (Cob3l khovanovTQFT tqftComplex toUndotted matToUndotted komToUndotted
  stateLabelling)
open Canon.BarNatan (UndottedCob dottedHomMap localToDotted changeLocalHom)
open Canon.LinkHomology (KhovanovLabel)
open Canon.ClarkMorrisonWalker (UndottedDisorientedCob TautologicalModule DisorientedLocalCob
  dottedDisorientedRelations plainFunctor plainDiscs mapMatrices gaussianUnitI)

namespace ClarkMorrisonWalker

section sum

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The tautological field theory on one formal sum: families of cobordisms from the empty
smoothing to the summands. -/
abbrev UndottedSum (M : Mat_ (UndottedDisorientedCob R ω)) : Type 1 :=
  ∀ p : M.ι, TautologicalModule R ω (M.X p).smoothing

variable {R ω}

/-- A matrix glues its entries on top and sums. -/
def undottedAct {M N : Mat_ (UndottedDisorientedCob R ω)} (x : M ⟶ N) :
    UndottedSum R ω M →ₗ[R] UndottedSum R ω N :=
  LinearMap.pi fun q => ∑ p : M.ι,
    (Linear.rightComp R
      (DisorientedLocalCob.of Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty :
        DisorientedLocalCob (dottedDisorientedRelations R ω))
      (Canon.ClarkMorrisonWalker.dottedMap (x p q))) ∘ₗ LinearMap.proj p

theorem undottedAct_apply {M N : Mat_ (UndottedDisorientedCob R ω)} (x : M ⟶ N)
    (v : UndottedSum R ω M) (q : N.ι) :
    undottedAct x v q = ∑ p : M.ι, v p ≫ Canon.ClarkMorrisonWalker.dottedMap (x p q) := by
  simp [undottedAct]

variable (R ω) in
/-- The tautological field theory on formal sums of undotted disoriented cobordisms. -/
def undottedSum : Mat_ (UndottedDisorientedCob R ω) ⥤ ModuleCat.{1} R where
  obj M := ModuleCat.of R (UndottedSum R ω M)
  map x := ModuleCat.ofHom (undottedAct x)
  map_id M := by
    classical
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (undottedAct_apply (𝟙 M) v q).trans ?_
    rw [Finset.sum_eq_single q]
    · rw [Mat_.id_apply_self]
      exact (congrArg (v q ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
    · intro p _ hp
      rw [Mat_.id_apply_of_ne _ _ _ hp]
      exact (congrArg (v p ≫ ·) (Functor.map_zero _ _ _)).trans Limits.comp_zero
    · simp
  map_comp {M N P} x y := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (undottedAct_apply (x ≫ y) v q).trans (Eq.trans ?_
      ((undottedAct_apply y (undottedAct x v) q).trans
        (Finset.sum_congr rfl fun p _ => congrArg (· ≫ _) (undottedAct_apply x v p))).symm)
    simp only [Mat_.comp_apply, Canon.ClarkMorrisonWalker.dottedMap_sum,
      Canon.ClarkMorrisonWalker.dottedMap_comp, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.assoc]
    rw [Finset.sum_comm]

instance : (undottedSum R ω).Additive where
  map_add {M N x y} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (undottedAct_apply (x + y) v q).trans
      (Eq.trans ?_ (congrArg₂ (· + ·) (undottedAct_apply x v q) (undottedAct_apply y v q)).symm)
    refine (Finset.sum_congr rfl fun p _ => ?_).trans Finset.sum_add_distrib
    exact (congrArg (v p ≫ ·) (UndottedDisorientedCob.toDotted R ω).map_add).trans
      (Preadditive.comp_add _ _ _ _ _ _)

/-- The seamless discs of the labellings are all cobordisms, in one way. -/
theorem bijective_plainDiscs (C : Type) [Fintype C] [DecidableEq C] :
    Function.Bijective (plainDiscs GaussianInt gaussianUnitI C) := by
  have hg : Function.Bijective (Canon.ClarkMorrisonWalker.plainHom
      (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty)
      (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C)
      GaussianInt gaussianUnitI) :=
    ⟨Canon.ClarkMorrisonWalker.plainHom_injective,
      Canon.ClarkMorrisonWalker.plainHom_surjective _ _ _ _⟩
  exact hg.comp (Canon.BarNatan.discEquiv GaussianInt
    (Canon.BarNatan.LocalCob.mk (Canon.BarNatan.Smoothing.ofCircles C))).bijective

end sum

/-- Seamless surfaces with integral coefficients as disoriented ones over the Gaussian
integers. -/
abbrev plainMat :
    Mat_ (UndottedCob ℤ 0) ⥤ Mat_ (UndottedDisorientedCob GaussianInt gaussianUnitI) :=
  UndottedCob.changeRingMat (Int.castRingHom GaussianInt) 0 ⋙
    mapMatrices (plainFunctor GaussianInt gaussianUnitI)

/-- The chains of the tautological field theory of seamless surfaces over the Gaussian
integers. -/
abbrev plainChains : Mat_ (UndottedCob ℤ 0) ⥤ ModuleCat.{1} GaussianInt :=
  plainMat ⋙ undottedSum GaussianInt gaussianUnitI

/-- Khovanov's chains of a formal sum. -/
abbrev khovanovSum : Mat_ (Cob3l 0) ⥤ ModuleCat.{0} ℤ :=
  Mat_.lift (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget)

/-- The labels of a state as the labels of the circles, over the Gaussian integers. -/
def labelsOf (X : Cob3l 0) : (Finset (Cob3l.smoothing X).Loop → ℤ) →+
    (((toUndotted.obj X).smoothing.Circle → KhovanovLabel) → GaussianInt) :=
  AddMonoidHom.mk' (fun v x => ((v ((stateLabelling _).symm x) : ℤ) : GaussianInt))
    fun v w => funext fun x => by simp

/-- The labels of a chain at a summand. -/
def componentLabels (M : Mat_ (Cob3l 0)) (p : M.ι) : khovanovSum.obj M →+
    (((toUndotted.obj (M.X p)).smoothing.Circle → KhovanovLabel) → GaussianInt) :=
  (labelsOf (M.X p)).comp (Limits.biproduct.π
    (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom.toAddMonoidHom

/-- **Khovanov's chains as chains of seamless surfaces**: each labelling as its discs. -/
def labelledChain (M : Mat_ (Cob3l 0)) :
    khovanovSum.obj M →+ plainChains.obj (matToUndotted.obj M) where
  toFun v p := plainDiscs GaussianInt gaussianUnitI _ (componentLabels M p v)
  map_zero' := funext fun p => (congrArg _ (map_zero (componentLabels M p))).trans (map_zero _)
  map_add' v w := funext fun p =>
    (congrArg _ (map_add (componentLabels M p) v w)).trans (map_add _ _ _)

/-- A sum of maps of modules applied to an element. -/
theorem sum_hom_apply {S : Type} [Ring S] {A B : ModuleCat.{0} S} {ι : Type} [Fintype ι]
    (g : ι → (A ⟶ B)) (v : A) : (∑ i, g i).hom v = ∑ i, (g i).hom v := by
  simp [ModuleCat.hom_sum]

/-- A component of the value of a matrix is the sum over the summands. -/
theorem π_khovanovSum_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (v : khovanovSum.obj M) (q : N.ι) :
    Limits.biproduct.π (fun q => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (N.X q)) q
        (khovanovSum.map f v) =
      ∑ p : M.ι, (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).map (f p q)
        (Limits.biproduct.π
          (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p v) := by
  have e : khovanovSum.map f ≫ Limits.biproduct.π
      (fun q => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (N.X q)) q =
      ∑ p : M.ι, Limits.biproduct.π _ p ≫
        (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).map (f p q) :=
    (Limits.biproduct.matrix_π _ _).trans Limits.biproduct.desc_eq
  refine (congr($(e).hom v)).trans ?_
  exact sum_hom_apply _ v

/-- The value of a linear map of integral families, cast, from its values at the standard
families. -/
theorem cast_linearMap_apply {α β : Type} [Fintype α] [DecidableEq α]
    (L : (α → ℤ) →ₗ[ℤ] β → ℤ) (w : α → ℤ) (y : β) :
    ((L w y : ℤ) : GaussianInt) =
      ∑ x, (L (Pi.single x 1) y : GaussianInt) * (w x : GaussianInt) := by
  conv_lhs => rw [← Finset.univ_sum_single w, _root_.map_sum, Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Pi.single x (w x) = w x • (Pi.single x 1 : α → ℤ) by rw [← Pi.single_smul]; simp,
    map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_comm]

/-- Khovanov's map and the map of seamless surfaces agree on the labels. -/
theorem labelsOf_map {X Y : Cob3l 0} (f : X ⟶ Y)
    (v : (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj X) :
    labelsOf Y ((khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).map f v) =
      dottedHomMap GaussianInt _ _ (localToDotted _ _
        (changeLocalHom (Int.castRingHom GaussianInt) _ _ (toUndotted.map f).1))
        (labelsOf X v) := by
  funext y
  refine Eq.trans ?_ (Canon.LinkHomology.dottedHomMap_changeLocalHom _ _ _).symm
  show (((BarNatan.khovanovFunctor.map f).hom v ((stateLabelling _).symm y) : ℤ) : GaussianInt) = _
  refine (congrArg Int.cast (BarNatan.khovanovFunctor_map_apply f v _)).trans ?_
  refine (congrArg Int.cast (congrArg (dottedHomMap ℤ _ _ (localToDotted _ _ (toUndotted.map f).1)
    fun x => v ((stateLabelling _).symm x)) ((stateLabelling _).apply_symm_apply y))).trans ?_
  classical
  exact cast_linearMap_apply _ _ _

/-- **Naturality.** -/
theorem labelledChain_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (v : khovanovSum.obj M) :
    plainChains.map (matToUndotted.map f) (labelledChain M v) =
      labelledChain N (khovanovSum.map f v) := by
  funext q
  refine (undottedAct_apply (plainMat.map (matToUndotted.map f)) _ q).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => plainDiscs GaussianInt gaussianUnitI
    (toUndotted.obj (N.X q)).smoothing.Circle (labelsOf (N.X q) w))
      (π_khovanovSum_map f v q)).symm
  refine Eq.trans ?_ ((map_sum
    ((plainDiscs GaussianInt gaussianUnitI
      (toUndotted.obj (N.X q)).smoothing.Circle).toAddMonoidHom.comp (labelsOf (N.X q))) _ _).symm)
  refine Finset.sum_congr rfl fun (p : M.ι) _ => ?_
  refine Eq.trans ?_ (congrArg (plainDiscs GaussianInt gaussianUnitI
    (toUndotted.obj (N.X q)).smoothing.Circle) (labelsOf_map (f p q) _).symm)
  exact Canon.ClarkMorrisonWalker.plainDiscs_comp_plainFunctor
    ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map (toUndotted.map (f p q)))
    (componentLabels M p v)

/-- Every chain of seamless surfaces is that of two integral chains, the second times `i`, in one
way. -/
theorem exists_labelledChain_eq (M : Mat_ (Cob3l 0)) (y : plainChains.obj (matToUndotted.obj M)) :
    ∃ a b, labelledChain M a + (⟨0, 1⟩ : GaussianInt) • labelledChain M b = y := by
  classical
  have h : ∀ p : M.ι, ∃ a b : Finset (Cob3l.smoothing (M.X p)).Loop → ℤ,
      plainDiscs GaussianInt gaussianUnitI _ (labelsOf (M.X p) a +
        (⟨0, 1⟩ : GaussianInt) • labelsOf (M.X p) b) = y p := fun p => by
    obtain ⟨w, hw⟩ := (bijective_plainDiscs _).2 (y p)
    refine ⟨fun S => (w (stateLabelling _ S)).re, fun S => (w (stateLabelling _ S)).im, ?_⟩
    rw [← hw]
    refine congrArg _ (funext fun x => ?_)
    refine Eq.trans ?_ (congrArg w ((stateLabelling (Cob3l.smoothing (M.X p))).apply_symm_apply x))
    have hc : ∀ c : GaussianInt, (c.re : GaussianInt) + (⟨0, 1⟩ : GaussianInt) * c.im = c :=
      fun c => by ext <;> simp
    exact hc _
  choose a b hab using h
  let fam := fun (c : ∀ p : M.ι, Finset (Cob3l.smoothing (M.X p)).Loop → ℤ) =>
    ∑ p : M.ι, Limits.biproduct.ι
      (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p (c p)
  have hπ : ∀ c p, componentLabels M p (fam c) = labelsOf (M.X p) (c p) := fun c p => by
    refine congrArg (labelsOf (M.X p)) ?_
    refine (_root_.map_sum (Limits.biproduct.π
      (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom _ _).trans ?_
    rw [Finset.sum_eq_single p]
    · exact congr($(Limits.biproduct.ι_π_self
        (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom (c p))
    · exact fun q _ hq => congr($(Limits.biproduct.ι_π_ne
        (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) hq).hom (c q))
    · simp
  refine ⟨fam a, fam b, funext fun p => ?_⟩
  refine Eq.trans ?_ (hab p)
  refine Eq.trans ?_ ((map_add (plainDiscs GaussianInt gaussianUnitI
    (toUndotted.obj (M.X p)).smoothing.Circle) _ _).trans
      (congrArg (plainDiscs GaussianInt gaussianUnitI (toUndotted.obj (M.X p)).smoothing.Circle
        (labelsOf (M.X p) (a p)) + ·) (map_smul _ _ _))).symm
  exact congrArg₂ (fun u w => plainDiscs GaussianInt gaussianUnitI
    (toUndotted.obj (M.X p)).smoothing.Circle u + (⟨0, 1⟩ : GaussianInt) •
      plainDiscs GaussianInt gaussianUnitI (toUndotted.obj (M.X p)).smoothing.Circle w)
    (hπ a p) (hπ b p)

/-- Only zero chains give the zero chain. -/
theorem labelledChain_eq_zero (M : Mat_ (Cob3l 0)) (a b : khovanovSum.obj M)
    (h : labelledChain M a + (⟨0, 1⟩ : GaussianInt) • labelledChain M b = 0) :
    a = 0 ∧ b = 0 := by
  classical
  have hzero : ∀ v : khovanovSum.obj M, (∀ p : M.ι, Limits.biproduct.π
      (fun p => (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p v = 0) → v = 0 :=
    fun v hv => by
      refine (congr($(Limits.biproduct.total (f := fun p =>
        (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p))).hom v)).symm.trans ?_
      exact (sum_hom_apply _ v).trans
        (Finset.sum_eq_zero fun p _ => (congrArg (Limits.biproduct.ι (fun p =>
          (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom (hv p)).trans
            (map_zero _))
  have key : ∀ p x, ((componentLabels M p a) x + (⟨0, 1⟩ : GaussianInt) *
      (componentLabels M p b) x) = 0 := fun p x => by
    have hp : plainDiscs GaussianInt gaussianUnitI _ (componentLabels M p a +
        (⟨0, 1⟩ : GaussianInt) • componentLabels M p b) = 0 := by
      rw [map_add, map_smul]
      exact congrFun h p
    exact congrFun ((bijective_plainDiscs _).1 (hp.trans (map_zero _).symm)) x
  have hre : ∀ (p : M.ι) (u : khovanovSum.obj M) S,
      componentLabels M p u (stateLabelling (Cob3l.smoothing (M.X p)) S) =
        (((Limits.biproduct.π (fun p =>
          (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom u S : ℤ) :
            GaussianInt) := fun p u S =>
    congrArg (fun T => (((Limits.biproduct.π (fun p =>
      (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)) p).hom u T : ℤ) :
        GaussianInt)) ((stateLabelling _).symm_apply_apply S)
  refine ⟨hzero a fun p => funext fun S => ?_, hzero b fun p => funext fun S => ?_⟩
  · have := congrArg Zsqrtd.re (key p (stateLabelling _ S))
    erw [hre, hre] at this
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_zero, Zsqrtd.im_intCast,
      Zsqrtd.re_intCast, zero_mul, mul_zero, add_zero] at this
    exact this
  · have := congrArg Zsqrtd.im (key p (stateLabelling _ S))
    erw [hre, hre] at this
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_zero, Zsqrtd.im_intCast,
      Zsqrtd.re_intCast, zero_mul, one_mul, zero_add] at this
    exact this

/-- The complex of chains of seamless surfaces of a formal complex. -/
abbrev plainComplex (Ω : BarNatan.Kom (Mat_ (Cob3l 0))) :
    CochainComplex (ModuleCat.{1} GaussianInt) ℤ :=
  (plainChains.mapHomologicalComplex _).obj (komToUndotted.obj Ω)

/-- **The chains of seamless surfaces are Khovanov's extended to the Gaussian integers.** -/
theorem isGaussianExtension_labelledChain (Ω : BarNatan.Kom (Mat_ (Cob3l 0))) :
    IsGaussianExtension (tqftComplex Ω) (plainComplex Ω) fun r => labelledChain (Ω.obj.X r) where
  d_apply r r' x _ := labelledChain_map (Ω.obj.d r r') x
  exists_eq r y := exists_labelledChain_eq (Ω.obj.X r) y
  eq_zero r a b h := labelledChain_eq_zero (Ω.obj.X r) a b h

end ClarkMorrisonWalker
