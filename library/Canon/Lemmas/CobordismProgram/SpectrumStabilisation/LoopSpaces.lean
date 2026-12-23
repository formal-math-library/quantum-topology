import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.CobordismProgram.SpectrumRealisation
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The stabilisation of a spectrum

The stabilisation of a spectrum `E` has as `n`-th level the infinite loop space of `E` shifted by
`n`.  A representative at the stage `q + 1`, evaluated at a time in its last coordinate, is one
at the stage `q` of the next level; suspension adds its coordinate first, so these evaluations
commute with it and form the structure maps.  The singular complex of `E` maps to its
stabilisation strictly, by the inclusion of the stage `0`, naturally in `E`.

## Main definitions

* `CobordismProgram.stabilisation`: the stabilisation, a functor to spectra of simplicial sets.
* `CobordismProgram.stabilisationUnit`: the map of the singular complex to it.

## Main results

* `CobordismProgram.stabilisation.kanComplex`: the levels are Kan complexes.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {E E' E'' : SequentialSpectrum.{0}}

/-- A map of spectra, on their shifts. -/
def spectrumShiftMap (f : E ⟶ E') (n : ℕ) : spectrumShift E n ⟶ spectrumShift E' n where
  app q := SequentialSpectrum.Hom.app f (n + q)
  app_base q := f.app_base (n + q)
  app_structMap q := f.app_structMap (n + q)

namespace stabilisation

variable (E)

/-- The identification of the spaces at equal indices. -/
def castSpace {a b : ℕ} (h : a = b) : C(E.space a, E.space b) :=
  h ▸ ContinuousMap.id _

/-- Transport along an equality of indices keeps the base point. -/
theorem castSpace_base {a b : ℕ} (h : a = b) : castSpace E h (E.base a) = E.base b := by
  subst h; rfl

/-- Transport commutes with the structure maps. -/
theorem structMap_castSpace {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (t : I) (x : E.space a) :
    E.structMap b (t, castSpace E h x) = castSpace E h' (E.structMap a (t, x)) := by
  subst h; rfl

/-- The evaluation of the last coordinate of a loop of the stage `q + 1`. -/
def evalLast (n q : ℕ) :
    C(I × loopStage (spectrumShift E n) (q + 1), loopStage (spectrumShift E (n + 1 : ℕ)) q) where
  toFun p :=
    ⟨⟨fun v => castSpace E (Nat.succ_add n q).symm (p.2.1 (Fin.snoc v p.1)),
      (castSpace E _).continuous.comp (p.2.1.continuous.comp
        (Continuous.finSnoc continuous_id continuous_const))⟩,
      fun v ⟨i, hi⟩ => by
        change castSpace E (Nat.succ_add n q).symm (p.2.1 (Fin.snoc v p.1)) = E.base (n + 1 + q)
        rw [show p.2.1 (Fin.snoc v p.1) = E.base (n + (q + 1)) from
          p.2.2 _ ⟨i.castSucc, by simpa using hi⟩]
        exact castSpace_base E _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (castSpace E _).continuous.comp (continuous_eval.comp
      (f := fun x : (I × loopStage (spectrumShift E n) (q + 1)) × (Fin q → I) =>
        (x.1.2.1, Fin.snoc (α := fun _ => I) x.2 x.1.1))
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (Continuous.finSnoc continuous_snd (continuous_fst.comp continuous_fst))))

/-- The evaluation of the last coordinate, pointwise. -/
theorem evalLast_apply (n q : ℕ) (t : I) (γ : loopStage (spectrumShift E n) (q + 1))
    (v : Fin q → I) : DFunLike.coe (evalLast E n q (t, γ)) v =
      castSpace E (Nat.succ_add n q).symm (γ.1 (Fin.snoc v t)) :=
  rfl

/-- Evaluation at an end is constant at the base point. -/
theorem evalLast_end (n q : ℕ) {t : I} (ht : t = 0 ∨ t = 1)
    (γ : loopStage (spectrumShift E n) (q + 1)) : evalLast E n q (t, γ) = GenLoop.const :=
  GenLoop.ext _ _ fun v => by
    rw [evalLast_apply, show γ.1 (Fin.snoc v t) = E.base (n + (q + 1)) from
      γ.2 _ ⟨Fin.last q, by simpa using ht⟩]
    exact castSpace_base E _

/-- Evaluation of the constant loop is constant. -/
theorem evalLast_const (n q : ℕ) (t : I) :
    evalLast E n q (t, GenLoop.const) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => castSpace_base E _

/-- Evaluation commutes with suspension. -/
theorem evalLast_suspend (n q : ℕ) (t : I) (γ : loopStage (spectrumShift E n) (q + 1)) :
    evalLast E n (q + 1) (t, loopStageSucc _ (q + 1) γ) =
      loopStageSucc (spectrumShift E (n + 1 : ℕ)) q (evalLast E n q (t, γ)) :=
  GenLoop.ext _ _ fun v => by
    refine Eq.trans ?_ (structMap_castSpace E (Nat.succ_add n q).symm
      (Nat.succ_add n (q + 1)).symm (v 0) (γ.1 (Fin.snoc (fun i => v i.succ) t))).symm
    refine congrArg (castSpace E _) (congrArg (E.structMap _) (Prod.ext ?_ ?_))
    · exact Fin.snoc_castSucc (α := fun _ => I) t v 0
    · exact congrArg γ.1 (funext fun i => Fin.lastCases
        (by simp [Fin.succ_last]) (fun j => by simp [← Fin.castSucc_succ]) i)

/-- The evaluation of singular simplices at simplices of the interval. -/
def evalSimplices (n q : ℕ) :
    TopCat.toSSet.obj (loopStage (spectrumShift E n) (q + 1)) ⊗ Δ[1] ⟶
      TopCat.toSSet.obj (loopStage (spectrumShift E (n + 1 : ℕ)) q) where
  app k := ↾fun p => (TopCat.toSSetObjEquiv _ k).symm
    ((evalLast E n q).comp ((intervalWeight p.2).prodMk (TopCat.toSSetObjEquiv _ k p.1)))
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun p => by
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z : 1
    exact congrArg (fun t => evalLast E n q (t, _)) (intervalWeight_map θ p.2 z)

/-- The base vertex of a stage. -/
def baseStage (n q : ℕ) : 𝟙_ SSet.{0} ⟶ (loopSystem (spectrumShift E n)).obj q :=
  SSet.const (TopCat.toSSetObj₀Equiv.symm GenLoop.const)

/-- The base vertex of a level. -/
def base (n : ℕ) : 𝟙_ SSet.{0} ⟶ infiniteLoop.obj (spectrumShift E n) :=
  baseStage E n 0 ≫ colimit.ι (loopSystem (spectrumShift E n)) 0

/-- The constant loop of every stage is the base vertex. -/
theorem baseStage_ι (n q : ℕ) :
    baseStage E n q ≫ colimit.ι (loopSystem (spectrumShift E n)) q = base E n := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← ih, ← colimit.w (loopSystem (spectrumShift E n)) (homOfLE q.le_succ),
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp only [loopSystem]
    rw [Functor.ofSequence_map_homOfLE_succ]
    ext k x
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact ((spectrumShift E n).suspendLoop_const q q).symm

/-- A representative at a stage, one stage up, evaluated. -/
def rungMap (n q : ℕ) :
    (loopSystem (spectrumShift E n)).obj q ⊗ Δ[1] ⟶
      infiniteLoop.obj (spectrumShift E (n + 1 : ℕ)) :=
  ((loopSystem (spectrumShift E n)).map (homOfLE q.le_succ) ▷ Δ[1]) ≫
    evalSimplices E n q ≫ colimit.ι (loopSystem (spectrumShift E (n + 1 : ℕ))) q

/-- The values do not depend on the stage. -/
theorem rungMap_succ (n q : ℕ) :
    ((loopSystem (spectrumShift E n)).map (homOfLE q.le_succ) ▷ Δ[1]) ≫ rungMap E n (q + 1) =
      rungMap E n q := by
  have hw : evalSimplices E n q ≫
      (loopSystem (spectrumShift E (n + 1 : ℕ))).map (homOfLE q.le_succ) =
        ((loopSystem (spectrumShift E n)).map (homOfLE (q + 1).le_succ) ▷ Δ[1]) ≫
          evalSimplices E n (q + 1) := by
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
    ext k p
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact (evalLast_suspend E n q _ _).symm
  simp only [rungMap]
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw.symm).trans
    ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (colimit.w (loopSystem (spectrumShift E (n + 1 : ℕ))) _))))

/-- The structure maps on stages are compatible with the transitions. -/
theorem rungMap_le (n : ℕ) {q r : ℕ} (h : q ≤ r) :
    ((loopSystem (spectrumShift E n)).map (homOfLE h) ▷ Δ[1]) ≫ rungMap E n r = rungMap E n q := by
  induction r, h using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    rw [← ih, ← rungMap_succ E n r, ← comp_whiskerRight_assoc, ← Functor.map_comp, homOfLE_comp]

variable {E}

/-- The values at the representatives of a simplex agree. -/
theorem exists_value (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : (infiniteLoop.obj (spectrumShift E n)).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    ∃ z : (infiniteLoop.obj (spectrumShift E (n + 1 : ℕ))).obj k,
      ∀ (q : ℕ) (x : ((loopSystem (spectrumShift E n)).obj q).obj k),
        (colimit.ι (loopSystem (spectrumShift E n)) q).app k x = y →
          z = (rungMap E n q).app k (x, e) := by
  obtain ⟨q₀, x₀, rfl⟩ := exists_eq_ι_infiniteLoop y
  refine ⟨(rungMap E n q₀).app k (x₀, e), fun q x h => ?_⟩
  obtain ⟨r, hr, hr', hx⟩ := ι_infiniteLoop_eq_iff.1 h
  refine (congrArg (fun f => f.app k (x₀, e)) (rungMap_le E n hr')).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun f => f.app k (x, e)) (rungMap_le E n hr))
  exact congrArg (fun y => (rungMap E n r).app k (y, e)) hx.symm

/-- The value of the structure map at a simplex, by a representative. -/
def structureFun (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : (infiniteLoop.obj (spectrumShift E n)).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    (infiniteLoop.obj (spectrumShift E (n + 1 : ℕ))).obj k :=
  (exists_value n k y e).choose

/-- The value at the class of a representative. -/
theorem structureFun_ι (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((loopSystem (spectrumShift E n)).obj q).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    structureFun n k ((colimit.ι (loopSystem (spectrumShift E n)) q).app k x) e =
      (rungMap E n q).app k (x, e) :=
  (exists_value n k _ e).choose_spec q x rfl

variable (E)

/-- The values are natural in the simplex. -/
theorem structureFun_map (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (y : (infiniteLoop.obj (spectrumShift E n)).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    structureFun n l ((infiniteLoop.obj (spectrumShift E n)).map θ y)
        ((Δ[1] : SSet.{0}).map θ e) =
      (infiniteLoop.obj (spectrumShift E (n + 1 : ℕ))).map θ (structureFun n k y e) := by
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  have h : (infiniteLoop.obj (spectrumShift E n)).map θ
      ((colimit.ι (loopSystem (spectrumShift E n)) q).app k x) =
        (colimit.ι (loopSystem (spectrumShift E n)) q).app l
          (((loopSystem (spectrumShift E n)).obj q).map θ x) :=
    (NatTrans.naturality_apply (colimit.ι (loopSystem (spectrumShift E n)) q) θ x).symm
  refine (congrArg (fun w => structureFun n l w _) h).trans ((structureFun_ι n q l _ _).trans ?_)
  refine Eq.trans ?_ (congrArg ((infiniteLoop.obj (spectrumShift E (n + 1 : ℕ))).map θ)
    (structureFun_ι n q k x e)).symm
  have nat : ∀ {A B : SSet.{0}} (r : A ⊗ Δ[1] ⟶ B) (u : A.obj k) (v : (Δ[1] : SSet.{0}).obj k),
      r.app l (A.map θ u, (Δ[1] : SSet.{0}).map θ v) = B.map θ (r.app k (u, v)) :=
    fun {A B} r u v => NatTrans.naturality_apply r θ ((u, v) : (A ⊗ Δ[1] : SSet.{0}).obj k)
  exact nat (rungMap E n q) x e

/-- The structure map of the stabilisation. -/
def structureMap (n : ℕ) : infiniteLoop.obj (spectrumShift E n) ⊗ Δ[1] ⟶
    infiniteLoop.obj (spectrumShift E (n + 1 : ℕ)) where
  app k := ↾fun p => structureFun n k p.1 p.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p => structureFun_map E n θ p.1 p.2

/-- The stabilisation, as a spectrum of simplicial sets. -/
def spectrum : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun n => infiniteLoop.obj (spectrumShift E n)) (base E) (structureMap E)
    (fun n => by
      rw [← baseStage_ι E (n + 1) 0]
      ext k ⟨u, e⟩
      refine (structureFun_ι n 0 k ((baseStage E n 0).app k u) e).trans ?_
      refine congrArg ((colimit.ι (loopSystem (spectrumShift E (n + 1 : ℕ))) 0).app k) ?_
      simp only [loopSystem]
      rw [Functor.ofSequence_map_homOfLE_succ]
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact (congrArg (fun γ => evalLast E n 0 (intervalWeight e z, γ))
        ((spectrumShift E n).suspendLoop_const 0 0)).trans (evalLast_const E n 0 _))
    (fun n => by
      ext k ⟨y, e, he⟩
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine (structureFun_ι n q k x e).trans ?_
      rw [← baseStage_ι E (n + 1) q]
      refine congrArg ((colimit.ι (loopSystem (spectrumShift E (n + 1 : ℕ))) q).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact evalLast_end E n q (intervalWeight_boundary e he z) _)

/-- The levels of the stabilisation are Kan complexes. -/
theorem kanComplex (n : ℕ) : SSet.KanComplex ((spectrum E).X n) :=
  have (q : ℕ) : SSet.KanComplex ((loopSystem (spectrumShift E n)).obj q) :=
    TopCat.kanComplex_toSSet_obj _
  SphereGamma.kanComplex_pt (colimit.isColimit (loopSystem (spectrumShift E n)))

variable {E}

/-- The map of stabilisations of a map of spectra. -/
def map (f : E ⟶ E') : spectrum E ⟶ spectrum E' :=
  SSet.Spectrum.Hom.mk (fun n => infiniteLoop.map (spectrumShiftMap f n))
    (fun n => by
      ext k x
      refine (infiniteLoop_map_ι _ _).trans
        (congrArg ((colimit.ι (loopSystem (spectrumShift E' n)) 0).app k) ?_)
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun _ => f.app_base n)
    (fun n => by
      ext k ⟨y, e⟩
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      change (infiniteLoop.map (spectrumShiftMap f (n + 1))).app k (structureFun n k _ e) =
        structureFun n k ((infiniteLoop.map (spectrumShiftMap f n)).app k _) e
      refine ((congrArg ((infiniteLoop.map (spectrumShiftMap f (n + 1))).app k)
        (structureFun_ι n q k x e)).trans ?_).trans
          ((congrArg (fun y => structureFun n k y e) (infiniteLoop_map_ι _ x)).trans
            (structureFun_ι n q k _ e)).symm
      refine (infiniteLoop_map_ι _ _).trans
        (congrArg ((colimit.ι (loopSystem (spectrumShift E' (n + 1 : ℕ))) q).app k) ?_)
      simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      refine GenLoop.ext _ _ fun v => ?_
      have hc : ∀ {a b : ℕ} (h : a = b) (w : E.space a),
          SequentialSpectrum.Hom.app f b (castSpace E h w) =
            castSpace E' h (SequentialSpectrum.Hom.app f a w) := by
        rintro a _ rfl w
        rfl
      exact (hc _ _).trans (congrArg (castSpace E' _) (f.app_structMap _ _ _)))

/-- The constant loop of dimension zero at a point. -/
def toStageZero (E : SequentialSpectrum.{0}) (n : ℕ) :
    TopCat.of (E.space n) ⟶ loopStage (spectrumShift E n) 0 :=
  TopCat.ofHom ⟨fun x => ⟨ContinuousMap.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩,
    (ContinuousMap.continuous_const').subtype_mk _⟩

/-- The map of the singular complex to the stabilisation. -/
def unit (E : SequentialSpectrum.{0}) : singularSpectrum.obj E ⟶ spectrum E :=
  SSet.Spectrum.Hom.mk
    (fun n => TopCat.toSSet.map (toStageZero E n) ≫ colimit.ι (loopSystem (spectrumShift E n)) 0)
    (fun n => by
      ext k x
      refine congrArg ((colimit.ι (loopSystem (spectrumShift E n)) 0).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      rfl)
    (fun n => by
      ext k p
      change _ = structureFun n k
        ((colimit.ι (loopSystem (spectrumShift E n)) 0).app k
          ((TopCat.toSSet.map (toStageZero E n)).app k p.1)) p.2
      refine Eq.trans ?_ (structureFun_ι n 0 k _ p.2).symm
      refine congrArg ((colimit.ι (loopSystem (spectrumShift E (n + 1 : ℕ))) 0).app k) ?_
      simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => rfl)

end stabilisation

/-- The **stabilisation** of spectra: the infinite loop spaces of the shifts, with the evaluation
at the last coordinate as structure maps. -/
def stabilisation : SequentialSpectrum.{0} ⥤ SSet.Spectrum.{0} where
  obj := stabilisation.spectrum
  map := stabilisation.map
  map_id E := SSet.Spectrum.Hom.ext (funext fun n =>
    (congrArg infiniteLoop.map (show spectrumShiftMap (𝟙 E) n = 𝟙 _ from rfl)).trans
      (infiniteLoop.map_id _))
  map_comp f g := SSet.Spectrum.Hom.ext (funext fun n =>
    (congrArg infiniteLoop.map
      (show spectrumShiftMap (f ≫ g) n = spectrumShiftMap f n ≫ spectrumShiftMap g n from
        rfl)).trans (infiniteLoop.map_comp _ _))

/-- The inclusion of the stage `0`, from the singular complex. -/
def stabilisationUnit : singularSpectrum ⟶ stabilisation where
  app := stabilisation.unit
  naturality E E' f := SSet.Spectrum.Hom.ext (funext fun n => by
    ext k x
    exact (infiniteLoop_map_ι (spectrumShiftMap f n)
      ((TopCat.toSSet.map (stabilisation.toStageZero E n)).app k x)).symm)

end CobordismProgram
