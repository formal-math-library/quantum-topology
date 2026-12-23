import Canon.Lemmas.Algebra.SimplicialModules.Columns
import Canon.Lemmas.Algebra.SimplicialModules.TotalHomology
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Total quasi-isomorphisms of complexes of simplicial modules

The terms of a complex of modules over a simplicial ring sum to one simplicial module with a
differential.  A map of complexes is a total quasi-isomorphism when it is bijective on the
homology of the totalizations of the sums.  Quasi-isomorphisms are total quasi-isomorphisms.

## Main definitions and results

* `SimplicialDifferential.sumModule K`, `sumDifferential K`, `sumHom f`.
* `SimplicialDifferential.quasiIso_iff_forall_level`: quasi-isomorphisms on elements.
* `SimplicialDifferential.totalQuasiIsos A`, with `quasiIso_le_totalQuasiIsos`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum Limits

namespace SimplicialDifferential

/-- Complexes of modules over a simplicial ring. -/
abbrev ModuleComplex (A : SimplicialObject CommRingCat.{u}) :=
  ChainComplex (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ℤ

variable {A : SimplicialObject CommRingCat.{u}}

section Sum

variable (K : ModuleComplex A)

/-- The simplicial abelian group of the sum of the terms. -/
noncomputable def sumGroup : SimplexCategoryᵒᵖ ⥤ Ab.{u} where
  obj p := AddCommGrpCat.of (⨁ n : ℤ, (K.X n).obj p)
  map θ := AddCommGrpCat.ofHom (DirectSum.map fun n => ((K.X n).presheaf.map θ).hom)
  map_id p := AddCommGrpCat.ext fun x => DFinsupp.ext fun n =>
    (DirectSum.map_apply _ _ _).trans (ConcreteCategory.congr_hom ((K.X n).presheaf.map_id p) (x n))
  map_comp {p q r} θ η := AddCommGrpCat.ext fun x => DFinsupp.ext fun n => by
    let mθ := DirectSum.map fun n => ((K.X n).presheaf.map θ).hom
    let mη := DirectSum.map fun n => ((K.X n).presheaf.map η).hom
    change DirectSum.map (fun n => ((K.X n).presheaf.map (θ ≫ η)).hom) x n = mη (mθ x) n
    simp only [mη, mθ, DirectSum.map_apply]
    exact ConcreteCategory.congr_hom ((K.X n).presheaf.map_comp θ η) _

noncomputable instance (p : SimplexCategoryᵒᵖ) :
    Module ((A ⋙ forget₂ CommRingCat RingCat).obj p) ((sumGroup K).obj p) :=
  inferInstanceAs (Module ((A ⋙ forget₂ CommRingCat RingCat).obj p) (⨁ n : ℤ, (K.X n).obj p))

/-- The simplicial module that sums the terms of a complex. -/
noncomputable def sumModule : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (sumGroup K) fun p q θ r x => DFinsupp.ext fun n => by
    refine (DirectSum.map_apply _ _ _).trans ((((K.X n).map_smul θ r
      ((show ⨁ n : ℤ, (K.X n).obj p from x) n)).trans ?_))
    exact (congrArg _ (DirectSum.map_apply
      (fun n => ((K.X n).presheaf.map θ).hom) n x).symm).trans (DFinsupp.smul_apply _ _ _).symm

/-- The part of degree `n` of an element of the sum. -/
noncomputable def sumPart (p : SimplexCategoryᵒᵖ) (n : ℤ) :
    (sumModule K).obj p →+ (K.X n).obj p :=
  DFinsupp.evalAddMonoidHom n

/-- An element of degree `n` in the sum. -/
noncomputable def sumOf (p : SimplexCategoryᵒᵖ) (n : ℤ) :
    (K.X n).obj p →+ (sumModule K).obj p :=
  DirectSum.of (fun n => (K.X n).obj p) n

/-- Elements of the sum with the same parts are equal. -/
theorem sum_ext {p : SimplexCategoryᵒᵖ} {x y : (sumModule K).obj p}
    (h : ∀ n, sumPart K p n x = sumPart K p n y) : x = y :=
  DFinsupp.ext h

@[simp]
theorem sumPart_sumOf_same (p : SimplexCategoryᵒᵖ) (n : ℤ) (v : (K.X n).obj p) :
    sumPart K p n (sumOf K p n v) = v :=
  (DirectSum.of_eq_same (β := fun n => (K.X n).obj p) n v :)

theorem sumPart_sumOf_ne {p : SimplexCategoryᵒᵖ} {n m : ℤ} (h : n ≠ m) (v : (K.X m).obj p) :
    sumPart K p n (sumOf K p m v) = 0 :=
  (DirectSum.of_eq_of_ne (β := fun n => (K.X n).obj p) m n v h :)

/-- An element of the sum is the sum of finitely many of its parts. -/
theorem exists_eq_sum_sumOf (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p) :
    ∃ S : Finset ℤ, x = ∑ n ∈ S, sumOf K p n (sumPart K p n x) := by
  classical
  exact ⟨(show ⨁ n : ℤ, (K.X n).obj p from x).support,
    (DirectSum.sum_support_of (show ⨁ n : ℤ, (K.X n).obj p from x)).symm⟩

/-- The operators of the sum. -/
theorem sumPart_map {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (x : (sumModule K).obj p) (n : ℤ) :
    sumPart K q n ((sumModule K).map θ x) = (K.X n).map θ (sumPart K p n x) :=
  (DirectSum.map_apply (fun n => ((K.X n).presheaf.map θ).hom) n x :)

/-- The linear map of sums that moves the degree down by one. -/
noncomputable def sumShift (p : SimplexCategoryᵒᵖ) :
    (⨁ n : ℤ, (K.X n).obj p) →ₗ[(A ⋙ forget₂ CommRingCat RingCat).obj p]
      ⨁ n : ℤ, (K.X n).obj p :=
  DirectSum.toModule _ _ _ fun n => (DirectSum.lof _ ℤ (fun n => (K.X n).obj p) (n - 1)).comp
    ((K.d n (n - 1)).app p).hom

/-- The components of the differential of the sum. -/
theorem sumShift_apply (p : SimplexCategoryᵒᵖ) (x : ⨁ n : ℤ, (K.X n).obj p) {n m : ℤ}
    (h : n + 1 = m) : sumShift K p x n = (K.d m n).app p (x m) := by
  subst h
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
  | of j v =>
    rw [← DirectSum.lof_eq_of ((A ⋙ forget₂ CommRingCat RingCat).obj p), sumShift,
      DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    rcases eq_or_ne j (n + 1) with rfl | hj
    · have key : ∀ (i : ℤ) (_ : i = n),
          DirectSum.of (fun n => (K.X n).obj p) i ((K.d (n + 1) i).app p v) n =
            (K.d (n + 1) n).app p v := by
        rintro i rfl
        exact DirectSum.of_eq_same _ _
      rw [DirectSum.of_eq_same]
      exact key _ (by ring)
    · rw [DirectSum.of_eq_of_ne _ _ _ (show n ≠ j - 1 by omega),
        DirectSum.of_eq_of_ne _ _ _ (show n + 1 ≠ j from hj.symm), map_zero]

/-- The differential of the sum. -/
noncomputable def sumDifferential : sumModule K ⟶ sumModule K where
  app p := ModuleCat.ofHom (X := (sumModule K).obj p) (Y := (sumModule K).obj p) (sumShift K p)
  naturality {p q} θ := ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext K fun n => by
    refine Eq.trans (sumShift_apply K q _ rfl) (Eq.trans ?_ (sumPart_map K θ _ n).symm)
    exact ((congrArg ((K.d (n + 1) n).app q) (sumPart_map K θ x (n + 1))).trans
      (PresheafOfModules.naturality_apply (K.d (n + 1) n) θ _)).trans
        (congrArg ((K.X n).map θ) (sumShift_apply K p x rfl).symm))

/-- The parts of the differential of the sum. -/
theorem sumPart_sumDifferential (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p) (n : ℤ) :
    sumPart K p n ((sumDifferential K).app p x) =
      (K.d (n + 1) n).app p (sumPart K p (n + 1) x) :=
  sumShift_apply K p x rfl

/-- The parts of the differential of the sum, one degree higher. -/
theorem sumPart_sumDifferential_sub (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p) (n : ℤ) :
    sumPart K p (n - 1) ((sumDifferential K).app p x) =
      (K.d n (n - 1)).app p (sumPart K p n x) :=
  sumShift_apply K p x (sub_add_cancel n 1)

/-- The differential of the sum has square zero. -/
theorem sumDifferential_comp_self : sumDifferential K ≫ sumDifferential K = 0 :=
  PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext K
    fun n => by
      change sumPart K p n ((sumDifferential K).app p ((sumDifferential K).app p x)) =
        sumPart K p n 0
      rw [sumPart_sumDifferential, sumPart_sumDifferential, map_zero]
      exact congrArg (fun f : K.X (n + 1 + 1) ⟶ K.X n => f.app p (sumPart K p (n + 1 + 1) x))
        (K.d_comp_d (n + 1 + 1) (n + 1) n))

end Sum

variable {K L M : ModuleComplex A}

/-- The map of sums of a map of complexes. -/
noncomputable def sumHom (f : K ⟶ L) : sumModule K ⟶ sumModule L where
  app p := ModuleCat.ofHom (X := (sumModule K).obj p) (Y := (sumModule L).obj p)
    (DirectSum.lmap fun n => ((f.f n).app p).hom)
  naturality {p q} θ := ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext L fun n => by
    refine Eq.trans (DirectSum.lmap_apply (fun n => ((f.f n).app q).hom)
      ((sumModule K).map θ x) n) (Eq.trans ?_ (sumPart_map L θ _ n).symm)
    exact ((congrArg ((f.f n).app q) (sumPart_map K θ x n)).trans
      (PresheafOfModules.naturality_apply (f.f n) θ _)).trans
        (congrArg ((L.X n).map θ)
          (DirectSum.lmap_apply (fun n => ((f.f n).app p).hom) x n).symm))

/-- The parts of the map of sums. -/
theorem sumPart_sumHom (f : K ⟶ L) (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p) (n : ℤ) :
    sumPart L p n ((sumHom f).app p x) = (f.f n).app p (sumPart K p n x) :=
  (DirectSum.lmap_apply (fun n => ((f.f n).app p).hom) x n :)

/-- The map of sums commutes with the differentials. -/
theorem sumDifferential_comp_sumHom (f : K ⟶ L) :
    sumDifferential K ≫ sumHom f = sumHom f ≫ sumDifferential L :=
  PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext L
    fun n => by
      change sumPart L p n ((sumHom f).app p ((sumDifferential K).app p x)) =
        sumPart L p n ((sumDifferential L).app p ((sumHom f).app p x))
      rw [sumPart_sumHom, sumPart_sumDifferential, sumPart_sumDifferential, sumPart_sumHom]
      exact (congrArg (fun φ : K.X (n + 1) ⟶ L.X n => φ.app p (sumPart K p (n + 1) x))
        (f.comm (n + 1) n)).symm)

theorem sumHom_id : sumHom (𝟙 K) = 𝟙 _ :=
  PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext K
    fun n => sumPart_sumHom (𝟙 K) p x n)

theorem sumHom_comp (f : K ⟶ L) (g : L ⟶ M) : sumHom (f ≫ g) = sumHom f ≫ sumHom g :=
  PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => sum_ext M
    fun n => by
      change sumPart M p n ((sumHom (f ≫ g)).app p x) =
        sumPart M p n ((sumHom g).app p ((sumHom f).app p x))
      rw [sumPart_sumHom, sumPart_sumHom, sumPart_sumHom]
      rfl)

/-- A quasi-isomorphism of complexes of simplicial modules is one at every level. -/
theorem quasiIsoAt_iff_forall_evaluation (f : K ⟶ L) (n : ℤ) :
    QuasiIsoAt f n ↔ ∀ p, QuasiIsoAt
      (((PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat) p).mapHomologicalComplex
        _).map f) n := by
  have : (PresheafOfModules.toPresheaf.{u}
      (A ⋙ forget₂ CommRingCat RingCat)).ReflectsIsomorphisms := inferInstance
  simp only [quasiIsoAt_iff]
  let g := (HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℤ) n).map f
  let E := fun p => PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat) p
  refine ⟨fun h p => ?_, fun h => ?_⟩
  · have : ShortComplex.QuasiIso g := h
    exact ShortComplex.quasiIso_map_of_preservesLeftHomology (E p) g
  · rw [ShortComplex.quasiIso_iff]
    have hE : ∀ p, IsIso ((E p).map (ShortComplex.homologyMap g)) := fun p => by
      have : IsIso (ShortComplex.homologyMap ((E p).mapShortComplex.map g)) :=
        (ShortComplex.quasiIso_iff _).1 (h p)
      rw [show (E p).map (ShortComplex.homologyMap g) =
        ((K.sc n).mapHomologyIso (E p)).inv ≫
          ShortComplex.homologyMap ((E p).mapShortComplex.map g) ≫
            ((L.sc n).mapHomologyIso (E p)).hom from
        ((Iso.inv_comp_eq _).2 (ShortComplex.mapHomologyIso_hom_naturality g (E p))).symm]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ ((K.sc n).mapHomologyIso (E p)).isIso_inv
        (@IsIso.comp_isIso _ _ _ _ _ _ _ this ((L.sc n).mapHomologyIso (E p)).isIso_hom)
    have : IsIso ((PresheafOfModules.toPresheaf.{u} (A ⋙ forget₂ CommRingCat RingCat)).map
        (ShortComplex.homologyMap g)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun p => have := hE p
        inferInstanceAs (IsIso ((forget₂ (ModuleCat _) Ab).map
          ((E p).map (ShortComplex.homologyMap g))))
    exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf.{u}
      (A ⋙ forget₂ CommRingCat RingCat))

/-- **Quasi-isomorphisms, read on elements.** -/
theorem quasiIso_iff_forall_level (f : K ⟶ L) : QuasiIso f ↔ ∀ (n : ℤ) (p : SimplexCategoryᵒᵖ),
    (∀ z : (L.X n).obj p, (L.d n (n - 1)).app p z = 0 →
      ∃ (x : (K.X n).obj p) (w : (L.X (n + 1)).obj p),
        (K.d n (n - 1)).app p x = 0 ∧ z = (f.f n).app p x + (L.d (n + 1) n).app p w) ∧
      ∀ (x : (K.X n).obj p) (w : (L.X (n + 1)).obj p), (K.d n (n - 1)).app p x = 0 →
        (f.f n).app p x = (L.d (n + 1) n).app p w →
          ∃ y : (K.X (n + 1)).obj p, x = (K.d (n + 1) n).app p y := by
  rw [quasiIso_iff]
  refine forall_congr' fun n => (quasiIsoAt_iff_forall_evaluation f n).trans
    (forall_congr' fun p => ?_)
  exact HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1)
    ((ComplexShape.down ℤ).prev_eq' rfl) ((ComplexShape.down ℤ).next_eq' (sub_add_cancel n 1))

/-- The differential of an element of one degree in the sum. -/
theorem sumDifferential_sumOf (p : SimplexCategoryᵒᵖ) (n : ℤ) (v : (K.X n).obj p) :
    (sumDifferential K).app p (sumOf K p n v) =
      sumOf K p (n - 1) ((K.d n (n - 1)).app p v) := by
  refine sum_ext K fun i => ?_
  rw [sumPart_sumDifferential]
  rcases eq_or_ne i (n - 1) with rfl | hne
  · rw [sumPart_sumOf_same]
    have key : ∀ (j : ℤ) (_ : j = n), (K.d j (n - 1)).app p (sumPart K p j (sumOf K p n v)) =
        (K.d n (n - 1)).app p v := by
      rintro j rfl
      rw [sumPart_sumOf_same]
    exact key _ (sub_add_cancel n 1)
  · rw [sumPart_sumOf_ne K hne, sumPart_sumOf_ne K (by omega), map_zero]

/-- The map of sums on an element of one degree. -/
theorem sumHom_sumOf (f : K ⟶ L) (p : SimplexCategoryᵒᵖ) (n : ℤ) (v : (K.X n).obj p) :
    (sumHom f).app p (sumOf K p n v) = sumOf L p n ((f.f n).app p v) := by
  refine sum_ext L fun i => ?_
  rw [sumPart_sumHom]
  rcases eq_or_ne i n with rfl | hne
  · rw [sumPart_sumOf_same, sumPart_sumOf_same]
  · rw [sumPart_sumOf_ne K hne, sumPart_sumOf_ne L hne, map_zero]

/-- Bijectivity on the homology of the sums at every level makes a quasi-isomorphism. -/
theorem quasiIso_of_forall_isHomologyEquiv (f : K ⟶ L)
    (h : ∀ p, IsHomologyEquiv ((sumDifferential K).app p).hom.toAddMonoidHom
      ((sumDifferential L).app p).hom.toAddMonoidHom ((sumHom f).app p).hom.toAddMonoidHom) :
    QuasiIso f := by
  refine (quasiIso_iff_forall_level f).2 fun n p => ?_
  obtain ⟨hs, hi⟩ := h p
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, hx, w, hw⟩ := hs (sumOf L p n z)
      ((sumDifferential_sumOf p n z).trans ((congrArg (sumOf L p (n - 1)) hz).trans (map_zero _)))
    refine ⟨sumPart K p n x, -sumPart L p (n + 1) w, ?_, ?_⟩
    · exact (sumPart_sumDifferential_sub K p x n).symm.trans
        ((congrArg (sumPart K p (n - 1)) hx).trans (map_zero _))
    · have e : (L.d (n + 1) n).app p (sumPart L p (n + 1) w) =
          (f.f n).app p (sumPart K p n x) - z :=
        (sumPart_sumDifferential L p w n).symm.trans ((congrArg (sumPart L p n) hw).trans
          ((map_sub _ _ _).trans
            (congrArg₂ (· - ·) (sumPart_sumHom f p x n) (sumPart_sumOf_same L p n z))))
      rw [map_neg, e]
      abel
  · obtain ⟨y, hy⟩ := hi (sumOf K p n x)
      ((sumDifferential_sumOf p n x).trans ((congrArg (sumOf K p (n - 1)) hx).trans (map_zero _)))
      ⟨sumOf L p (n + 1) w, by
        refine (sumDifferential_sumOf p (n + 1) w).trans ((Eq.trans ?_
          (sumHom_sumOf f p n x).symm))
        have key : ∀ (j : ℤ) (_ : j = n), sumOf L p j ((L.d (n + 1) j).app p w) =
            sumOf L p n ((L.d (n + 1) n).app p w) := by
          rintro j rfl
          rfl
        rw [hw]
        exact key _ (add_sub_cancel_right n 1)⟩
    exact ⟨sumPart K p (n + 1) y, (sumPart_sumOf_same K p n x).symm.trans
      ((congrArg (sumPart K p n) hy).symm.trans (sumPart_sumDifferential K p y n))⟩

/-- A quasi-isomorphism is bijective on the homology of the sums at every level. -/
theorem isHomologyEquiv_of_quasiIso (f : K ⟶ L) [QuasiIso f] (p : SimplexCategoryᵒᵖ) :
    IsHomologyEquiv ((sumDifferential K).app p).hom.toAddMonoidHom
      ((sumDifferential L).app p).hom.toAddMonoidHom ((sumHom f).app p).hom.toAddMonoidHom := by
  have h := fun n => (quasiIso_iff_forall_level f).1 inferInstance n p
  have hd : ∀ {M : ModuleComplex A} (n : ℤ) (v : (M.X (n + 1)).obj p),
      (sumDifferential M).app p (sumOf M p (n + 1) v) =
        sumOf M p n ((M.d (n + 1) n).app p v) := fun {M} n v => by
    have key : ∀ (j : ℤ) (_ : j = n), sumOf M p j ((M.d (n + 1) j).app p v) =
        sumOf M p n ((M.d (n + 1) n).app p v) := by
      rintro j rfl
      rfl
    exact (sumDifferential_sumOf p (n + 1) v).trans (key _ (add_sub_cancel_right n 1))
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · choose x w hx hw using fun n => (h n).1 (sumPart L p n y)
      ((sumPart_sumDifferential_sub L p y n).symm.trans
        ((congrArg (sumPart L p (n - 1)) hy).trans (map_zero _)))
    obtain ⟨S, hS⟩ := exists_eq_sum_sumOf L p y
    refine ⟨∑ n ∈ S, sumOf K p n (x n), ?_, -∑ n ∈ S, sumOf L p (n + 1) (w n), ?_⟩
    · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun n _ => ?_)
      exact (sumDifferential_sumOf p n (x n)).trans
        ((congrArg (sumOf K p (n - 1)) (hx n)).trans (map_zero _))
    · rw [map_neg, map_sum, map_sum]
      conv_rhs => rw [hS, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      change -(sumDifferential L).app p (sumOf L p (n + 1) (w n)) =
        (sumHom f).app p (sumOf K p n (x n)) - sumOf L p n (sumPart L p n y)
      rw [hd, sumHom_sumOf, ← map_sub, hw n, ← map_neg]
      congr 1
      abel
  · choose w hw using fun n => (h n).2 (sumPart K p n x) (sumPart L p (n + 1) z)
      ((sumPart_sumDifferential_sub K p x n).symm.trans
        ((congrArg (sumPart K p (n - 1)) hx).trans (map_zero _)))
      ((sumPart_sumHom f p x n).symm.trans ((congrArg (sumPart L p n) hz).symm.trans
        (sumPart_sumDifferential L p z n)))
    obtain ⟨S, hS⟩ := exists_eq_sum_sumOf K p x
    refine ⟨∑ n ∈ S, sumOf K p (n + 1) (w n), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hS]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (hd n (w n)).trans (congrArg (sumOf K p n) (hw n).symm)

variable (A) in
/-- The maps bijective on the homology of the totalizations. -/
def totalQuasiIsos : MorphismProperty (ModuleComplex A) := fun K L f =>
  IsTotalEquiv (sumHom f) (sumDifferential K) (sumDifferential L)

/-- The map of totalizations of a map of complexes commutes with the differentials. -/
theorem totalHom_sumHom_totalMap (f : K ⟶ L) (x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌)) :
    totalHom _ (sumHom f) (totalMap _ (sumDifferential K) x) =
      totalMap _ (sumDifferential L) (totalHom _ (sumHom f) x) :=
  totalHom_totalMap _ _ _ _ (sumDifferential_comp_sumHom f) x

/-- The totalization of a composite. -/
theorem totalHom_sumHom_comp (f : K ⟶ L) (g : L ⟶ M) :
    totalHom _ (sumHom (f ≫ g)) = (totalHom _ (sumHom g)).comp (totalHom _ (sumHom f)) :=
  AddMonoidHom.ext fun x => DFinsupp.ext fun p => by
    rw [AddMonoidHom.comp_apply, totalHom_apply, totalHom_apply, totalHom_apply, sumHom_comp]
    rfl

/-- A quasi-isomorphism is a total quasi-isomorphism. -/
theorem quasiIso_le_totalQuasiIsos :
    HomologicalComplex.quasiIso _ (ComplexShape.down ℤ) ≤ totalQuasiIsos A := fun K L f hf => by
  have : QuasiIso f := hf
  refine (exact_totalMap_coneMap_iff _ _ _ (sumDifferential_comp_self K)
    (sumDifferential_comp_self L) (sumDifferential_comp_sumHom f)).1
      (exact_totalMap_of_exact _ fun p => ?_)
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨a, b⟩ := x
    obtain ⟨hs, hi⟩ := isHomologyEquiv_of_quasiIso f p
    have hx' := Prod.ext_iff.1 ((coneMap_app (sumHom f) (sumDifferential K) (sumDifferential L) p
      a b).symm.trans hx)
    obtain ⟨w, hw⟩ := hi a (neg_eq_zero.1 hx'.1) ⟨-b, by
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact hx'.2⟩
    obtain ⟨u, hu, v, hv⟩ := hs (b + (sumHom f).app p w) (by
      rw [map_add]
      refine Eq.trans ?_ hx'.2
      rw [add_comm]
      congr 1
      exact (congrArg (fun φ : sumModule K ⟶ sumModule L => φ.app p w)
        (sumDifferential_comp_sumHom f)).symm.trans (congrArg ((sumHom f).app p) hw))
    refine ⟨(u - w, -v), ?_⟩
    refine (coneMap_app _ _ _ p _ _).trans (Prod.ext ?_ ?_)
    · change -(sumDifferential K).app p (u - w) = a
      rw [map_sub, show (sumDifferential K).app p u = 0 from hu, zero_sub, neg_neg]
      exact hw
    · change (sumHom f).app p (u - w) + (sumDifferential L).app p (-v) = b
      rw [map_sub, map_neg, show (sumDifferential L).app p v = (sumHom f).app p u -
        (b + (sumHom f).app p w) from hv]
      abel
  · rintro ⟨y, rfl⟩
    exact congrArg (fun φ : prodModule (sumModule K) (sumModule L) ⟶ _ => φ.app p y)
      (coneMap_comp_self _ _ _ (sumDifferential_comp_self K) (sumDifferential_comp_self L)
        (sumDifferential_comp_sumHom f))

instance : (totalQuasiIsos A).ContainsIdentities where
  id_mem _ := quasiIso_le_totalQuasiIsos _ (MorphismProperty.id_mem _ _)

instance : (totalQuasiIsos A).IsStableUnderComposition where
  comp_mem f g hf hg := by
    change IsHomologyEquiv _ _ (totalHom _ (sumHom (f ≫ g)))
    rw [totalHom_sumHom_comp]
    exact hf.comp (totalHom_sumHom_totalMap f) (totalHom_sumHom_totalMap g) hg

/-- The second of two maps is a total quasi-isomorphism when the first and the composite are. -/
theorem totalQuasiIsos_of_comp {f : K ⟶ L} {g : L ⟶ M} (hf : totalQuasiIsos A f)
    (hfg : totalQuasiIsos A (f ≫ g)) : totalQuasiIsos A g := by
  refine IsHomologyEquiv.of_comp (totalHom_sumHom_totalMap f) (totalHom_sumHom_totalMap g) hf ?_
  rw [← totalHom_sumHom_comp]
  exact hfg

/-- The first of two maps is a total quasi-isomorphism when the second and the composite are. -/
theorem totalQuasiIsos_of_comp_right {f : K ⟶ L} {g : L ⟶ M} (hg : totalQuasiIsos A g)
    (hfg : totalQuasiIsos A (f ≫ g)) : totalQuasiIsos A f := by
  refine IsHomologyEquiv.of_comp_right (totalHom_sumHom_totalMap f) (totalHom_sumHom_totalMap g)
    hg ?_
  rw [← totalHom_sumHom_comp]
  exact hfg

end SimplicialDifferential
