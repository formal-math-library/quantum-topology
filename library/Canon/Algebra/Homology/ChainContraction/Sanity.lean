import Canon.Algebra.Homology.ChainContraction
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.RepresentationTheory.Modular.ProjectiveCover
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Double
import Mathlib.Data.Int.Interval

namespace ChainComplex

universe w v u

open CategoryTheory Limits Category Preadditive HomologicalComplex ZeroObject

/-- `ℤ` in every degree, with `∂_n = 𝟙` for `n` odd and `∂_n = 0` for `n` even: a nonzero,
unbounded, acyclic complex of finitely generated free `ℤ`-modules. -/
abbrev altComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = j + 1 ∧ Odd i then 𝟙 (ModuleCat.of ℤ ℤ) else 0
  shape i j h := by
    simp only [ComplexShape.down_Rel] at h
    rw [if_neg]
    rintro ⟨h', -⟩
    exact h h'.symm
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    subst hij hjk
    rcases Int.even_or_odd (k + 1) with h | h
    · have h' : ¬ Odd (k + 1) := Int.not_odd_iff_even.mpr h
      simp [h']
    · have h' : ¬ Odd (k + 1 + 1) := Int.not_odd_iff_even.mpr h.add_one
      simp [h']

/-- The contraction of `altComplex`: `s_n = 𝟙 : ℤ → ℤ` for `n` even and `s_n = 0` for `n` odd. -/
def altContraction : Homotopy (𝟙 altComplex) 0 where
  hom i j := if j = i + 1 ∧ Even i then 𝟙 (ModuleCat.of ℤ ℤ) else 0
  zero i j h := by
    simp only [ComplexShape.down_Rel] at h
    exact if_neg fun h' => h h'.1.symm
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    rcases Int.even_or_odd i with h | h
    · have h' : ¬ Odd i := Int.not_odd_iff_even.mpr h
      simp [altComplex, h, h', parity_simps]
    · have h' : ¬ Even i := Int.not_even_iff_odd.mpr h
      simp [altComplex, h, h', parity_simps]

/-- `ℤ` in every degree with zero differential: unbounded, with homology `ℤ` in every degree. -/
abbrev constComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0

/-- `ℤ` is not a zero object of `ModuleCat ℤ`. -/
theorem int_moduleCat_not_isZero : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h => by
  have := ModuleCat.subsingleton_of_isZero h
  exact one_ne_zero (@Subsingleton.elim ℤ this 1 0)

/-- Every degree of the zero complex of `R`-modules is a trivial module. -/
theorem zero_X_subsingleton {R : Type u} [Ring R] (n : ℤ) :
    Subsingleton ((0 : ChainComplex (ModuleCat.{v} R) ℤ).X n) :=
  ModuleCat.subsingleton_of_isZero ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _))

/-- A chain homotopy `𝟙 ≃ 0` makes a complex homotopy equivalent to the zero complex. -/
theorem nonempty_homotopyEquiv_zero_of_contraction {R : Type u} [Ring R]
    {K : ChainComplex (ModuleCat.{v} R) ℤ} (s : Homotopy (𝟙 K) 0) :
    Nonempty (HomotopyEquiv K 0) :=
  ⟨{ hom := 0
     inv := 0
     homotopyHomInvId := (Homotopy.ofEq (by simp)).trans s.symm
     homotopyInvHomId := Homotopy.ofEq ((isZero_zero _).eq_of_src _ _) }⟩

/-- A chain contraction `s` of a `ℤ`-graded chain complex satisfies Davis–Kirk's identity
`∂_{n+1} s_n + s_{n-1} ∂_n = Id_{C_n}` (diagrammatic order), with Davis–Kirk's sign. -/
theorem homotopy_id_zero_davisKirk {V : Type u} [Category.{v} V] [Preadditive V]
    {C : ChainComplex V ℤ} (s : Homotopy (𝟙 C) 0) (n : ℤ) :
    s.hom n (n + 1) ≫ C.d (n + 1) n + C.d n (n - 1) ≫ s.hom (n - 1) n = 𝟙 (C.X n) := by
  have h := s.comm n
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp), id_f, zero_f,
    add_zero] at h
  exact (h.trans (add_comm _ _)).symm

/-- The nonzero acyclic complex `altComplex` (`ℤ` everywhere, `∂` alternately `𝟙` and `0`) has
a chain contraction. -/
theorem altComplex_contractible : Nonempty (Homotopy (𝟙 altComplex) 0) :=
  ⟨altContraction⟩

/-- The zero complex has a chain contraction, `s = 0`. -/
theorem zero_contractible {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] :
    Nonempty (Homotopy (𝟙 (0 : ChainComplex V ℤ)) 0) :=
  ⟨Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)⟩

/-- `ℤ` in every degree with zero differential (nonzero homology) has no chain contraction:
`∂s + s∂ = 0 ≠ Id`. -/
theorem constComplex_no_contraction : IsEmpty (Homotopy (𝟙 constComplex) 0) := by
  refine ⟨fun s => int_moduleCat_not_isZero ?_⟩
  have h := homotopy_id_zero_davisKirk s 0
  rw [comp_zero, zero_comp, add_zero] at h
  exact (IsZero.iff_id_eq_zero _).mpr h.symm

/-- Davis–Kirk's boundary of `M(f)` on the `C_{n-1}` summand: its `C_{n-1}`-component (the
`-Id` entry of the row `(-Id, ∂, 0)`) is `-𝟙`, and its `C'_{n-1}`-component (the row
`(f, 0, ∂')`) is `f`. -/
theorem mappingCylinder_d_inlX {V : Type u} [Category.{v} V] [Preadditive V]
    [HasBinaryBiproducts V] {C C' : ChainComplex V ℤ} (f : C ⟶ C') (n : ℤ)
    (h1 : (ComplexShape.down ℤ).Rel n (n - 1)) :
    homotopyCofiber.inlX (biprod.lift f (-𝟙 C)) (n - 1) n h1 ≫
        (mappingCylinder f).d n (n - 1) ≫ homotopyCofiber.sndX (biprod.lift f (-𝟙 C)) (n - 1) ≫
          (biprod.snd : C' ⊞ C ⟶ C).f (n - 1) = -𝟙 (C.X (n - 1)) ∧
      homotopyCofiber.inlX (biprod.lift f (-𝟙 C)) (n - 1) n h1 ≫
        (mappingCylinder f).d n (n - 1) ≫ homotopyCofiber.sndX (biprod.lift f (-𝟙 C)) (n - 1) ≫
          (biprod.fst : C' ⊞ C ⟶ C').f (n - 1) = f.f (n - 1) := by
  have h2 : (ComplexShape.down ℤ).Rel (n - 1) (n - 1 - 1) := by simp
  have hs : (biprod.lift f (-𝟙 C)).f (n - 1) ≫ (biprod.snd : C' ⊞ C ⟶ C).f (n - 1) =
      -𝟙 (C.X (n - 1)) := by
    rw [← comp_f, biprod.lift_snd, neg_f_apply, id_f]
  have hf : (biprod.lift f (-𝟙 C)).f (n - 1) ≫ (biprod.fst : C' ⊞ C ⟶ C').f (n - 1) =
      f.f (n - 1) := by
    rw [← comp_f, biprod.lift_fst]
  simp only [homotopyCofiber_d, homotopyCofiber.inlX_d_assoc _ n (n - 1) (n - 1 - 1) h1 h2,
    add_comp, neg_comp, assoc, homotopyCofiber.inlX_sndX_assoc, homotopyCofiber.inrX_sndX_assoc,
    zero_comp, comp_zero, neg_zero, zero_add, hs, hf, and_self]

/-- `M(f)` retracts onto `C'` (`π ∘ ι_{C'} = Id`) by a chain homotopy
equivalence. -/
theorem mappingCylinder_retract {V : Type u} [Category.{v} V] [Preadditive V]
    [HasBinaryBiproducts V] {C C' : ChainComplex V ℤ} (f : C ⟶ C') :
    mappingCylinder.ιTarget f ≫ mappingCylinder.π f = 𝟙 C' ∧
      Nonempty (HomotopyEquiv (mappingCylinder f) C') :=
  ⟨by simp [mappingCylinder.ιTarget, mappingCylinder.π],
    ⟨mappingCylinder.homotopyEquiv f fun j => ⟨j + 1, by simp⟩⟩⟩

/-- Mathlib's `HomologicalComplex.cylinder` is Davis–Kirk's `Cyl(C) = M(Id_C)`, and it is chain
homotopy equivalent to `C`. -/
theorem cylinder_agreement {V : Type u} [Category.{v} V] [Preadditive V]
    [HasBinaryBiproducts V] (C : ChainComplex V ℤ) :
    HomologicalComplex.cylinder C = mappingCylinder (𝟙 C) ∧
      Nonempty (HomotopyEquiv (HomologicalComplex.cylinder C) C) :=
  ⟨rfl, ⟨cylinder.homotopyEquiv C fun j => ⟨j + 1, by simp⟩⟩⟩

/-- The cylinder of the zero complex is zero (every summand
`C_{n-1} ⊕ C_n ⊕ C_n` vanishes). -/
theorem cylinder_zero {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
    [HasZeroObject V] : IsZero (HomologicalComplex.cylinder (0 : ChainComplex V ℤ)) := by
  have hz : ∀ n, IsZero ((0 : ChainComplex V ℤ).X n) := fun n =>
    (HomologicalComplex.eval V _ n).map_isZero (isZero_zero _)
  refine (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _ fun n => ?_)
  refine IsZero.eq_of_src (homotopyCofiber.isZero_X
    (biprod.lift (𝟙 (0 : ChainComplex V ℤ)) (-𝟙 0)) n ?_ fun j _ => hz j) _ _
  exact (HomologicalComplex.eval V _ n).map_isZero
    ((biprod_isZero_iff _ _).mpr ⟨isZero_zero _, isZero_zero _⟩)

/-- `R` in degree `0` (a bounded complex of finitely generated free modules)
is perfect. -/
theorem isPerfect_single_self (R : Type u) [Ring R] :
    IsPerfect ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
      (ModuleCat.of R R)) := by
  refine ⟨_, ?_, fun i => ?_, fun i => ?_, 𝟙 _, inferInstance⟩
  · refine (Set.finite_singleton (0 : ℤ)).subset fun i hi => ?_
    by_contra h
    rw [Set.mem_ofPred_eq] at hi
    have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℤ) 0 (ModuleCat.of R R) i (by simpa using h))
    exact not_nontrivial _ hi
  · by_cases h : i = 0
    · subst h
      exact Module.Finite.equiv (HomologicalComplex.singleObjXSelf _ 0 _).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℤ) 0 (ModuleCat.of R R) i h)
      infer_instance
  · by_cases h : i = 0
    · subst h
      exact Module.Projective.of_equiv'
        (HomologicalComplex.singleObjXSelf _ 0 _).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℤ) 0 (ModuleCat.of R R) i h)
      infer_instance

/-- A complex with a chain contraction is perfect: it is quasi-isomorphic to `0`. -/
theorem isPerfect_of_contraction {R : Type u} [Ring R] {K : ChainComplex (ModuleCat.{v} R) ℤ}
    (s : Homotopy (𝟙 K) 0) : IsPerfect K := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_zero_of_contraction s
  refine ⟨0, ?_, fun n => ?_, fun n => ?_, e.inv, e.symm.quasiIso_hom⟩
  · refine Set.finite_empty.subset fun n hn => ?_
    rw [Set.mem_ofPred_eq] at hn
    have : Subsingleton ((0 : ChainComplex (ModuleCat.{v} R) ℤ).X n) := zero_X_subsingleton n
    exact absurd hn (not_nontrivial _)
  · have : Subsingleton ((0 : ChainComplex (ModuleCat.{v} R) ℤ).X n) := zero_X_subsingleton n
    infer_instance
  · have : Subsingleton ((0 : ChainComplex (ModuleCat.{v} R) ℤ).X n) := zero_X_subsingleton n
    infer_instance

/-- The zero complex is perfect. -/
theorem isPerfect_zero {R : Type u} [Ring R] :
    IsPerfect (0 : ChainComplex (ModuleCat.{v} R) ℤ) :=
  let ⟨s⟩ := zero_contractible (V := ModuleCat.{v} R)
  isPerfect_of_contraction s

/-- The unbounded contractible complex `altComplex` is perfect, although it is not itself bounded:
perfection is up to quasi-isomorphism. -/
theorem isPerfect_altComplex : IsPerfect altComplex :=
  isPerfect_of_contraction altContraction

/-- `ℤ` in every degree with zero differential is not perfect: a bounded complex `P` has `P_n = 0`
for some `n`, and then no chain map `P ⟶ K` reaches the homology `ℤ` in degree `n`. -/
theorem not_isPerfect_constComplex : ¬ IsPerfect constComplex := by
  rintro ⟨P, hb, -, -, f, hf⟩
  obtain ⟨n, hn⟩ := hb.infinite_compl.nonempty
  have : Subsingleton (P.X n) := not_nontrivial_iff_subsingleton.mp hn
  obtain ⟨x, w, -, h⟩ := ((moduleCat_quasiIsoAt_iff f (n + 1) n (n - 1) (by simp) (by simp)).mp
    (hf.quasiIsoAt n)).1 (1 : ℤ) rfl
  rw [Subsingleton.elim x 0, map_zero] at h
  exact one_ne_zero (h.trans (zero_add _))

/-- A module with a presentation `0 → P₁ → P₀ → M → 0` by finitely generated projective modules
is perfect, placed in degree `0`. -/
theorem isPerfect_single_of_exact {R : Type u} [Ring R] {P₁ P₀ M : ModuleCat.{v} R}
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ M) (h₁ : Module.Finite R P₁ ∧ Module.Projective R P₁)
    (h₀ : Module.Finite R P₀ ∧ Module.Projective R P₀)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p) :
    IsPerfect ((single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj M) := by
  have hr : (ComplexShape.down ℤ).Rel 1 0 := by simp
  have hX : ∀ n : ℤ, n ≠ 1 → n ≠ 0 → Subsingleton ((double i hr).X n) := fun n hn hn' =>
    ModuleCat.subsingleton_of_isZero (isZero_double_X i hr n hn hn')
  have hw : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => he.apply_apply_eq_zero x)
  have hd : (double i hr).d 1 0 =
      (doubleXIso₀ i hr).hom ≫ i ≫ (doubleXIso₁ i hr one_ne_zero).inv := double_d i hr one_ne_zero
  let φ : double i hr ⟶ (single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj M :=
    mkHomToSingle ((doubleXIso₁ i hr one_ne_zero).hom ≫ p) fun j hj => by
      obtain rfl : j = 1 := by simpa using hj.symm
      rw [hd]
      simp [hw]
  refine ⟨double i hr, ?_, fun n => ?_, fun n => ?_, φ, ⟨fun n => ?_⟩⟩
  · refine ((Set.finite_singleton (0 : ℤ)).insert 1).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    have := hX n h.1 h.2
    exact not_nontrivial _ hn
  · by_cases h : n = 1
    · subst h
      have := h₁.1
      exact Module.Finite.equiv (doubleXIso₀ i hr).symm.toLinearEquiv
    · by_cases h' : n = 0
      · subst h'
        have := h₀.1
        exact Module.Finite.equiv (doubleXIso₁ i hr one_ne_zero).symm.toLinearEquiv
      · have := hX n h h'
        infer_instance
  · by_cases h : n = 1
    · subst h
      have := h₁.2
      exact Module.Projective.of_equiv' (doubleXIso₀ i hr).symm.toLinearEquiv
    · by_cases h' : n = 0
      · subst h'
        have := h₀.2
        exact Module.Projective.of_equiv' (doubleXIso₁ i hr one_ne_zero).symm.toLinearEquiv
      · have := hX n h h'
        infer_instance
  · rw [moduleCat_quasiIsoAt_iff φ (n + 1) n (n - 1) (by simp) (by simp)]
    by_cases h : n = 0
    · subst h
      have hφ : ∀ x, φ.f 0 x = (singleObjXSelf (ComplexShape.down ℤ) 0 M).inv
          (p ((doubleXIso₁ i hr one_ne_zero).hom x)) := fun x => by
        rw [mkHomToSingle_f]
        rfl
      refine ⟨fun z _ => ?_, fun x w _ hx => ?_⟩
      · obtain ⟨a, ha⟩ := hp ((singleObjXSelf (ComplexShape.down ℤ) 0 M).hom z)
        refine ⟨(doubleXIso₁ i hr one_ne_zero).inv a, 0, ?_, ?_⟩
        · rw [double_d_eq_zero₀ _ _ _ _ zero_ne_one]
          rfl
        · simp [hφ, ha]
      · rw [single_obj_d, hφ] at hx
        have hx' : p ((doubleXIso₁ i hr one_ne_zero).hom x) = 0 := by
          simpa using congrArg (singleObjXSelf (ComplexShape.down ℤ) 0 M).hom hx
        obtain ⟨y, hy⟩ := (he _).mp hx'
        refine ⟨(doubleXIso₀ i hr).inv y, ?_⟩
        change x = (double i hr).d 1 0 ((doubleXIso₀ i hr).inv y)
        rw [hd]
        simp [hy]
    · have hL : Subsingleton (((single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj M).X n) :=
        ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (ComplexShape.down ℤ) 0 M n h)
      refine ⟨fun z _ => ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩, fun x _ hx _ => ⟨0, ?_⟩⟩
      rw [map_zero]
      by_cases h' : n = 1
      · subst h'
        rw [sub_self, hd] at hx
        have hx' : i ((doubleXIso₀ i hr).hom x) = 0 := by
          simpa using congrArg (doubleXIso₁ i hr one_ne_zero).hom hx
        have := hi (hx'.trans (map_zero i.hom).symm)
        simpa using congrArg (doubleXIso₀ i hr).inv this
      · have := hX n h' h
        exact Subsingleton.elim _ _

/-- `ℤ/2` in degree `0` is perfect over `ℤ`, by the presentation `0 → ℤ --2--> ℤ → ℤ/2 → 0`. -/
theorem isPerfect_single_zmod_two :
    IsPerfect ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))) :=
  isPerfect_single_of_exact (ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2))
    (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap) ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩ (fun a b h => mul_left_cancel₀ two_ne_zero h)
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))) (fun a => by
      change (a : ZMod 2) = 0 ↔ ∃ b : ℤ, 2 * b = a
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩)

/-- A quasi-isomorphism of complexes of modules restricts to one along a renumbering of the degrees
that keeps neighbours. -/
theorem quasiIso_restrictionMap {R : Type u} [Ring R] {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]
    (hp : ∀ j, e.f (c.prev j) = c'.prev (e.f j)) (hn : ∀ j, e.f (c.next j) = c'.next (e.f j))
    {K L : HomologicalComplex (ModuleCat.{v} R) c'} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso (restrictionMap f e) := by
  refine ⟨fun j => ?_⟩
  rw [quasiIsoAt_iff' _ _ j _ rfl rfl]
  exact (quasiIsoAt_iff' f (e.f (c.prev j)) (e.f j) (e.f (c.next j)) (hp j).symm (hn j).symm).mp
    (hf.quasiIsoAt _)

/-- `K` is perfect exactly when the cochain complex `n ↦ K_{-n}` is a perfect object of the derived
category. -/
theorem isPerfect_iff_derivedCategory {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)] (K : ChainComplex (ModuleCat.{v} R) ℤ) :
    IsPerfect K ↔ DerivedCategory.IsPerfect
      (DerivedCategory.Q.obj ((cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj K)) := by
  constructor
  · rintro ⟨P, hb, hf, hp, f, hq⟩
    refine ⟨(cochainComplexEquivalence (ModuleCat.{v} R)).functor.obj P,
      ⟨?_, fun r => ⟨hf (-r), hp (-r)⟩⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hb.bddBelow
      obtain ⟨b, hb⟩ := hb.bddAbove
      refine ⟨-b, -a, (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => ?_,
        (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => ?_⟩
      · refine (ModuleCat.isZero_iff_subsingleton (M := P.X (-i))).mpr
          (not_nontrivial_iff_subsingleton.mp fun h => ?_)
        have := hb h
        lia
      · refine (ModuleCat.isZero_iff_subsingleton (M := P.X (-i))).mpr
          (not_nontrivial_iff_subsingleton.mp fun h => ?_)
        have := ha h
        lia
    · have := (DerivedCategory.isIso_Q_map_iff_quasiIso _
        (φ := (cochainComplexEquivalence (ModuleCat.{v} R)).functor.map f)).mpr
          (quasiIso_restrictionMap ComplexShape.embeddingUpIntDownInt (fun j => by simp; lia)
            (fun j => by simp; lia) f hq)
      exact ⟨asIso (DerivedCategory.Q.map
        ((cochainComplexEquivalence (ModuleCat.{v} R)).functor.map f))⟩
  · rintro ⟨L, ⟨⟨a, b, ha, hb⟩, hL⟩, ⟨e⟩⟩
    have : ∀ n, Projective (L.X n) := fun n =>
      have := (hL n).2
      ModuleCat.projective_of_categoryTheory_projective _
    have := CochainComplex.isKProjective_of_projective L b
    obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L _).surjective
      ((DerivedCategory.quotientCompQhIso _).hom.app L ≫ e.hom ≫
        (DerivedCategory.quotientCompQhIso _).inv.app _)
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    have hg' : QuasiIso g := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
      have h := (DerivedCategory.quotientCompQhIso _).hom.naturality g
      rw [Functor.comp_map, hg, assoc, assoc, Iso.inv_hom_id_app, comp_id] at h
      rw [← (cancel_epi _).mp h]
      infer_instance
    let E := cochainComplexEquivalence (ModuleCat.{v} R)
    have hq : QuasiIso (E.inverse.map g) :=
      quasiIso_restrictionMap ComplexShape.embeddingDownIntUpInt (fun j => by simp; lia)
        (fun j => by simp; lia) g hg'
    refine ⟨E.inverse.obj L, ?_, fun n => (hL (-n)).1, fun n => (hL (-n)).2,
      E.inverse.map g ≫ E.unitIso.inv.app K, inferInstance⟩
    refine (Set.finite_Icc (-b) (-a)).subset fun n hn => ?_
    by_contra h
    have : IsZero (L.X (-n)) := by
      rcases lt_or_ge n (-b) with h' | h'
      · exact L.isZero_of_isStrictlyLE b (-n) (by lia)
      · exact L.isZero_of_isStrictlyGE a (-n) (by simp only [Set.mem_Icc] at h; lia)
    exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.subsingleton_of_isZero this) hn

end ChainComplex
