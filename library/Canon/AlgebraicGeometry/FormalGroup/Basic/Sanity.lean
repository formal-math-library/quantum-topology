import Canon.AlgebraicGeometry.FormalGroup.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.MvPolynomial.Ideal

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- The identity `S → S` has local coordinates of every order, with `t = 0`. -/
private theorem hasLocalCoordinates_id' (S : Scheme.{u}) (n : ℕ) :
    Hom.HasLocalCoordinates (𝟙 S) (𝟙 S) n := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hI : Ideal.span (Set.range (MvPolynomial.X (R := Γ(S, U)) (σ := Fin 0))) ^ (n + 1) = ⊥ := by
    rw [Set.range_eq_empty, Ideal.span_empty, ← Ideal.zero_eq_bot, zero_pow n.succ_ne_zero]
  let e := (Ideal.quotEquivOfEq hI).trans
    ((RingEquiv.quotientBot _).trans (MvPolynomial.isEmptyRingEquiv Γ(S, U) (Fin 0)))
  refine ⟨⟨U, hU⟩, hxU, 0, e.toCommRingCatIso, le_rfl, ?_, ?_⟩
  · ext r
    change e (Ideal.Quotient.mk _ (MvPolynomial.C r)) = r
    simp only [e, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingEquiv.quotientBot_mk,
      MvPolynomial.isEmptyRingEquiv_eq_coeff_zero, MvPolynomial.coeff_zero_C]
  · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    change S.presheaf.map (𝟙 _) (e (Ideal.Quotient.mk _ p)) = MvPolynomial.coeff 0 p
    simp only [S.presheaf.map_id, CommRingCat.id_apply, e, RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk, RingEquiv.quotientBot_mk, MvPolynomial.isEmptyRingEquiv_eq_coeff_zero]

/-- The ideal sheaf of `⊥` is zero. -/
private theorem isZero_idealModule_bot'' (X : Scheme.{u}) :
    IsZero (⊥ : X.IdealSheafData).idealModule := by
  have h : Mono ((SheafOfModules.forget _).map (SheafOfModules.unitToPushforwardObjUnit
      (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom)) :=
    PresheafOfModules.mono_of_injective fun U _ _ hab =>
      (ConcreteCategory.bijective_of_isIso ((⊥ : X.IdealSheafData).subschemeι.app U.unop)).1 hab
  have hm : Mono (SheafOfModules.unitToPushforwardObjUnit
      (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom) :=
    (SheafOfModules.forget _).mono_of_mono_map h
  exact isZero_kernel_of_mono (SheafOfModules.unitToPushforwardObjUnit
    (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom)

/-- The conormal sheaf of an isomorphism is zero. -/
private theorem isZero_conormalSheaf_of_isIso {X Y : Scheme.{u}} (i : X ⟶ Y) [IsIso i] :
    IsZero i.conormalSheaf := by
  unfold Hom.conormalSheaf
  rw [Hom.ker_eq_bot_of_isIso]
  exact Functor.map_isZero _ (isZero_idealModule_bot'' Y)

/-- The free module on no generators is zero. -/
private theorem isZero_free_pEmpty (X : Scheme.{u}) :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]
  exact (SheafOfModules.free _).freeHomEquiv.injective (funext fun i => i.elim)

/-- Generating sections with invertible `π`, pushed along an isomorphism, have invertible `π`. -/
private theorem isIso_ofEpi_π' {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (σ : M.GeneratingSections) [IsIso σ.π]
    (p : M ⟶ N) [IsIso p] : IsIso (σ.ofEpi p).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' ‹_› ‹_›

/-- Finitely many generating sections stay finitely many along an epimorphism. -/
private theorem isFiniteType_ofEpi' {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (σ : M.GeneratingSections)
    [Finite σ.I] (p : M ⟶ N) [Epi p] : (σ.ofEpi p).IsFiniteType :=
  ⟨‹Finite σ.I›⟩

/-- A sheaf of modules isomorphic to a free module of finite rank is locally free of finite
type. -/
private theorem isLocallyFree_and_isFiniteType_of_iso_free' {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M : SheafOfModules.{u} R} (I : Type u) [Finite I] (e : SheafOfModules.free (R := R) I ≅ M) :
    SheafOfModules.IsLocallyFree M ∧ SheafOfModules.IsFiniteType M := by
  let q0 := (SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData
  let q : M.LocalGeneratorsData :=
    { I := q0.I
      X := q0.X
      coversTop := q0.coversTop
      generators := fun x => (q0.generators x).ofEpi (e.hom.over (q0.X x)) }
  have h1 : q.IsLocallyFreeData := by
    constructor
    intro x
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q0) x
    have := Functor.map_isIso (SheafOfModules.overFunctor R (q0.X x)) e.hom
    exact isIso_ofEpi_π' (q0.generators x) (e.hom.over (q0.X x))
  have h2 : q.IsFiniteType := by
    constructor
    intro x
    have : Finite (q0.generators x).I := (inferInstance : Finite I)
    exact isFiniteType_ofEpi' (q0.generators x) (e.hom.over (q0.X x))
  refine ⟨q.isLocallyFree, ?_⟩
  constructor
  refine ⟨q.shrink.{u}, ?_⟩
  constructor
  intro x
  exact h2.isFiniteType _

/-- A zero `O_X`-module is locally free of finite type (helper: free on no generators). -/
private theorem isLocallyFree_and_isFiniteType_of_isZero {X : Scheme.{u}} {M : X.Modules}
    (hM : IsZero M) : SheafOfModules.IsLocallyFree M ∧ SheafOfModules.IsFiniteType M :=
  isLocallyFree_and_isFiniteType_of_iso_free' (R := X.ringCatSheaf) PEmpty.{u + 1}
    ((isZero_free_pEmpty X).iso hM)

/-- A zero `O_S`-module on a nonempty scheme is not locally free of rank `1`: on a
nonempty chart `U`, `O_U` free on one generator would be zero, but `Γ(S, U) ≠ 0`. -/
private theorem not_isLocallyFreeOfRank_one_of_isZero {S : Scheme.{u}} [Nonempty S]
    {M : S.Modules} (hM : IsZero M) : ¬ M.IsLocallyFreeOfRank 1 := by
  rintro ⟨q, hq, hI⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨V, f, ⟨i, ⟨g⟩⟩, hxV⟩ := q.coversTop ⊤ x (by simp only [TopologicalSpace.Opens.mem_top])
  have : Nonempty (q.X i) := ⟨⟨x, leOfHom g hxV⟩⟩
  have hsub : ∀ Y, Subsingleton ((M.over (q.X i)).val.obj Y) := fun Y =>
    ModuleCat.isZero_iff_subsingleton.mp
      ((PresheafOfModules.evaluation _ (op Y.unop.left)).map_isZero
        ((SheafOfModules.forget _).map_isZero hM))
  have key : ∀ c d : M.over (q.X i) ⟶ SheafOfModules.unit (S.ringCatSheaf.over (q.X i)), c = d :=
    fun c d => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext
      (LinearMap.ext fun z => by rw [show z = 0 from (hsub Y).elim z 0, map_zero, map_zero]))
  have := hq.isIso i
  obtain ⟨eI⟩ := hI i
  let N := SheafOfModules.unit (S.ringCatSheaf.over (q.X i))
  have hsec : ∀ s t : N.sections, s = t := fun s t => congrFun (N.freeHomEquiv.symm.injective
    ((cancel_epi (inv (q.generators i).π)).1
      (key (inv (q.generators i).π ≫ N.freeHomEquiv.symm fun _ => s)
        (inv (q.generators i).π ≫ N.freeHomEquiv.symm fun _ => t)))) (eI.symm 0)
  have h10 := congrArg (fun s : N.sections => s.val (op (Over.mk (𝟙 (q.X i)))))
    (hsec (PresheafOfModules.sectionsMk (fun X => (1 : (S.ringCatSheaf.over (q.X i)).obj.obj X))
      fun _ _ f => PresheafOfModules.unit_map_one _ f)
      (PresheafOfModules.sectionsMk (fun _ => 0) fun _ _ _ => map_zero _))
  exact one_ne_zero (α := Γ(S, q.X i)) h10

/-- The range of `e` lies in each `Inf^n`. -/
private theorem range_le_infinitesimalNeighborhood'' {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (n : ℕ) :
    Subfunctor.range e ≤ (Subfunctor.range e).infinitesimalNeighborhood n := by
  intro V a ha
  refine (le_iSup₂_of_le V a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
    le_rfl) : Subfunctor.ofSection a ≤ _) V
    (Subfunctor.mem_ofSection_obj a)
  refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ V.unop)
  rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
  refine ⟨_, 𝟙 _, 𝟙 _, ⟨⊥, ?_, (Subfunctor.range e).map _ ha⟩, Category.id_comp _⟩
  refine le_bot_iff.mp (IdealSheafData.le_def.mpr fun W => ?_)
  simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
  exact Ideal.pow_le_self n.succ_ne_zero

/-- For a presheaf of singletons, `Inf^n_S(Y)` is represented by `S` itself. -/
private def subsingletonRepresentableBy {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (hY : ∀ U, Subsingleton (Y.obj U)) (n : ℕ) :
    ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (Over.mk (𝟙 S)) where
  homEquiv {V} :=
    { toFun := fun f => ⟨e.app _ f, range_le_infinitesimalNeighborhood'' e n _ ⟨f, rfl⟩⟩
      invFun := fun _ => Over.homMk V.hom (Category.comp_id _)
      left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
      right_inv := fun _ => Subtype.ext ((hY _).elim _ _) }
  homEquiv_comp := fun _ _ => Subtype.ext ((hY _).elim _ _)

/-- Non-instance: over a nonempty base, a formal group is not the zero sheaf. The zero sheaf is a
formal Lie variety with `ω = 0`; a formal group has `ω_G` locally free of rank `1`. -/
theorem FormalGroup.not_forall_subsingleton {S : Scheme.{u}} [Nonempty S] (G : S.FormalGroup) :
    ¬ ∀ U, Subsingleton (G.sheaf.obj.obj U) := by
  intro hG
  have hY : ∀ U, Subsingleton ((G.sheaf.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj U) := hG
  exact not_isLocallyFreeOfRank_one_of_isZero (isZero_conormalSheaf_of_isIso (𝟙 S))
    (G.conormal_rank_one (subsingletonRepresentableBy _ hY 1) (𝟙 _) ((hY _).elim _ _))

/-- Degenerate: `S → S` with `e = 𝟙` is an `n`-germ for every `n` (`X = S`, `ω_e = 0`). -/
theorem isFormalLieGerm_id (S : Scheme.{u}) (n : ℕ) : Hom.IsFormalLieGerm (𝟙 S) (𝟙 S) n where
  section_comp := Category.id_comp _
  isAffineHom := inferInstance
  isClosedImmersion := inferInstance
  ker_pow_eq_bot := by rw [Hom.ker_eq_bot_of_isIso, pow_succ, bot_eq_zero, mul_zero]
  isLocallyFree := (isLocallyFree_and_isFiniteType_of_isZero
    (isZero_conormalSheaf_of_isIso (𝟙 S))).1
  isFiniteType := (isLocallyFree_and_isFiniteType_of_isZero
    (isZero_conormalSheaf_of_isIso (𝟙 S))).2
  hasLocalCoordinates := hasLocalCoordinates_id' S n

/-- Rings with a nonzero nilpotent, all of whose nilpotents square to zero. -/
private def NilpotentsSquareZero' (A : Type*) [CommRing A] : Prop :=
  (∃ a : A, IsNilpotent a ∧ a ≠ 0) ∧ ∀ a : A, IsNilpotent a → a ^ 2 = 0

/-- The property transports along ring isomorphisms. -/
private theorem NilpotentsSquareZero'.of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (h : NilpotentsSquareZero' A) : NilpotentsSquareZero' B := by
  obtain ⟨⟨a, ha, ha0⟩, h2⟩ := h
  refine ⟨⟨f a, ha.map f, by simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using ha0⟩,
    fun b hb => ?_⟩
  have := h2 (f.symm b) (hb.map f.symm)
  simpa only [map_pow, RingEquiv.apply_symm_apply, map_zero] using congrArg f this

/-- `k[ε]` has the nonzero nilpotent `ε`, and its nilpotents square to zero. -/
private theorem nilpotentsSquareZero'_dualNumber (k : Type*) [Field k] :
    NilpotentsSquareZero' (DualNumber k) := by
  refine ⟨⟨DualNumber.eps, ⟨2, by simp only [pow_two, DualNumber.eps_mul_eps]⟩, fun h => by
    simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero] using
      congrArg TrivSqZeroExt.snd h⟩, fun a ha => ?_⟩
  have h0 : a.fst = 0 := (ha.map (TrivSqZeroExt.fstHom k k k)).eq_zero
  have : a = TrivSqZeroExt.inr a.snd := TrivSqZeroExt.ext h0 rfl
  rw [this, pow_two, TrivSqZeroExt.inr_mul_inr]

/-- `A[x₁, …, x_t]/(x)³` over a reduced nontrivial `A` fails it. -/
private theorem not_nilpotentsSquareZero'_quotient (R : Type*) [CommRing R] [_root_.IsReduced R]
    [Nontrivial R] (t : ℕ) : ¬ NilpotentsSquareZero' (MvPolynomial (Fin t) R ⧸
      Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin t))) ^ 3) := by
  rintro ⟨⟨a, ha, ha0⟩, h2⟩
  rcases t with _ | t
  · have hI : Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin 0))) ^ 3 = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty, ← Ideal.zero_eq_bot, zero_pow three_ne_zero]
    let e := (Ideal.quotEquivOfEq hI).trans
      ((RingEquiv.quotientBot _).trans (MvPolynomial.isEmptyRingEquiv R (Fin 0)))
    exact ha0 (e.injective ((ha.map e).eq_zero.trans (map_zero e).symm))
  · set I := Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin (t + 1))))
    let x : MvPolynomial (Fin (t + 1)) R ⧸ I ^ 3 := Ideal.Quotient.mk _ (MvPolynomial.X 0)
    have hx : IsNilpotent x := ⟨3, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) 3⟩
    have hx2 := h2 x hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hx2
    let φ : MvPolynomial (Fin (t + 1)) R →+* Polynomial R :=
      (MvPolynomial.aeval fun i => if i = 0 then Polynomial.X else 0).toRingHom
    have hI : I ≤ (Ideal.span {Polynomial.X}).comap φ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      split_ifs
      · exact Ideal.mem_span_singleton_self _
      · exact zero_mem _
    have := (Ideal.le_comap_pow φ 3).trans' (Ideal.pow_right_mono hI 3) hx2
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.aeval_X,
      if_true] at this
    simpa only [Polynomial.coeff_X_pow, ↓reduceIte, one_ne_zero] using
      (Polynomial.X_pow_dvd_iff.1 this) 2 (by norm_num)

/-- Non-instance: over a field `k`, `π : T → Spec k` with a section `e` and `Γ(T) ≅ k[ε]` (e.g.
`Spec k[ε]` with its zero section) is not a `2`-germ: `k[ε] ≇ Γ(U)[x₁, …, x_t]/(x)³`, although
`ker(e)³ = 0` and `ω_e ≅ k` is free of rank `1`. -/
theorem not_isFormalLieGerm_two_of_dualNumber {k : Type u} [Field k] {T : Scheme.{u}}
    (π : T ⟶ Spec (.of k)) (e : Spec (.of k) ⟶ T) (φ : Γ(T, ⊤) ≅ CommRingCat.of (DualNumber k)) :
    ¬ π.IsFormalLieGerm e 2 := by
  intro h
  obtain ⟨⟨U, hU⟩, hxU, t, ψ, -, -, -⟩ := h.hasLocalCoordinates (default : PrimeSpectrum k)
  obtain rfl : U = ⊤ := eq_top_iff.2 fun y _ => Subsingleton.elim (α := PrimeSpectrum k) _ y ▸ hxU
  let g := (ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have : _root_.IsReduced Γ(Spec (.of k), ⊤) := isReduced_of_injective g g.injective
  have : Nontrivial Γ(Spec (.of k), ⊤) := g.symm.injective.nontrivial
  exact not_nilpotentsSquareZero'_quotient Γ(Spec (.of k), ⊤) t
    (NilpotentsSquareZero'.of_ringEquiv (ψ ≪≫ φ).commRingCatIsoToRingEquiv.symm
      (nilpotentsSquareZero'_dualNumber k))

/-- Non-instance: over a nonempty base, the unit `e : S → X` of an `n`-bud is not an
isomorphism (`X = S` has `ω_e = 0`, not of rank `1`). -/
theorem FormalGroupBud.not_isIso_e {S : Scheme.{u}} [Nonempty S] {n : ℕ}
    (B : S.FormalGroupBud n) : ¬ IsIso B.e := fun _ =>
  not_isLocallyFreeOfRank_one_of_isZero (isZero_conormalSheaf_of_isIso B.e) B.conormal_rank_one

/-- The left unit law `m(e, x) = x` of an `n`-bud: `x ↦ (e, x)` lifts to `Inf^n_S(X ×_S X)`
and `m` restricts to the identity along it. -/
theorem FormalGroupBud.exists_unitLeft {S : Scheme.{u}} {n : ℕ} (B : S.FormalGroupBud n) :
    ∃ l : B.X ⟶ B.π.pairNbhd B.e n,
      l ≫ B.π.pairNbhdι B.e n ≫ pullback.fst B.π B.π = B.π ≫ B.e ∧
      l ≫ B.π.pairNbhdι B.e n ≫ pullback.snd B.π B.π = 𝟙 B.X ∧ l ≫ B.mul = 𝟙 B.X :=
  ⟨B.unitRight ≫ B.swap, by rw [Category.assoc, B.swap_fst, B.unitRight_snd],
    by rw [Category.assoc, B.swap_snd, B.unitRight_fst],
    by rw [Category.assoc, B.swap_mul, B.unitRight_mul]⟩

/-- The representations `Xₙ = S` of `Inf^n_S(S)` for `X = S`, `e = 𝟙`. -/
private abbrev selfRep (S : Scheme.{u}) (n : ℕ) :=
  subsingletonRepresentableBy (𝟙 (yoneda.obj (Over.mk (𝟙 S))))
    (fun _ => ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩) n

/-- `Ω_{S/S} = 0`: the differentials of `S` over itself vanish. -/
private theorem subsingleton_kaehler_id (S : Scheme.{u}) (U : S.Opens) :
    Subsingleton (CommRingCat.KaehlerDifferential ((𝟙 S : S ⟶ S).c.app (op U))) :=
  letI := ((𝟙 S : S ⟶ S).c.app (op U)).hom.toAlgebra
  KaehlerDifferential.subsingleton_of_surjective _ _ fun b => ⟨b, rfl⟩

/-- Induction on `Ω_{B/A}`: it is spanned over `B` by the `db`. -/
private theorem kaehler_induction' {A B : CommRingCat.{u}} (f : A ⟶ B)
    {P : CommRingCat.KaehlerDifferential f → Prop} (x : CommRingCat.KaehlerDifferential f)
    (hd : ∀ b, P (CommRingCat.KaehlerDifferential.d b)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : B) x, P x → P (a • x)) : P x := by
  let := f.hom.toAlgebra
  have hx : x ∈ (⊤ : Submodule B (_root_.KaehlerDifferential A B)) := trivial
  rw [← KaehlerDifferential.span_range_derivation] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    exact hd b
  | zero =>
    have := hsmul 0 _ (hd 0)
    rwa [zero_smul] at this
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul a y _ hy => exact hsmul a y hy

/-- The laws `τ(db) = d(jₙ^* b)` and `τ(a x) = jₙ^*(a) τ(x)` determine the transition maps of
`n ↦ q_*Ω_{G_n/S}`: two systems on the same `(e, r)` have the same `τ`. -/
theorem PushforwardDifferentialsSystem.τ_eq {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    {e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y} {T : ℕ → Over S}
    {r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n)}
    (D D' : PushforwardDifferentialsSystem e r) : D.τ = D'.τ := by
  funext n
  refine PresheafOfModules.hom_ext fun U => ?_
  obtain ⟨U⟩ := U
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine kaehler_induction' ((T (n + 1)).hom.c.app (op U))
    (P := fun x => ((D.τ n).app (op U)).hom x = ((D'.τ n).app (op U)).hom x) x
    (fun b => ?_) (fun x y hx hy => ?_) (fun a x hx => ?_)
  · exact (D.τ_d n U b).trans (D'.τ_d n U b).symm
  · exact (((D.τ n).app (op U)).hom.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (((D'.τ n).app (op U)).hom.map_add x y).symm)
  · exact (D.τ_smul n U a x).trans ((congrArg _ hx).trans (D'.τ_smul n U a x).symm)

/-- The laws `τ(db) = d((jₙ ×_S jₙ)^* b)` and `τ(a x) = (jₙ ×_S jₙ)^*(a) τ(x)` determine the
transition maps of `n ↦ q_*Ω_{(G_n ×_S G_n)/G_n}`: two systems on the same `(e, r)` have the same
`τ`. -/
theorem PushforwardFstDifferentialsSystem.τ_eq {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    {e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y} {T : ℕ → Over S}
    {r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n)}
    (D D' : PushforwardFstDifferentialsSystem e r) : D.τ = D'.τ := by
  funext n
  refine PresheafOfModules.hom_ext fun U => ?_
  obtain ⟨U⟩ := U
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine kaehler_induction' ((T (n + 1)).hom.fstRingMap.app (op U))
    (P := fun x => ((D.τ n).app (op U)).hom x = ((D'.τ n).app (op U)).hom x) x
    (fun b => ?_) (fun x y hx hy => ?_) (fun a x hx => ?_)
  · exact (D.τ_d n U b).trans (D'.τ_d n U b).symm
  · exact (((D.τ n).app (op U)).hom.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (((D'.τ n).app (op U)).hom.map_add x y).symm)
  · exact (D.τ_smul n U a x).trans ((congrArg _ hx).trans (D'.τ_smul n U a x).symm)

/-- Degenerate: for `X = S`, `q^*Ω_{S/S} = lim_n Ω_{S/S} = 0`. -/
theorem isZero_pushforwardDifferentialsSystem_lim_self (S : Scheme.{u}) :
    IsZero (PushforwardDifferentialsSystem.lim (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) (selfRep S)) := by
  have hΩ : IsZero (𝟙 S : S ⟶ S).pushforwardDifferentials := by
    rw [IsZero.iff_id_eq_zero]
    refine PresheafOfModules.hom_ext fun U => ?_
    exact ModuleCat.hom_ext (LinearMap.ext fun _ =>
      @Subsingleton.elim _ (subsingleton_kaehler_id S U.unop) _ _)
  have := (PresheafOfModules.sheafificationAdjunction.{u} (J := Opens.grothendieckTopology S)
    (𝟙 S.ringCatSheaf.obj)).isLeftAdjoint
  have h0 : IsZero ((PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 _)).obj
      (𝟙 S : S ⟶ S).pushforwardDifferentials) :=
    Functor.map_isZero _ hΩ
  rw [IsZero.iff_id_eq_zero]
  exact limit.hom_ext fun _ => h0.eq_of_tgt _ _

/-- Degenerate: for `X = S`, `q_*Ω_{(S ×_S S)/S} = lim_n Ω_{(S ×_S S)/S} = 0`, whatever the
representations `Xₙ = S` (`pr₁ : S ×_S S → S` is an isomorphism). -/
theorem isZero_pushforwardFstDifferentialsSystem_lim_self (S : Scheme.{u})
    (r : ∀ n, ((Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
      n).toFunctor.RepresentableBy (Over.mk (𝟙 S))) :
    IsZero (PushforwardFstDifferentialsSystem.lim (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) r) := by
  have hΩ : IsZero (𝟙 S : S ⟶ S).pushforwardFstDifferentials := by
    rw [IsZero.iff_id_eq_zero]
    refine PresheafOfModules.hom_ext fun U => ?_
    have hiso : IsIso ((𝟙 S : S ⟶ S).fstRingMap.app U) := by
      change IsIso ((pullback.fst (𝟙 S) (𝟙 S)).appLE _
        ((pullback.fst (𝟙 S) (𝟙 S)) ⁻¹ᵁ ((𝟙 S : S ⟶ S) ⁻¹ᵁ U.unop)) le_rfl)
      rw [Hom.appLE_eq_app]
      infer_instance
    have hsurj : Function.Surjective ((𝟙 S : S ⟶ S).fstRingMap.app U) :=
      (ConcreteCategory.bijective_of_isIso ((𝟙 S : S ⟶ S).fstRingMap.app U)).2
    let := ((𝟙 S : S ⟶ S).fstRingMap.app U).hom.toAlgebra
    have hsub : Subsingleton
        (CommRingCat.KaehlerDifferential ((𝟙 S : S ⟶ S).fstRingMap.app U)) :=
      KaehlerDifferential.subsingleton_of_surjective _ _ hsurj
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim _ hsub _ _)
  have := (PresheafOfModules.sheafificationAdjunction.{u} (J := Opens.grothendieckTopology S)
    (𝟙 S.ringCatSheaf.obj)).isLeftAdjoint
  have h0 : IsZero ((PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 _)).obj
      (𝟙 S : S ⟶ S).pushforwardFstDifferentials) :=
    Functor.map_isZero _ hΩ
  rw [IsZero.iff_id_eq_zero]
  exact limit.hom_ext fun _ => h0.eq_of_tgt _ _

/-- `g.appLE V V e` is the identity when `g = 𝟙`. -/
private theorem appLE_eq_id_of_eq_id {T : Scheme.{u}} {g : T ⟶ T} (hg : g = 𝟙 T) (V : T.Opens)
    (e : V ≤ g ⁻¹ᵁ V) : g.appLE V V e = 𝟙 _ := by
  subst hg
  exact (Category.id_comp _).trans (T.presheaf.map_id _)

/-- For `q : T → S` with a section, `pr₁^* : Γ(T, q⁻¹U) → Γ(T ×_S T, q⁻¹U)` is injective: `pr₁`
has the section `(𝟙, s ∘ q)`. -/
private theorem injective_fstRingMap_app {S T : Scheme.{u}} (q : T ⟶ S) (s : S ⟶ T)
    (hs : s ≫ q = 𝟙 S) (U : S.Opens) : Function.Injective (q.fstRingMap.app (op U)) := by
  let σ : T ⟶ pullback q q := pullback.lift (𝟙 T) (q ≫ s) (by simp only [Category.id_comp,
      Category.assoc, hs, Category.comp_id])
  have hσ : σ ≫ pullback.fst q q = 𝟙 T := pullback.lift_fst _ _ _
  have hle : q ⁻¹ᵁ U ≤ σ ⁻¹ᵁ ((pullback.fst q q ≫ q) ⁻¹ᵁ U) := by
    rw [← Hom.comp_preimage, ← Category.assoc, hσ, Category.id_comp]
  intro a b hab
  have key := congrArg (σ.appLE _ _ hle) hab
  change (q.fstRingMap.app (op U) ≫ σ.appLE _ _ hle) a =
    (q.fstRingMap.app (op U) ≫ σ.appLE _ _ hle) b at key
  simp only [Hom.fstRingMap, Hom.pushforwardRingMap, Hom.appLE_comp_appLE] at key
  rwa [appLE_eq_id_of_eq_id hσ] at key

/-- The terms of `n ↦ q_*Ω_{(G_n ×_S G_n)/G_n}` are differentials relative to `G_n`, not to `S`:
for `q : T → S` with a section (as `q : G_n → S` has `e`) and `a ≠ 0` in `Γ(T, q⁻¹U)`,
`pr₁^* a ≠ 0`, yet `d(pr₁^* a) = 0` in `q_*Ω_{(T ×_S T)/T}(U)`. -/
theorem Hom.pushforwardFstDifferentials_d_fst {S T : Scheme.{u}} (q : T ⟶ S) (s : S ⟶ T)
    (hs : s ≫ q = 𝟙 S) (U : S.Opens) (a : Γ(T, q ⁻¹ᵁ U)) (ha : a ≠ 0) :
    q.fstRingMap.app (op U) a ≠ 0 ∧
      (CommRingCat.KaehlerDifferential.d (f := q.fstRingMap.app (op U))
        (q.fstRingMap.app (op U) a) : q.pushforwardFstDifferentials.obj (op U)) = 0 :=
  ⟨fun h => ha (injective_fstRingMap_app q s hs U (h.trans (map_zero _).symm)),
    (CommRingCat.KaehlerDifferential.D _).d_map a⟩

/-- `f.appLE` depends on `f` only up to equality. -/
private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g) (U : Y.Opens)
    (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) : f.appLE U V h = g.appLE U V (hfg ▸ h) := by
  subst hfg
  rfl

/-- `q⁻¹X ⊆ (q ≫ e)⁻¹(q⁻¹X)` for a section `e` of `q`. -/
private theorem le_preimage_retract {S T : Scheme.{u}} {q : T ⟶ S} {e : S ⟶ T} (he : e ≫ q = 𝟙 S)
    (X : S.Opens) : q ⁻¹ᵁ X ≤ (q ≫ e) ⁻¹ᵁ (q ⁻¹ᵁ X) := by
  rw [Hom.comp_preimage, ← Hom.comp_preimage e q, he]
  exact le_rfl

/-- `(q ≫ e)^*` on `Γ(T, q⁻¹X)`. -/
private noncomputable abbrev retractEndo {S T : Scheme.{u}} (q : T ⟶ S) (e : S ⟶ T)
    (he : e ≫ q = 𝟙 S) (X : S.Opens) : Γ(T, q ⁻¹ᵁ X) ⟶ Γ(T, q ⁻¹ᵁ X) :=
  (q ≫ e).appLE _ _ (le_preimage_retract he X)

/-- The derivation `b ↦ b − (q ≫ e)^* b` of `q_*O_T` relative to `O_S`, for a section `e` of
`q` whose ideal squares to zero. -/
private noncomputable def sectionDerivation {S T : Scheme.{u}} (q : T ⟶ S) (e : S ⟶ T)
    (he : e ≫ q = 𝟙 S)
    (hK : ∀ (V : T.Opens) (h : V ≤ (q ≫ e) ⁻¹ᵁ V) (y z : Γ(T, V)),
      (q ≫ e).appLE V V h y = 0 → (q ≫ e).appLE V V h z = 0 → y * z = 0) :
    (_root_.PresheafOfModules.unit _).Derivation' q.c where
  d {X} := AddMonoidHom.id _ - (retractEndo q e he X.unop).hom.toAddMonoidHom
  d_mul {X} a b := by
    obtain ⟨a, rfl⟩ : ∃ a' : Γ(T, q ⁻¹ᵁ X.unop), a' = a := ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b' : Γ(T, q ⁻¹ᵁ X.unop), b' = b := ⟨b, rfl⟩
    have hσσ : ∀ x, retractEndo q e he X.unop (retractEndo q e he X.unop x) =
        retractEndo q e he X.unop x := fun x => by
      rw [← CommRingCat.comp_apply, Hom.appLE_comp_appLE]
      rw [appLE_congr_hom (show (q ≫ e) ≫ q ≫ e = q ≫ e by
        rw [Category.assoc, ← Category.assoc e, he, Category.id_comp])]
    have key := hK _ (le_preimage_retract he X.unop) (a - retractEndo q e he X.unop a)
      (b - retractEndo q e he X.unop b) (by rw [map_sub, hσσ, sub_self])
      (by rw [map_sub, hσσ, sub_self])
    change a * b - retractEndo q e he X.unop (a * b) =
      a * (b - retractEndo q e he X.unop b) + b * (a - retractEndo q e he X.unop a)
    rw [map_mul]
    linear_combination (-1 : Γ(T, q ⁻¹ᵁ X.unop)) * key
  d_map {X Y} f x := by
    obtain ⟨x, rfl⟩ : ∃ x' : Γ(T, q ⁻¹ᵁ X.unop), x' = x := ⟨x, rfl⟩
    change _ - retractEndo q e he Y.unop (T.presheaf.map ((TopologicalSpace.Opens.map
      q.base).op.map f) x) = T.presheaf.map ((TopologicalSpace.Opens.map q.base).op.map f)
        (x - retractEndo q e he X.unop x)
    rw [map_sub]
    congr 1
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Hom.map_appLE, Hom.appLE_map]
  d_app {X} a := by
    change (q.app X.unop a : Γ(T, q ⁻¹ᵁ X.unop)) - retractEndo q e he X.unop (q.app X.unop a) = 0
    rw [sub_eq_zero, ← CommRingCat.comp_apply, Hom.app_eq_appLE, Hom.appLE_comp_appLE,
      appLE_congr_hom (show (q ≫ e) ≫ q = q by rw [Category.assoc, he, Category.comp_id])]

/-- A compatible family `dₙ : O_S → Pₙ` with `d_m ≫ ψ ≠ 0` for some map `ψ` to a sheaf makes
`lim_n sheafify(Pₙ)` non-zero: the `dₙ` sheafify to a cone. -/
private theorem not_isZero_limit_sheafify {S : Scheme.{u}}
    {P : ℕ → _root_.PresheafOfModules.{u} S.ringCatSheaf.obj}
    (τ : ∀ n, P (n + 1) ⟶ P n)
    (d : ∀ n, _root_.PresheafOfModules.unit S.ringCatSheaf.obj ⟶ P n)
    (hd : ∀ n, d (n + 1) ≫ τ n = d n) (m : ℕ) (N : S.Modules)
    (ψ : P m ⟶ (PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).obj
      ((SheafOfModules.forget _).obj N))
    (hψ : d m ≫ ψ ≠ 0) :
    ¬ IsZero (limit (Functor.ofOpSequence (X := fun n => (PresheafOfModules.sheafification
      (R := S.ringCatSheaf) (𝟙 _)).obj (P n)) fun n =>
        (PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 _)).map (τ n))) := by
  intro hL
  let F := PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 S.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u}
    (J := Opens.grothendieckTopology S) (𝟙 S.ringCatSheaf.obj)
  let c : Cone (Functor.ofOpSequence (X := fun n => F.obj (P n)) fun n => F.map (τ n)) :=
    { pt := F.obj (_root_.PresheafOfModules.unit _)
      π := NatTrans.ofOpSequence (fun n => F.map (d n)) fun n => by
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        change 𝟙 _ ≫ F.map (d n) = F.map (d (n + 1)) ≫ F.map (τ n)
        rw [Category.id_comp, ← F.map_comp, hd] }
  have h0 : F.map (d m) = 0 := by
    have := limit.lift_π c (op m)
    rw [hL.eq_of_tgt (limit.lift _ c) 0, zero_comp] at this
    exact this.symm
  apply hψ
  let g := (adj.homEquiv _ _).symm ψ
  have hg : adj.homEquiv _ _ g = ψ := Equiv.apply_symm_apply _ _
  have k1 : adj.homEquiv _ _ (F.map (d m) ≫ g) = d m ≫ adj.homEquiv _ _ g :=
    adj.homEquiv_naturality_left (d m) g
  have k0 : adj.homEquiv _ _ (F.map 0 ≫ g) = 0 ≫ adj.homEquiv _ _ g :=
    adj.homEquiv_naturality_left (0 : _root_.PresheafOfModules.unit _ ⟶ P m) g
  have hF : F.map (d m) = F.map 0 := h0.trans (F.map_zero _ _).symm
  rw [hg] at k1 k0
  rw [← k1, hF, k0, zero_comp]

/-- `d(x|_{q⁻¹U})` as a section of `q_*Ω_{T/S}`. -/
private noncomputable def dSection {S T : Scheme.{u}} (q : T ⟶ S) (x : Γ(T, q ⁻¹ᵁ ⊤)) :
    q.pushforwardDifferentials.sections :=
  PresheafOfModules.sectionsMk (fun U => CommRingCat.KaehlerDifferential.d (f := q.c.app U)
    (T.presheaf.map (homOfLE le_top : q ⁻¹ᵁ U.unop ⟶ q ⁻¹ᵁ ⊤).op x)) fun U V f => by
    change CommRingCat.KaehlerDifferential.map (q.c.naturality f) _ = _
    rw [CommRingCat.KaehlerDifferential.map_d]
    congr 1
    change (T.presheaf.map _ ≫ T.presheaf.map _) x = _
    rw [← Functor.map_comp]
    rfl
/-- `q_*O_T` with scalars along `q^*` is the sheaf `q_*O_T`. -/
private noncomputable def toPushforwardUnit {S T : Scheme.{u}} (q : T ⟶ S) :
    (PresheafOfModules.restrictScalars (Functor.whiskerRight q.c (forget₂ CommRingCat RingCat))).obj
      (_root_.PresheafOfModules.unit _) ⟶
    (PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).obj ((SheafOfModules.forget _).obj
      ((Modules.pushforward q).obj (SheafOfModules.unit T.ringCatSheaf))) := 𝟙 _
section Fst

variable {S T : Scheme.{u}} (q : T ⟶ S) (e : S ⟶ T) (he : e ≫ q = 𝟙 S)

/-- `x ↦ (x, x)`. -/
private noncomputable abbrev diagPt : T ⟶ pullback q q := pullback.lift (𝟙 T) (𝟙 T) rfl

/-- `x ↦ (x, e(q x))`. -/
private noncomputable abbrev basePt : T ⟶ pullback q q :=
  pullback.lift (𝟙 T) (q ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id])

/-- `u^* : (pr₁ ≫ q)_*O_{T ×_S T} → q_*O_T` for `u : T → T ×_S T` a section of `pr₁`. -/
private noncomputable abbrev secRing (s : T ⟶ pullback q q) (hs : s ≫ pullback.fst q q = 𝟙 T) :=
  s.pushforwardRingMap (pullback.fst q q ≫ q) q (by rw [← Category.assoc, hs, Category.id_comp])

/-- `(x, x) ↦ x`. -/
private theorem diagPt_fst : diagPt q ≫ pullback.fst q q = 𝟙 T := pullback.lift_fst _ _ _

/-- `(x, e(q x)) ↦ x`. -/
private theorem basePt_fst : basePt q e he ≫ pullback.fst q q = 𝟙 T := pullback.lift_fst _ _ _

/-- The derivation `b ↦ u^* b − v^* b` of `(pr₁ ≫ q)_*O_{T ×_S T}` relative to `q_*O_T`, valued in
`q_*O_T` (scalars along `u^*`), for `u = (𝟙, 𝟙)`, `v = (𝟙, q ≫ e)`. -/
private noncomputable def fstSectionDerivation
    (hK : ∀ (V : T.Opens) (h : V ≤ (q ≫ e) ⁻¹ᵁ V) (y z : Γ(T, V)),
      (q ≫ e).appLE V V h y = 0 → (q ≫ e).appLE V V h z = 0 → y * z = 0) :
    ((PresheafOfModules.restrictScalars (Functor.whiskerRight (secRing q (diagPt q) (diagPt_fst q))
      (forget₂ CommRingCat RingCat))).obj (_root_.PresheafOfModules.unit _)).Derivation'
        q.fstRingMap where
  d {X} := ((secRing q (diagPt q) (diagPt_fst q)).app X).hom.toAddMonoidHom -
    ((secRing q (basePt q e he) (basePt_fst q e he)).app X).hom.toAddMonoidHom
  d_mul {X} a b := by
    have hc : (q ≫ e) ≫ diagPt q = (q ≫ e) ≫ basePt q e he := by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst]
      · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
        rw [← Category.assoc e, he, Category.id_comp]
    have hk : ∀ c, retractEndo q e he X.unop ((secRing q (diagPt q) (diagPt_fst q)).app X c -
        (secRing q (basePt q e he) (basePt_fst q e he)).app X c) = 0 := fun c => by
      rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
      change ((diagPt q).appLE _ _ _ ≫ (q ≫ e).appLE _ _ _) c -
        ((basePt q e he).appLE _ _ _ ≫ (q ≫ e).appLE _ _ _) c = 0
      rw [Hom.appLE_comp_appLE, Hom.appLE_comp_appLE, appLE_congr_hom hc, sub_self]
    have key := hK _ (le_preimage_retract he X.unop) _ _ (hk a) (hk b)
    change (secRing q (diagPt q) (diagPt_fst q)).app X (a * b) -
        (secRing q (basePt q e he) (basePt_fst q e he)).app X (a * b) =
      (secRing q (diagPt q) (diagPt_fst q)).app X a *
        ((secRing q (diagPt q) (diagPt_fst q)).app X b -
          (secRing q (basePt q e he) (basePt_fst q e he)).app X b) +
      (secRing q (diagPt q) (diagPt_fst q)).app X b *
        ((secRing q (diagPt q) (diagPt_fst q)).app X a -
          (secRing q (basePt q e he) (basePt_fst q e he)).app X a)
    rw [map_mul, map_mul]
    linear_combination (-1 : Γ(T, q ⁻¹ᵁ X.unop)) * key
  d_map {X Y} f x := by
    have hu := congrArg (fun g => g.hom x) ((secRing q (diagPt q) (diagPt_fst q)).naturality f)
    have hv := congrArg (fun g => g.hom x)
      ((secRing q (basePt q e he) (basePt_fst q e he)).naturality f)
    change (secRing q (diagPt q) (diagPt_fst q)).app Y _ -
        (secRing q (basePt q e he) (basePt_fst q e he)).app Y _ =
      T.presheaf.map _ ((secRing q (diagPt q) (diagPt_fst q)).app X x -
        (secRing q (basePt q e he) (basePt_fst q e he)).app X x)
    rw [map_sub]
    exact congrArg₂ (· - ·) hu hv
  d_app {X} a := by
    change (secRing q (diagPt q) (diagPt_fst q)).app X (q.fstRingMap.app X a) -
      (secRing q (basePt q e he) (basePt_fst q e he)).app X (q.fstRingMap.app X a) = 0
    rw [sub_eq_zero, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    change ((pullback.fst q q).appLE _ _ _ ≫ (diagPt q).appLE _ _ _) a =
      ((pullback.fst q q).appLE _ _ _ ≫ (basePt q e he).appLE _ _ _) a
    rw [Hom.appLE_comp_appLE, Hom.appLE_comp_appLE, appLE_congr_hom (diagPt_fst q),
      appLE_congr_hom (basePt_fst q e he)]

/-- `q_*O_T` with scalars along `u^* ∘ (pr₁ ≫ q)^*`. -/
private noncomputable abbrev fstSource :=
  (PresheafOfModules.restrictScalars (Functor.whiskerRight (pullback.fst q q ≫ q).c
    (forget₂ CommRingCat RingCat))).obj ((PresheafOfModules.restrictScalars
      (Functor.whiskerRight (secRing q (diagPt q) (diagPt_fst q))
        (forget₂ CommRingCat RingCat))).obj (_root_.PresheafOfModules.unit _))

/-- `q_*O_T` as a sheaf of `O_S`-modules. -/
private noncomputable abbrev fstTarget :
    _root_.PresheafOfModules.{u} (S.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj :
    (S.presheaf ⋙ forget₂ CommRingCat RingCat) ⟶ S.ringCatSheaf.obj)).obj
      ((SheafOfModules.forget _).obj
        ((Modules.pushforward q).obj (SheafOfModules.unit T.ringCatSheaf)))

/-- The identity of `q_*O_T`, from scalars along `u^* ∘ (pr₁ ≫ q)^*` to scalars along `q^*`. -/
private noncomputable def toPushforwardUnitFst : fstSource q ⟶ fstTarget q where
  app X := ModuleCat.ofHom (X := (fstSource q).obj X) (Y := (fstTarget q).obj X)
    { toFun := fun m => (m : Γ(T, q ⁻¹ᵁ X.unop))
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => by
        obtain ⟨m, rfl⟩ : ∃ m' : Γ(T, q ⁻¹ᵁ X.unop), m' = m := ⟨m, rfl⟩
        change (show Γ(T, q ⁻¹ᵁ X.unop) from (secRing q (diagPt q) (diagPt_fst q)).app X
          ((pullback.fst q q ≫ q).app X.unop a)) * m = q.app X.unop a * m
        congr 1
        rw [← CommRingCat.comp_apply, Hom.app_eq_appLE, Hom.app_eq_appLE]
        change ((pullback.fst q q ≫ q).appLE _ _ _ ≫ (diagPt q).appLE _ _ _) a = _
        rw [Hom.appLE_comp_appLE, appLE_congr_hom (show diagPt q ≫ pullback.fst q q ≫ q = q by
          rw [← Category.assoc, diagPt_fst, Category.id_comp])] }
  naturality {_ _} _ := rfl

end Fst

/-- `𝟙^*` is the identity. -/
private theorem id_appLE_apply {T : Scheme.{u}} (V : T.Opens) (h : V ≤ (𝟙 T) ⁻¹ᵁ V) (x : Γ(T, V)) :
    (𝟙 T : T ⟶ T).appLE V V h x = x := by
  rw [show (𝟙 T : T ⟶ T).appLE V V h = (𝟙 T : T ⟶ T).app V from Hom.appLE_eq_app _, Hom.id_app]
  rfl

/-- Every open lies in the preimage of `⊤`. -/
private theorem le_preimage_top {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (W : X.Opens) :
    W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ ⊤) := fun _ _ => trivial

/-- `d(y|_{q⁻¹U})` as a section of `q_*Ω_{(T ×_S T)/T}`. -/
private noncomputable def dSectionFst {S T : Scheme.{u}} (q : T ⟶ S)
    (y : Γ(pullback q q, (pullback.fst q q ≫ q) ⁻¹ᵁ ⊤)) :
    q.pushforwardFstDifferentials.sections :=
  PresheafOfModules.sectionsMk (fun U => CommRingCat.KaehlerDifferential.d
    (f := q.fstRingMap.app U) ((pullback q q).presheaf.map (homOfLE le_top :
      (pullback.fst q q ≫ q) ⁻¹ᵁ U.unop ⟶ (pullback.fst q q ≫ q) ⁻¹ᵁ ⊤).op y)) fun U V f => by
    change CommRingCat.KaehlerDifferential.map (q.fstRingMap.naturality f) _ = _
    rw [CommRingCat.KaehlerDifferential.map_d]
    congr 1
    change ((pullback q q).presheaf.map _ ≫ (pullback q q).presheaf.map _) y = _
    rw [← Functor.map_comp]
    rfl

namespace GaModel

noncomputable section

variable (k : Type) [Field k]

/-- The base `S = Spec k`. -/
private abbrev base : Scheme.{0} := Spec (CommRingCat.of k)

/-- The formal line over `Spec k`: `U ↦ {f ∈ Γ(U, O_U) | f nilpotent}`. -/
private def formalLine : (Over (base k))ᵒᵖ ⥤ Type where
  obj U := {f : Γ(U.unop.left, ⊤) // IsNilpotent f}
  map g := TypeCat.ofHom fun f => ⟨g.unop.left.appTop.hom f.1, f.2.map _⟩
  map_id U := by
    ext f
    simp only [unop_id, Over.id_left, Hom.id_app, CommRingCat.hom_id, RingHom.id_apply,
        Subtype.coe_eta, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, id_apply]
  map_comp f g := by
    ext a
    simp only [unop_comp, Over.comp_left, Hom.comp_app, TopologicalSpace.Opens.map_top,
        TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, comp_apply]
    rfl

/-- The zero section `e = 0` of the formal line. -/
private def zeroSection : yoneda.obj (Over.mk (𝟙 (base k))) ⟶ formalLine k where
  app _ := TypeCat.ofHom fun _ => ⟨0, IsNilpotent.zero⟩
  naturality _ _ _ := by
    ext
    simp only [formalLine, yoneda_obj_obj, yoneda_obj_map, TypeCat.Fun.toFun_apply, comp_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, map_zero]

/-- A section of an ideal sheaf's subscheme vanishes iff it lies in the ideal on every affine. -/
private theorem subschemeι_app_eq_zero_iff {Y : Scheme.{0}} (A : Y.IdealSheafData) (U : Y.Opens)
    (x : Γ(Y, U)) : A.subschemeι.app U x = 0 ↔ ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
      Y.presheaf.map (homOfLE h).op x ∈ A.ideal V := by
  have e : ∀ {V : Y.Opens} (h : V ≤ U), A.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
      A.subscheme.presheaf.map (homOfLE (A.subschemeι.preimage_mono h)).op
        (A.subschemeι.app U x) := fun h => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  refine ⟨fun hx V h => by rw [← A.ker_subschemeι_app V, RingHom.mem_ker, e, hx, map_zero],
    fun hx => TopCat.Presheaf.section_ext A.subscheme.sheaf _ _ _ fun z hz => ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
  replace hVU : V ≤ U := hVU
  have h0 : A.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
    rw [← RingHom.mem_ker, A.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
  rw [e] at h0
  change A.subscheme.presheaf.germ _ z hz _ = A.subscheme.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (A.subschemeι.preimage_mono hVU)) z hzV, h0]
  simp only [map_zero]

/-- A global function vanishing on every affine open vanishes. -/
private theorem eq_zero_of_forall_affine {X : Scheme.{0}} (x : Γ(X, ⊤))
    (h : ∀ V : X.affineOpens, X.presheaf.map (homOfLE le_top : (V : X.Opens) ⟶ ⊤).op x = 0) :
    x = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun z hz => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  change X.presheaf.germ _ z hz _ = X.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) z hzV, h ⟨V, hV⟩]
  simp only [map_zero]

/-- The structure presheaf `U ↦ Γ(U, O_U)` is separated for the fpqc topology over `X`. -/
private theorem eq_zero_of_mem_fpqc {X : Scheme.{0}} {U : Over X} {R : Sieve U}
    (hR : R ∈ (Scheme.fpqcTopology.over X) U) (c : Γ(U.left, ⊤))
    (h : ∀ ⦃V : Over X⦄ (f : V ⟶ U), R f → f.left.appTop.hom c = 0) : c = 0 := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  let B := CommRingCat.of (Polynomial ℤ)
  let φ : Γ(U.left, ⊤) → (B ⟶ Γ(U.left, ⊤)) := fun x =>
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)
  let t : Γ(U.left, ⊤) → (U.left ⟶ Spec B) := fun x =>
    ΓSpec.adjunction.homEquiv U.left (op B) (φ x).op
  have ht : ∀ x, (Scheme.ΓSpecIso B).inv ≫ (t x).appTop = φ x := fun x =>
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (φ x)
  have key : t c = t 0 := by
    refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj (Spec B))) _ hR).isSeparatedFor.ext ?_
    intro Z g hg
    rw [Sieve.overEquiv_iff] at hg
    have hc : g.appTop.hom c = 0 := h _ hg
    change g ≫ t c = g ≫ t 0
    apply ext_to_Spec
    change (Scheme.ΓSpecIso B).inv ≫ (g ≫ t c).appTop = (Scheme.ΓSpecIso B).inv ≫ (g ≫ t 0).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc, ht, ht]
    ext1
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, eq_intCast, map_intCast, φ]
    · simp only [CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
        Polynomial.coe_eval₂RingHom, Function.comp_apply, Polynomial.eval₂_X, hc, map_zero, φ]
  have := congrArg (fun s => ((Scheme.ΓSpecIso B).inv ≫ s.appTop).hom Polynomial.X) key
  simp only [ht, φ, CommRingCat.hom_ofHom] at this
  exact (Polynomial.eval₂_X _ c).symm.trans (this.trans (Polynomial.eval₂_X _ 0))

variable {k}

/-- In one variable, `(x₁, …, x_t) = (x)`. -/
private theorem span_range_X_eq (R : Type) [CommRing R] :
    Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin 1))) =
      Ideal.span {MvPolynomial.X 0} := by
  rw [Set.range_unique]
  rfl

variable (k)

/-- `k[x]/(x)^{n+1}`, the coordinate ring of `Xₙ`. -/
private abbrev truncRing (n : ℕ) : Type :=
  MvPolynomial (Fin 1) k ⧸ Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ^ (n + 1)

/-- `k → k[x]/(x)^{n+1}`. -/
private def truncAlg (n : ℕ) : CommRingCat.of k ⟶ CommRingCat.of (truncRing k n) :=
  CommRingCat.ofHom (algebraMap k _)

/-- `Xₙ = Spec k[x]/(x)^{n+1}` over `Spec k`. -/
private abbrev truncScheme (n : ℕ) : Over (base k) := Over.mk (Spec.map (truncAlg k n))

/-- The coordinate `x ∈ k[x]/(x)^{n+1}`. -/
private def xbar (n : ℕ) : truncRing k n := Ideal.Quotient.mk _ (MvPolynomial.X 0)

private theorem span_X_le_ker :
    Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ≤
      RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 1)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.constantCoeff_X]

/-- The augmentation `x ↦ 0`. -/
private def aug (n : ℕ) : truncRing k n →+* k :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff fun _ ha =>
    RingHom.mem_ker.mp (span_X_le_ker k (Ideal.pow_le_self n.succ_ne_zero ha))

private theorem xbar_pow (n : ℕ) : xbar k n ^ (n + 1) = 0 := by
  rw [xbar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) _

private theorem aug_algebraMap (n : ℕ) (c : k) : aug k n (algebraMap k _ c) = c := by
  change aug k n (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
  rw [aug, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_C]

private theorem aug_xbar (n : ℕ) : aug k n (xbar k n) = 0 := by
  rw [aug, xbar, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_X]

/-- The zero section `S → Xₙ`, `x ↦ 0`. -/
private def zeroPt (n : ℕ) : Over.mk (𝟙 (base k)) ⟶ truncScheme k n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aug k n))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact aug_algebraMap k n c)

variable {k}

/-- The point of `Xₙ` given by `g : U → Xₙ`: the pullback of `x`. -/
private def ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) : Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv ≫ g.left.appTop).hom (xbar k n)

private theorem ptOf_pow {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    ptOf g ^ (n + 1) = 0 := by
  rw [ptOf, ← map_pow, xbar_pow, map_zero]

/-- `k → Γ(U, O_U)` for `U` over `Spec k`. -/
private def structHom (U : Over (base k)) : k →+* Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop).hom

/-- `k[x]/(x)^{n+1} → Γ(U, O_U)`, `x ↦ b`, for `b^{n+1} = 0`. -/
private def evalHom {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    truncRing k n →+* Γ(U.left, ⊤) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (structHom U) fun _ => b) fun p hp => by
    rw [span_range_X_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp only [Fin.isValue, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hb, zero_mul]

private theorem truncAlg_comp_appTop {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    truncAlg k n ≫ (Scheme.ΓSpecIso _).inv ≫ g.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
  congr 2
  exact Over.w g

/-- The morphism `U → Xₙ` with `x ↦ b`. -/
private def homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    U ⟶ truncScheme k n :=
  Over.homMk (ΓSpec.adjunction.homEquiv U.left (op (CommRingCat.of (truncRing k n)))
    (CommRingCat.ofHom (evalHom U b hb)).op) (by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso _).inv ≫ (_ ≫ Spec.map (truncAlg k n)).appTop =
      (Scheme.ΓSpecIso _).inv ≫ U.hom.appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
    ext c
    change evalHom U b hb (Ideal.Quotient.mk _ (MvPolynomial.C c)) = structHom U c
    simp only [evalHom, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C])

private theorem appTop_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤))
    (hb : b ^ (n + 1) = 0) :
    (Scheme.ΓSpecIso _).inv ≫ (homOfPt U b hb).left.appTop = CommRingCat.ofHom (evalHom U b hb) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

private theorem ptOf_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    ptOf (homOfPt U b hb) = b := by
  rw [ptOf, appTop_homOfPt]
  simp only [evalHom, ConcreteCategory.hom_ofHom, xbar, Fin.isValue, Ideal.Quotient.lift_mk,
      MvPolynomial.eval₂Hom_X']

private theorem homOfPt_ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    homOfPt U (ptOf g) (ptOf_pow g) = g := by
  ext1
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ (homOfPt U (ptOf g) (ptOf_pow g)).left.appTop =
    (Scheme.ΓSpecIso _).inv ≫ g.left.appTop
  rw [appTop_homOfPt]
  ext1
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
  · have := congrArg (fun φ => φ.hom c) (truncAlg_comp_appTop g)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, CommRingCat.hom_ofHom, evalHom, Ideal.Quotient.lift_mk,
      MvPolynomial.eval₂Hom_C, structHom, CommRingCat.hom_comp]
    rw [← this]
    rfl
  · fin_cases i
    simp only [evalHom, ptOf, Over.mk_left, CommRingCat.hom_comp, xbar, Fin.isValue,
        RingHom.coe_comp, Function.comp_apply, ConcreteCategory.hom_ofHom, Fin.zero_eta,
        Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

private theorem ptOf_zeroPt (n : ℕ) : ptOf (zeroPt k n) = 0 := by
  rw [ptOf]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (aug k n))).appTop).hom _ = 0
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, aug_xbar, map_zero]

variable (k) in
/-- `Γ(S, ⊤)[x]/(x)^{n+1} ≃ k[x]/(x)^{n+1}`, through `Γ(Spec k, ⊤) ≅ k`. -/
private def coeffEquiv (n : ℕ) :
    (MvPolynomial (Fin 1) Γ(base k, ⊤) ⧸ Ideal.span (Set.range (MvPolynomial.X
      (R := Γ(base k, ⊤)) (σ := Fin 1))) ^ (n + 1)) ≃+* truncRing k n :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin 1)
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv) (by
    rw [span_range_X_eq, span_range_X_eq, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    simp only [Fin.isValue, RingHom.coe_coe, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X])

private theorem hasLocalCoordinates_truncScheme (n : ℕ) :
    (zeroPt k n).left.HasLocalCoordinates (truncScheme k n).hom n := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top (base k)⟩, trivial, 1,
    (coeffEquiv k n).toCommRingCatIso ≪≫ (Scheme.ΓSpecIso _).symm, fun _ _ => trivial, ?_, ?_⟩
  · ext c
    have h1 : ∀ c : Γ(base k, ⊤), coeffEquiv k n (algebraMap Γ(base k, ⊤) _ c) =
        algebraMap k _ ((Scheme.ΓSpecIso (CommRingCat.of k)).hom c) := fun c => by
      change coeffEquiv k n (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
        Ideal.Quotient.mk _ (MvPolynomial.C _)
      rw [coeffEquiv, Ideal.quotientEquiv_mk, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rfl
    have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom c))
      (Scheme.ΓSpecIso_inv_naturality (truncAlg k n))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply] at this
    change (Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv.hom
      (coeffEquiv k n (algebraMap Γ(base k, ⊤) _ c)) = _
    rw [h1]
    exact this
  · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    erw [Scheme.Hom.appLE_eq_app]
    have h2 : aug k n (coeffEquiv k n (Ideal.Quotient.mk _ p)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom (MvPolynomial.constantCoeff p) := by
      rw [coeffEquiv, Ideal.quotientEquiv_mk, MvPolynomial.mapEquiv_apply, aug,
        Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_map]
      rfl
    have := congrArg (fun φ => φ.hom (coeffEquiv k n (Ideal.Quotient.mk _ p)))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (aug k n)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, h2,
      Iso.hom_inv_id_apply] at this
    exact this.symm

section Conormal

variable {X : Scheme.{0}}

variable (X) in
/-- `O_X` as an object of `X.Modules`. -/
private abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Multiplication by a global function `r`, an endomorphism of `O_X`. -/
private def mulSection (r : Γ(X, ⊤)) : unitMod X ⟶ unitMod X :=
  (SheafOfModules.unitHomEquiv _).symm
    ⟨fun U => (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r : Γ(X, U.unop)), fun {U V} f => by
      change X.presheaf.map f (X.presheaf.map _ r) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl⟩

private theorem mulSection_app (r : Γ(X, ⊤)) (U : X.Opensᵒᵖ) (y : Γ(X, U.unop)) :
    (mulSection r).val.app U y = y * X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r := by
  have h1 := SheafOfModules.unitHomEquiv_apply_coe _ (mulSection r) U
  erw [mulSection, Equiv.apply_symm_apply] at h1
  have h2 := ((mulSection r).val.app U).hom.map_smul y (1 : Γ(X, U.unop))
  refine (congrArg _ (mul_one y).symm).trans (h2.trans ?_)
  erw [← h1]
  rfl

private theorem res_top_top (r : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op r = r := by
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply]

/-- Maps out of `O_X` agree when they agree on `1 ∈ Γ(X, O_X)`. -/
private theorem unit_hom_ext {M : X.Modules} {f g : unitMod X ⟶ M}
    (h : f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
      g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  ext U
  rw [← (M.unitHomEquiv f).property (homOfLE le_top).op,
    ← (M.unitHomEquiv g).property (homOfLE le_top).op]
  exact congrArg _ h

/-- `r` acts by `0` on `f_* M` when `f^♯ r = 0`. -/
private theorem mulSection_comp_eq_zero {Y : Scheme.{0}} (f : Y ⟶ X) (r : Γ(X, ⊤))
    (hr : f.appTop r = 0) {M : Y.Modules}
    (g : unitMod X ⟶ (Scheme.Modules.pushforward f).obj M) :
    mulSection r ≫ g = 0 := by
  apply unit_hom_ext
  change g.val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, one_mul, res_top_top]
  have h2 := (g.val.app (op ⊤)).hom.map_smul r (1 : Γ(X, ⊤))
  refine (congrArg _ (mul_one r).symm).trans (h2.trans ?_)
  have hr' : f.app ⊤ r = 0 := hr
  change f.app ⊤ r • _ = (0 : Γ(M, f ⁻¹ᵁ ⊤))
  rw [hr']
  exact zero_smul _ _

private theorem mulSection_comp_mulSection (r s : Γ(X, ⊤)) (h : s * r = 0) :
    mulSection r ≫ mulSection s = 0 := by
  apply unit_hom_ext
  change (mulSection s).val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, mulSection_app, res_top_top, res_top_top, one_mul, mul_comm, h]
  rfl

end Conormal

variable (k)

/-- `T = X₁ = Spec k[x]/(x²)`. -/
private abbrev T1 : Scheme.{0} := (truncScheme k 1).left

/-- The zero section `i : S → X₁`. -/
private abbrev i1 : base k ⟶ T1 k := (zeroPt k 1).left

/-- `ε = x ∈ Γ(X₁, O)`. -/
private def eps : Γ(T1 k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).inv (xbar k 1)

private theorem i1_appTop_eps : (i1 k).appTop (eps k) = 0 := ptOf_zeroPt 1

private theorem eps_mul_eps : eps k * eps k = 0 := by
  rw [eps, ← map_mul, ← pow_two, xbar_pow, map_zero]

private instance : QuasiCompact (i1 k) :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (aug k 1))))

private theorem subschemeι_appTop_eps : (i1 k).ker.subschemeι.app ⊤ (eps k) = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [i1_appTop_eps k]
  exact map_zero _

/-- `O_{X₁} → ℐ`, `1 ↦ ε`. -/
private def idealπ : unitMod (T1 k) ⟶ (i1 k).ker.idealModule :=
  kernel.lift _ (mulSection (eps k)) (mulSection_comp_eq_zero (i1 k).ker.subschemeι _
    (subschemeι_appTop_eps k) _)

/-- `ℐ ⊆ O_{X₁}`. -/
private abbrev idealι : (i1 k).ker.idealModule ⟶ unitMod (T1 k) := kernel.ι _

private instance mono_idealι : Mono (idealι k) := inferInstanceAs (Mono (kernel.ι
  (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom)))

private theorem idealπ_ι : idealπ k ≫ idealι k = mulSection (eps k) := kernel.lift_ι _ _ _

private theorem mulSection_comp_idealπ : mulSection (eps k) ≫ idealπ k = 0 := by
  rw [← cancel_mono (idealι k), Category.assoc, idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ (eps_mul_eps k)

private theorem exists_eq_xbar_mul {n : ℕ} (a : truncRing k n) (ha : aug k n a = 0) :
    ∃ c, a = xbar k n * c := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [aug, Ideal.Quotient.lift_mk] at ha
  have hq : q ∈ Ideal.span {MvPolynomial.X (R := k) (0 : Fin 1)} := by
    rw [← span_range_X_eq, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra h
    push Not at h
    have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
    rw [hm0, MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
    exact hm ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨Ideal.Quotient.mk _ c, by rw [xbar, ← map_mul, mul_comm]⟩

private theorem aug_eq_zero_of_xbar_mul (a : truncRing k 1) (h : xbar k 1 * a = 0) :
    aug k 1 a = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [xbar, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, span_range_X_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_two] at h
  obtain ⟨c, rfl⟩ := (mul_dvd_mul_iff_left (MvPolynomial.X_ne_zero (R := k) (0 : Fin 1))).mp h
  rw [aug, Ideal.Quotient.lift_mk, map_mul, MvPolynomial.constantCoeff_X, zero_mul]

private instance : Subsingleton (PrimeSpectrum (truncRing k 1)) := by
  have key : ∀ P : PrimeSpectrum (truncRing k 1), P.asIdeal = RingHom.ker (aug k 1) := by
    intro P
    have hmax : (RingHom.ker (aug k 1)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, aug_algebraMap k 1 c⟩
    have hx : xbar k 1 ∈ P.asIdeal :=
      P.isPrime.mem_of_pow_mem 2 (by rw [xbar_pow]; exact P.asIdeal.zero_mem)
    refine (hmax.eq_of_le P.isPrime.ne_top fun a ha => ?_).symm
    obtain ⟨c, rfl⟩ := exists_eq_xbar_mul k a ha
    exact P.asIdeal.mul_mem_right _ hx
  exact ⟨fun P Q => PrimeSpectrum.ext ((key P).trans (key Q).symm)⟩

private instance : Subsingleton (T1 k) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (truncRing k 1)))

private theorem opens_cases (W : (T1 k).Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set (T1 k)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

private theorem app_top_eq_zero_of_subschemeι (x : Γ(T1 k, ⊤))
    (h : (i1 k).ker.subschemeι.app ⊤ x = 0) : (i1 k).app ⊤ x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  convert this using 2
  exact (res_top_top x).symm

private theorem aug_hom_eq (x : Γ(T1 k, ⊤)) :
    aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom x) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((i1 k).appTop x) := by
  have := congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (aug k 1)))
  exact this.symm

private theorem epi_idealπ : Epi (idealπ k) := by
  have hsurj : ∀ W : (T1 k).Opensᵒᵖ, Function.Surjective
      (((SheafOfModules.forget _).map (idealπ k)).app W) := by
    intro W y
    have : Mono ((SheafOfModules.forget (T1 k).ringCatSheaf).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom))) :=
      inferInstance
    have hinj := PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map (kernel.ι
      (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom))) W
    induction W using Opposite.rec with | op W => ?_
    rcases opens_cases k W with rfl | rfl
    · exact ⟨0, hinj (Subsingleton.elim (α := Γ(T1 k, ⊥)) _ _)⟩
    · let x : Γ(T1 k, ⊤) := (idealι k).val.app (op ⊤) y
      have hx0 : (i1 k).ker.subschemeι.app ⊤ x = 0 := congrArg (fun g => g.val.app (op ⊤) y)
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
          (i1 k).ker.subschemeι.toRingCatSheafHom))
      have ha : aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom x) = 0 := by
        rw [aug_hom_eq]
        erw [app_top_eq_zero_of_subschemeι k x hx0]
        exact map_zero _
      obtain ⟨c, hc⟩ := exists_eq_xbar_mul k _ ha
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).inv c, hinj ?_⟩
      change (idealπ k ≫ idealι k).val.app (op ⊤) _ = x
      rw [idealπ_ι, mulSection_app]
      erw [res_top_top]
      rw [eps, ← map_mul, mul_comm, ← hc]
      exact (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom_inv_id_apply x
  have : Epi ((SheafOfModules.forget _).map (idealπ k)) :=
    PresheafOfModules.epi_of_surjective hsurj
  exact (SheafOfModules.forget _).epi_of_epi_map this

private theorem kernel_comp_eq_zero {Z : (T1 k).Modules} (g : unitMod (T1 k) ⟶ Z)
    (hg : mulSection (eps k) ≫ g = 0) : kernel.ι (idealπ k) ≫ g = 0 := by
  apply SheafOfModules.hom_ext
  ext W z
  let c := (kernel.ι (idealπ k)).val.app W z
  have hc0 : (idealπ k).val.app W c = 0 := congrArg (fun h => h.val.app W z)
    (kernel.condition (idealπ k))
  have hc1 : (show Γ(T1 k, W.unop) from c) *
      (T1 k).presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op (eps k) = 0 := by
    refine (mulSection_app (eps k) W c).symm.trans ?_
    refine (congrArg (fun h => h.val.app W c) (idealπ_ι k)).symm.trans ?_
    change (idealι k).val.app W ((idealπ k).val.app W c) = 0
    erw [hc0]
    exact map_zero _
  change g.val.app W c = 0
  induction W using Opposite.rec with | op W => ?_
  rcases opens_cases k W with rfl | rfl
  · rw [Subsingleton.elim (α := Γ(T1 k, ⊥)) c 0]
    exact map_zero _
  · erw [res_top_top] at hc1
    let c' : Γ(T1 k, ⊤) := c
    change g.val.app (op ⊤) c' = 0
    change c' * eps k = 0 at hc1
    let e := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
    have ha : aug k 1 (e.hom c') = 0 := by
      refine aug_eq_zero_of_xbar_mul k _ ?_
      have : e.hom (c' * eps k) = 0 := by rw [hc1, map_zero]
      rw [map_mul, eps, e.inv_hom_id_apply, mul_comm] at this
      exact this
    obtain ⟨d, hd⟩ := exists_eq_xbar_mul k _ ha
    have hcd : c' = (mulSection (eps k)).val.app (op ⊤) (e.inv d) := by
      rw [mulSection_app]
      erw [res_top_top]
      rw [eps, ← map_mul, mul_comm, ← hd]
      exact (e.hom_inv_id_apply c').symm
    rw [hcd]
    change (mulSection (eps k) ≫ g).val.app (op ⊤) _ = 0
    rw [hg]
    rfl

/-- `ℐ = coker(ε : O_{X₁} → O_{X₁})`. -/
private def idealIsColimit : IsColimit (CokernelCofork.ofπ (idealπ k) (mulSection_comp_idealπ k)) :=
  haveI := epi_idealπ k
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc (idealπ k) g (kernel_comp_eq_zero k g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi (idealπ k), hm, Abelian.comp_epiDesc])

private theorem pullback_map_mulSection :
    (Scheme.Modules.pullback (i1 k)).map (mulSection (eps k)) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero (i1 k) _ (i1_appTop_eps k) _

/-- `i^* O_{X₁} ≅ ω_e = i^* ℐ`: the pullback of the cokernel presentation, whose first map
`i^* ε` vanishes. -/
private def conormalIso :
    (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ≅ (i1 k).conormalSheaf :=
  @asIso _ _ _ _ ((Scheme.Modules.pullback (i1 k)).map (idealπ k))
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ (idealIsColimit k) (Scheme.Modules.pullback (i1 k)))
      (pullback_map_mulSection k))

private instance : (TopologicalSpace.Opens.map (i1 k).base).Final := by
  have ho : IsOpenMap (i1 k).base := fun U _ => by
    rcases ((i1 k).base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

/-- `i^* O_{X₁} → O_S`, adjoint to `O_{X₁} → i_* O_S`. -/
private def pullbackUnitToUnit :
    (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ⟶ unitMod (base k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit (i1 k).toRingCatSheafHom)

private theorem isIso_pullbackUnitToUnit : IsIso (pullbackUnitToUnit k) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).bijective.of_comp_iff']
  refine ((SheafOfModules.unitHomEquiv
    ((Scheme.Modules.pushforward (i1 k)).obj M)).bijective.of_comp_iff' _).mp ?_
  have key : (SheafOfModules.unitHomEquiv ((Scheme.Modules.pushforward (i1 k)).obj M)) ∘
      ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _) ∘
        (fun x => pullbackUnitToUnit k ≫ x) =
      (SheafOfModules.pushforwardSections (i1 k).toRingCatSheafHom) ∘
        (SheafOfModules.unitHomEquiv M) := by
    funext f
    refine Eq.trans ?_
      (SheafOfModules.pushforwardSections_unitHomEquiv (i1 k).toRingCatSheafHom f).symm
    refine congrArg (SheafOfModules.unitHomEquiv _) (((Scheme.Modules.pullbackPushforwardAdjunction
      (i1 k)).homEquiv_naturality_right _ _).trans ?_)
    exact congrArg (fun g => g ≫ (Scheme.Modules.pushforward (i1 k)).map f)
      (Equiv.apply_symm_apply _ _)
  have hb := (SheafOfModules.bijective_pushforwardSections (i1 k).toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv M).bijective
  rw [← key] at hb
  exact hb

private theorem conormal_locallyFree : SheafOfModules.IsLocallyFree (i1 k).conormalSheaf ∧
    SheafOfModules.IsFiniteType (i1 k).conormalSheaf :=
  isLocallyFree_and_isFiniteType_of_iso_free' (R := (base k).ringCatSheaf) PUnit
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit k) (isIso_pullbackUnitToUnit k)).symm ≪≫
        conormalIso k)

/-- The augmentation `k[x]/(x)^{n+1} → k` is surjective. -/
private theorem aug_surjective (n : ℕ) : Function.Surjective (aug k n) :=
  fun c => ⟨algebraMap k _ c, aug_algebraMap k n c⟩

/-- `e : Spec k → Spec k[x]/(x)²` is a closed immersion. -/
private instance isClosedImmersion_i1 : IsClosedImmersion (i1 k) :=
  IsClosedImmersion.spec_of_surjective _ (aug_surjective k 1)

/-- A sheaf of modules isomorphic to the free module on `I ≃ Fin r` has local generators, free
on `I ≃ Fin r`. -/
private theorem exists_localGenerators_of_iso_free {T : TopCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{0}}
    {M : SheafOfModules.{0} R} (I : Type) (r : ℕ) (hI : Nonempty (I ≃ Fin r))
    (e : SheafOfModules.free (R := R) I ≅ M) :
    ∃ q : SheafOfModules.LocalGeneratorsData.{0} M, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  let q0 := (SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData
  let q : M.LocalGeneratorsData :=
    { I := q0.I
      X := q0.X
      coversTop := q0.coversTop
      generators := fun x => (q0.generators x).ofEpi (e.hom.over (q0.X x)) }
  have h1 : q.IsLocallyFreeData := by
    constructor
    intro x
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q0) x
    have := Functor.map_isIso (SheafOfModules.overFunctor R (q0.X x)) e.hom
    exact isIso_ofEpi_π' (q0.generators x) (e.hom.over (q0.X x))
  exact ⟨q, h1, fun _ => hI⟩

variable {k}

/-- The range of `e = 0` in the formal line is `{0}`. -/
private theorem mem_range_zeroSection {U : (Over (base k))ᵒᵖ} (a : (formalLine k).obj U) :
    a ∈ (Subfunctor.range (zeroSection k)).obj U ↔ a.1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ha
    exact ⟨Over.homMk U.unop.hom (by simp only [Over.mk_left, Over.mk_hom, Category.comp_id]),
      Subtype.ext ha.symm⟩

/-- Restriction in the formal line is `g^*`. -/
private theorem formalLine_map_coe {U V : (Over (base k))ᵒᵖ} (g : U ⟶ V)
    (a : (formalLine k).obj U) :
    ((formalLine k).map g a).1 = g.unop.left.appTop.hom a.1 := rfl

/-- `Xₙ = Inf^n_S(X)` of the formal line is `{f | f^{n+1} = 0}`. -/
private theorem mem_infinitesimalNeighborhood_iff (n : ℕ) {U : (Over (base k))ᵒᵖ}
    (a : (formalLine k).obj U) :
    a ∈ ((Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).obj U ↔
      a.1 ^ (n + 1) = 0 := by
  constructor
  · intro ha
    simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
    obtain ⟨U', a', hcov, g, rfl⟩ := ha
    suffices h : a'.1 ^ (n + 1) = 0 by
      rw [formalLine_map_coe, ← map_pow, h, map_zero]
    refine eq_zero_of_mem_fpqc hcov _ ?_
    rintro V f ⟨W, h, f', ⟨J, hJ, hmem⟩, rfl⟩
    rw [mem_range_zeroSection, formalLine_map_coe] at hmem
    have hb : (f'.left.appTop.hom a'.1) ^ (n + 1) = 0 := by
      refine eq_zero_of_forall_affine _ fun V' => ?_
      have hV' := (subschemeι_app_eq_zero_iff J ⊤ _).mp hmem V' le_top
      have hm : W.left.presheaf.map (homOfLE le_top : (V' : W.left.Opens) ⟶ ⊤).op
          ((f'.left.appTop.hom a'.1) ^ (n + 1)) ∈ (J ^ (n + 1)).ideal V' := by
        rw [map_pow, IdealSheafData.ideal_pow, Pi.pow_apply]
        exact Ideal.pow_mem_pow hV' _
      rw [hJ] at hm
      exact hm
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change h.left.appTop.hom (f'.left.appTop.hom (a'.1 ^ (n + 1))) = 0
    rw [map_pow f'.left.appTop.hom, hb, map_zero]
  · intro ha
    let J : U.unop.left.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {a.1})
    have hJ : J ^ (n + 1) = ⊥ := by
      ext V : 2
      rw [IdealSheafData.ideal_pow, Pi.pow_apply, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow,
        Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
      rfl
    refine (le_iSup₂_of_le U a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
      le_rfl) : Subfunctor.ofSection a ≤ _) U (Subfunctor.mem_ofSection_obj a)
    refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ U.unop)
    rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
    refine ⟨_, 𝟙 _, 𝟙 _, ⟨J, hJ, ?_⟩, Category.id_comp _⟩
    rw [mem_range_zeroSection, formalLine_map_coe]
    change J.subschemeι.app ⊤ ((𝟙 U.unop.left : U.unop.left ⟶ _).appTop.hom a.1) = 0
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, subschemeι_app_eq_zero_iff]
    intro V _
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

variable (k)

/-- `Xₙ = Inf^n_S(X)` of the formal line is represented by `Spec k[x]/(x)^{n+1}`. -/
private def truncRepresentableBy (n : ℕ) :
    ((Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (truncScheme k n) where
  homEquiv {U} :=
    { toFun g := ⟨⟨ptOf g, ⟨n + 1, ptOf_pow g⟩⟩,
        (mem_infinitesimalNeighborhood_iff n _).mpr (ptOf_pow g)⟩
      invFun a := homOfPt U a.1.1 ((mem_infinitesimalNeighborhood_iff n _).mp a.2)
      left_inv g := homOfPt_ptOf g
      right_inv a := Subtype.ext (Subtype.ext (ptOf_homOfPt _ _ _)) }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply Subtype.ext
    change ptOf (f ≫ g) = f.left.appTop.hom (ptOf g)
    simp only [ptOf, Over.mk_left, Over.comp_left, Hom.comp_app, TopologicalSpace.Opens.map_top,
      CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rfl

/-- The projection `q : X₁ → S`. -/
private abbrev πX : T1 k ⟶ base k := (truncScheme k 1).hom

/-- `e ≫ q = 𝟙`. -/
private theorem i1_πX : i1 k ≫ πX k = 𝟙 _ := Over.w (zeroPt k 1)

/-- `x ∈ Γ(Xₙ, ⊤)`. -/
private abbrev xg (n : ℕ) : Γ((truncScheme k n).left, (truncScheme k n).hom ⁻¹ᵁ ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv (xbar k n)

/-- `(q ≫ e)^*` on `Γ(X₁, ⊤)` is `a ↦ aug(a)` under `Γ(X₁) ≅ k[x]/(x)²`. -/
private theorem iso_sigma_top (y : Γ(T1 k, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom ((πX k ≫ i1 k).appTop y) =
      algebraMap k _ (aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom y)) := by
  rw [Hom.comp_appTop, CommRingCat.comp_apply, aug_hom_eq]
  exact congrArg (fun φ => φ.hom ((i1 k).appTop y)) (Scheme.ΓSpecIso_naturality (truncAlg k 1))

/-- On `X₁ = Spec k[x]/(x)²`, sections killed by `(q ≫ e)^*` multiply to zero. -/
private theorem mul_eq_zero_of_sigma (V : (T1 k).Opens) (h : V ≤ (πX k ≫ i1 k) ⁻¹ᵁ V)
    (y z : Γ(T1 k, V)) (hy : (πX k ≫ i1 k).appLE V V h y = 0)
    (hz : (πX k ≫ i1 k).appLE V V h z = 0) : y * z = 0 := by
  rcases opens_cases k V with rfl | rfl
  · exact Subsingleton.elim (α := Γ(T1 k, ⊥)) _ _
  · let ι := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
    have hker : ∀ w : Γ(T1 k, ⊤), (πX k ≫ i1 k).appLE ⊤ ⊤ h w = 0 → aug k 1 (ι.hom w) = 0 := by
      intro w hw
      erw [Hom.appLE_eq_app] at hw
      have := iso_sigma_top k w
      erw [hw] at this
      rw [map_zero] at this
      rw [← aug_algebraMap k 1 (aug k 1 (ι.hom w)), ← this, map_zero]
    obtain ⟨c, hc⟩ := exists_eq_xbar_mul k _ (hker y hy)
    obtain ⟨c', hc'⟩ := exists_eq_xbar_mul k _ (hker z hz)
    apply (ConcreteCategory.bijective_of_isIso ι.hom).1
    rw [map_mul, map_zero, hc, hc', mul_mul_mul_comm, ← pow_two, xbar_pow, zero_mul]

/-- `x ≠ 0` in `k[x]/(x)²`. -/
private theorem xbar_one_ne_zero : xbar k 1 ≠ 0 := fun h => one_ne_zero (α := k) (by
  have := aug_eq_zero_of_xbar_mul k 1 (by rw [h, zero_mul])
  rwa [map_one] at this)

/-- `jₙ^* x = x`. -/
private theorem jx (n : ℕ) :
    ((infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k)
      n).left.pushforwardRingMap
      _ _ (Over.w _)).app (op ⊤) (xg k (n + 1)) = xg k n := by
  change (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k) n).left.appLE
    ⊤ ⊤ le_rfl (xg k (n + 1)) = xg k n
  erw [Hom.appLE_eq_app]
  change ptOf (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k) n) = _
  change (((truncRepresentableBy k (n + 1)).homEquiv
    (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k) n)).1.1 : _) = _
  rw [infinitesimalInclusionOfSection]
  erw [Equiv.apply_symm_apply]
  change ptOf (𝟙 (truncScheme k n)) = _
  rw [ptOf, Over.id_left, Hom.id_appTop]
  rfl

/-- `dxₙ : O_S → q_*Ω_{Xₙ/S}`. -/
private abbrev dx (n : ℕ) : _root_.PresheafOfModules.unit (base k).ringCatSheaf.obj ⟶
    (truncScheme k n).hom.pushforwardDifferentials :=
  (PresheafOfModules.unitHomEquiv _).symm (dSection (truncScheme k n).hom (xg k n))

/-- The `dxₙ` are compatible with the transition maps. -/
private theorem dx_comp (n : ℕ) : dx k (n + 1) ≫ (PushforwardDifferentialsSystem.ofSection
    (zeroSection k) (truncRepresentableBy k)).τ n = dx k n := by
  refine (PresheafOfModules.unitHomEquiv _).injective
    (PresheafOfModules.sections_ext _ _ fun U => ?_)
  obtain ⟨U⟩ := U
  change ((PushforwardDifferentialsSystem.ofSection _ _).τ n).app (op U)
    (((PresheafOfModules.unitHomEquiv _) (dx k (n + 1))).val (op U)) =
      ((PresheafOfModules.unitHomEquiv _) (dx k n)).val (op U)
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ((PushforwardDifferentialsSystem.ofSection _ _).τ_d n U _).trans (congrArg _ ?_)
  rw [← jx k n]
  exact (congrArg (fun g => g.hom (xg k (n + 1)))
    (((infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k)
      n).left.pushforwardRingMap
      _ _ (Over.w _)).naturality (homOfLE le_top : U ⟶ ⊤).op))

/-- The detecting map `q_*Ω_{X₁/S} → q_*O_{X₁}`, `db ↦ b − (q ≫ e)^* b`. -/
private abbrev detect := (PresheafOfModules.restrictScalars _).map
  ((PresheafOfModules.DifferentialsConstruction.isUniversal' (πX k).c).desc
    (sectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k))) ≫
  toPushforwardUnit (πX k)

/-- `dx₁ ↦ x ≠ 0` under the detecting map. -/
private theorem dx_detect_ne_zero : dx k 1 ≫ detect k ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ => (φ.app (op ⊤)).hom (1 : Γ(base k, ⊤))) h
  change _ = (0 : Γ(T1 k, ⊤)) at h1
  change ((PresheafOfModules.DifferentialsConstruction.isUniversal' (πX k).c).desc
    (sectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k))).app (op ⊤)
      (((PresheafOfModules.unitHomEquiv _) (dx k 1)).val (op ⊤)) = 0 at h1
  erw [Equiv.apply_symm_apply] at h1
  change ((sectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k)).app (op ⊤)).desc
    (CommRingCat.KaehlerDifferential.d _) = 0 at h1
  rw [ModuleCat.Derivation.desc_d] at h1
  change (T1 k).presheaf.map (homOfLE (le_refl ((πX k) ⁻¹ᵁ ⊤))).op (xg k 1) -
    retractEndo (πX k) (i1 k) (i1_πX k) ⊤
      ((T1 k).presheaf.map (homOfLE (le_refl ((πX k) ⁻¹ᵁ ⊤))).op (xg k 1)) = 0 at h1
  have hres : (T1 k).presheaf.map (homOfLE (le_refl ((πX k) ⁻¹ᵁ ⊤))).op (xg k 1) = xg k 1 := by
    change ((T1 k).presheaf.map (𝟙 (op ((πX k) ⁻¹ᵁ ⊤)))) (xg k 1) = xg k 1
    rw [CategoryTheory.Functor.map_id]
    rfl
  erw [hres, sub_eq_zero] at h1
  let ι := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
  have h2 := congrArg ι.hom h1
  have hσ : retractEndo (πX k) (i1 k) (i1_πX k) ⊤ = (πX k ≫ i1 k).appTop :=
    Hom.appLE_eq_app _
  rw [hσ] at h2
  have h3 := h2.trans (iso_sigma_top k (xg k 1))
  have hx : ι.hom (xg k 1) = xbar k 1 := ι.inv_hom_id_apply _
  rw [hx, aug_xbar, map_zero] at h3
  exact xbar_one_ne_zero k h3

/-- `q^*Ω_{G/S} ≠ 0` for the formal line over `Spec k`. -/
private theorem qOmega_formalLine_ne_zero' :
    ¬ IsZero (PushforwardDifferentialsSystem.lim (zeroSection k) (truncRepresentableBy k)) := by
  unfold PushforwardDifferentialsSystem.lim
  exact not_isZero_limit_sheafify (P := fun n => (truncScheme k n).hom.pushforwardDifferentials)
    (PushforwardDifferentialsSystem.ofSection (zeroSection k) (truncRepresentableBy k)).τ
    (dx k) (dx_comp k) 1 _ (detect k) (dx_detect_ne_zero k)

/-- `y = pr₂^* x ∈ Γ(Xₙ ×_S Xₙ, ⊤)`. -/
private abbrev yg (n : ℕ) : Γ(pullback (truncScheme k n).hom (truncScheme k n).hom,
    (pullback.fst (truncScheme k n).hom (truncScheme k n).hom ≫ (truncScheme k n).hom) ⁻¹ᵁ ⊤) :=
  (pullback.snd (truncScheme k n).hom (truncScheme k n).hom).appLE
    ((truncScheme k n).hom ⁻¹ᵁ ⊤) _ (le_preimage_top _ _ _) (xg k n)

/-- `(jₙ ×_S jₙ)^* y = y`. -/
private theorem jy (n : ℕ) :
    (pairRingMap (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k)
      n)).app (op ⊤) (yg k (n + 1)) = yg k n := by
  have hc : pairMap (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k) n) ≫
      pullback.snd _ _ = pullback.snd _ _ ≫
        (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k) n).left :=
    pullback.lift_snd _ _ _
  change (Hom.appLE (pullback.snd _ _) _ _ _ ≫ Hom.appLE (pairMap _) _ _ _) (xg k (n + 1)) = _
  rw [Hom.appLE_comp_appLE, appLE_congr_hom hc, ← Hom.appLE_comp_appLE
    (pullback.snd (truncScheme k n).hom (truncScheme k n).hom) _ _
    ((truncScheme k n).hom ⁻¹ᵁ ⊤) _ (le_preimage_top _ _ _) (le_preimage_top _ _ _),
    CommRingCat.comp_apply]
  exact congrArg (fun a => (Hom.appLE (pullback.snd (truncScheme k n).hom
    (truncScheme k n).hom) _ _ (le_preimage_top _ _ _)) a) (jx k n)

/-- `dyₙ : O_S → q_*Ω_{(Xₙ ×_S Xₙ)/Xₙ}`. -/
private abbrev dy (n : ℕ) : _root_.PresheafOfModules.unit (base k).ringCatSheaf.obj ⟶
    (truncScheme k n).hom.pushforwardFstDifferentials :=
  (PresheafOfModules.unitHomEquiv _).symm (dSectionFst (truncScheme k n).hom (yg k n))

/-- The `dyₙ` are compatible with the transition maps. -/
private theorem dy_comp (n : ℕ) : dy k (n + 1) ≫ (PushforwardFstDifferentialsSystem.ofSection
    (zeroSection k) (truncRepresentableBy k)).τ n = dy k n := by
  refine (PresheafOfModules.unitHomEquiv _).injective
    (PresheafOfModules.sections_ext _ _ fun U => ?_)
  obtain ⟨U⟩ := U
  change ((PushforwardFstDifferentialsSystem.ofSection _ _).τ n).app (op U)
    (((PresheafOfModules.unitHomEquiv _) (dy k (n + 1))).val (op U)) =
      ((PresheafOfModules.unitHomEquiv _) (dy k n)).val (op U)
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ((PushforwardFstDifferentialsSystem.ofSection _ _).τ_d n U _).trans (congrArg _ ?_)
  rw [← jy k n]
  exact (congrArg (fun g => g.hom (yg k (n + 1)))
    ((pairRingMap (infinitesimalInclusionOfSection (zeroSection k) (truncRepresentableBy k)
      n)).naturality (homOfLE le_top : U ⟶ ⊤).op))

/-- The detecting map `q_*Ω_{(X₁ ×_S X₁)/X₁} → q_*O_{X₁}`, `db ↦ u^* b − v^* b`. -/
private abbrev detectFst := (PresheafOfModules.restrictScalars _).map
  ((PresheafOfModules.DifferentialsConstruction.isUniversal' (πX k).fstRingMap).desc
    (fstSectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k))) ≫
  toPushforwardUnitFst (πX k)

/-- `dy₁ ↦ x ≠ 0` under the detecting map. -/
private theorem dy_detect_ne_zero : dy k 1 ≫ detectFst k ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ => (φ.app (op ⊤)).hom (1 : Γ(base k, ⊤))) h
  change _ = (0 : Γ(T1 k, ⊤)) at h1
  change ((PresheafOfModules.DifferentialsConstruction.isUniversal' (πX k).fstRingMap).desc
    (fstSectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k))).app (op ⊤)
      (((PresheafOfModules.unitHomEquiv _) (dy k 1)).val (op ⊤)) = 0 at h1
  erw [Equiv.apply_symm_apply] at h1
  change ((fstSectionDerivation (πX k) (i1 k) (i1_πX k) (mul_eq_zero_of_sigma k)).app
    (op ⊤)).desc (CommRingCat.KaehlerDifferential.d _) = 0 at h1
  rw [ModuleCat.Derivation.desc_d] at h1
  have hres : (pullback (πX k) (πX k)).presheaf.map (homOfLE (le_refl
      ((pullback.fst (πX k) (πX k) ≫ πX k) ⁻¹ᵁ ⊤))).op (yg k 1) = yg k 1 := by
    change ((pullback (πX k) (πX k)).presheaf.map (𝟙 _)) (yg k 1) = yg k 1
    rw [CategoryTheory.Functor.map_id]
    rfl
  change (secRing (πX k) (diagPt (πX k)) (diagPt_fst (πX k))).app (op ⊤)
      ((pullback (πX k) (πX k)).presheaf.map (homOfLE (le_refl
        ((pullback.fst (πX k) (πX k) ≫ πX k) ⁻¹ᵁ ⊤))).op (yg k 1)) -
    (secRing (πX k) (basePt (πX k) (i1 k) (i1_πX k)) (basePt_fst (πX k) (i1 k) (i1_πX k))).app
      (op ⊤) ((pullback (πX k) (πX k)).presheaf.map (homOfLE (le_refl
        ((pullback.fst (πX k) (πX k) ≫ πX k) ⁻¹ᵁ ⊤))).op (yg k 1)) = 0 at h1
  erw [hres] at h1
  have hu : (secRing (πX k) (diagPt (πX k)) (diagPt_fst (πX k))).app (op ⊤) (yg k 1) = xg k 1 := by
    change (Hom.appLE (pullback.snd (πX k) (πX k)) _ _ _ ≫
      Hom.appLE (diagPt (πX k)) _ _ _) (xg k 1) = _
    rw [Hom.appLE_comp_appLE, appLE_congr_hom (pullback.lift_snd _ _ _ :
      diagPt (πX k) ≫ pullback.snd _ _ = 𝟙 _)]
    exact id_appLE_apply _ _ _
  have hv : (secRing (πX k) (basePt (πX k) (i1 k) (i1_πX k))
      (basePt_fst (πX k) (i1 k) (i1_πX k))).app (op ⊤) (yg k 1) =
        retractEndo (πX k) (i1 k) (i1_πX k) ⊤ (xg k 1) := by
    change (Hom.appLE (pullback.snd (πX k) (πX k)) _ _ _ ≫
      Hom.appLE (basePt (πX k) (i1 k) (i1_πX k)) _ _ _) (xg k 1) = _
    rw [Hom.appLE_comp_appLE, appLE_congr_hom (pullback.lift_snd _ _ _ :
      basePt (πX k) (i1 k) (i1_πX k) ≫ pullback.snd _ _ = πX k ≫ i1 k)]
  rw [hu, hv, sub_eq_zero] at h1
  let ι := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
  have h2 := congrArg ι.hom h1
  have hσ : retractEndo (πX k) (i1 k) (i1_πX k) ⊤ = (πX k ≫ i1 k).appTop :=
    Hom.appLE_eq_app _
  rw [hσ] at h2
  have h3 := h2.trans (iso_sigma_top k (xg k 1))
  have hx : ι.hom (xg k 1) = xbar k 1 := ι.inv_hom_id_apply _
  rw [hx, aug_xbar, map_zero] at h3
  exact xbar_one_ne_zero k h3

/-- `q_*Ω_{(G ×_S G)/G} ≠ 0` for the formal line over `Spec k`. -/
private theorem qOmegaFst_formalLine_ne_zero' :
    ¬ IsZero (PushforwardFstDifferentialsSystem.lim (zeroSection k) (truncRepresentableBy k)) := by
  unfold PushforwardFstDifferentialsSystem.lim
  exact not_isZero_limit_sheafify
    (P := fun n => (truncScheme k n).hom.pushforwardFstDifferentials)
    (PushforwardFstDifferentialsSystem.ofSection (zeroSection k) (truncRepresentableBy k)).τ
    (dy k) (dy_comp k) 1 _ (detectFst k) (dy_detect_ne_zero k)

section FormalGroupGa

/-- `ℤ[t]`, the coordinate ring of the affine line `A¹_ℤ`. -/
private abbrev lineRing : CommRingCat.{0} := CommRingCat.of (Polynomial ℤ)

/-- `ℤ[t] → Γ(X, O_X)`, `t ↦ x`. -/
private def lineHom {X : Scheme.{0}} (x : Γ(X, ⊤)) : lineRing ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)

/-- The morphism `X → A¹_ℤ` given by a global function. -/
private def toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) : X ⟶ Spec lineRing :=
  ΓSpec.adjunction.homEquiv X (op lineRing) (lineHom x).op

private theorem appTop_toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso lineRing).inv ≫ (toLine x).appTop = lineHom x :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

/-- The global function given by a morphism `X → A¹_ℤ`. -/
private def ofLine {X : Scheme.{0}} (t : X ⟶ Spec lineRing) : Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso lineRing).inv ≫ t.appTop).hom Polynomial.X

private theorem ofLine_toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) : ofLine (toLine x) = x := by
  rw [ofLine, appTop_toLine]
  simp only [lineHom, ConcreteCategory.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem toLine_ofLine {X : Scheme.{0}} (t : X ⟶ Spec lineRing) : toLine (ofLine t) = t := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso lineRing).inv ≫ (toLine _).appTop =
    (Scheme.ΓSpecIso lineRing).inv ≫ t.appTop
  rw [appTop_toLine]
  ext1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [show (Polynomial.C a : Polynomial ℤ) = (a : Polynomial ℤ) from eq_intCast Polynomial.C a,
      map_intCast, map_intCast]
  · simp only [lineHom, ofLine, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      ConcreteCategory.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem ofLine_comp {X Y : Scheme.{0}} (g : Y ⟶ X) (t : X ⟶ Spec lineRing) :
    ofLine (g ≫ t) = g.appTop (ofLine t) := by
  rw [ofLine, ofLine, Scheme.Hom.comp_appTop]
  rfl

variable (S : Scheme.{0})

/-- The structure presheaf `U ↦ Γ(U, O_U)` on schemes over `S`. -/
private def structPresheaf : (Over S)ᵒᵖ ⥤ Type where
  obj U := Γ(U.unop.left, ⊤)
  map g := TypeCat.ofHom fun f => g.unop.left.appTop f
  map_id U := by
    ext f
    simp only [unop_id, Over.id_left, Hom.id_app, CommRingCat.hom_id, RingHom.id_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, id_apply]
  map_comp f g := by
    ext a
    simp only [unop_comp, Over.comp_left, Hom.comp_app, TopologicalSpace.Opens.map_top,
        TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, comp_apply]
    rfl

/-- `Γ(U, O_U) ≅ Hom(U, A¹_ℤ)`, naturally in `U` over `S`. -/
private def structPresheafIso :
    structPresheaf S ≅ (Over.forget S).op ⋙ yoneda.obj (Spec lineRing) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := toLine
      invFun := ofLine
      left_inv := ofLine_toLine
      right_inv := toLine_ofLine }) (fun {U V} g => by
    ext x
    change toLine (g.unop.left.appTop x) = g.unop.left ≫ toLine x
    rw [← ofLine_toLine x, ← ofLine_comp, toLine_ofLine, toLine_ofLine])

private theorem structPresheaf_isSheaf :
    Presieve.IsSheaf (Scheme.fpqcTopology.over S) (structPresheaf S) := by
  refine Presieve.isSheaf_iso _ (structPresheafIso S).symm ?_
  have h : Presheaf.IsSheaf Scheme.fpqcTopology (yoneda.obj (Spec lineRing)) :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  exact (isSheaf_iff_isSheaf_of_type _ _).1 (Sheaf.over ⟨_, h⟩ S).property

/-- The arrows of an fpqc covering sieve are jointly surjective. -/
private theorem exists_of_mem_fpqc {X : Scheme.{0}} {R : Sieve X} (hR : R ∈ Scheme.fpqcTopology X)
    (x : X) : ∃ (Y : Scheme.{0}) (u : Y ⟶ X), R u ∧ x ∈ Set.range u := by
  have hR' : R ∈ Scheme.grothendieckTopology @Flat X :=
    Precoverage.toGrothendieck_mono propQCPrecoverage_le_precoverage _ hR
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_grothendieckTopology hR'
  obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff (P := @Flat)).1 𝒰.mem₀).1 x
  exact ⟨_, _, h𝒰 _ _ (Presieve.ofArrows.mk i), hi⟩

/-- The locally nilpotent global functions on `X`: `f` with `D(f) = ∅`, i.e. vanishing at every
point (nilpotent on every affine open). -/
private def locNil (X : Scheme.{0}) : AddSubgroup Γ(X, ⊤) where
  carrier := {f | X.basicOpen f = ⊥}
  add_mem' {a b} ha hb := by
    refine eq_bot_iff.mpr ((X.basicOpen_add_le a b).trans ?_)
    rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, sup_bot_eq]
  zero_mem' := X.basicOpen_zero ⊤
  neg_mem' {a} ha := by
    change X.basicOpen (-a) = ⊥
    rw [← neg_one_mul, Scheme.basicOpen_mul]
    exact eq_bot_iff.mpr (inf_le_right.trans (Set.mem_ofPred_eq.mp ha).le)

private theorem mem_locNil {X : Scheme.{0}} (f : Γ(X, ⊤)) : f ∈ locNil X ↔ X.basicOpen f = ⊥ :=
  Iff.rfl

private theorem appTop_mem_locNil {X Y : Scheme.{0}} (g : Y ⟶ X) {f : Γ(X, ⊤)} (hf : f ∈ locNil X) :
    g.appTop f ∈ locNil Y := by
  rw [mem_locNil, ← Scheme.preimage_basicOpen_top, (mem_locNil f).mp hf]
  rfl

private theorem mem_locNil_of_pow_eq_zero {X : Scheme.{0}} {f : Γ(X, ⊤)} {n : ℕ}
    (h : f ^ (n + 1) = 0) :
    f ∈ locNil X := by
  rw [mem_locNil, ← X.basicOpen_pow f n.succ_pos, h, Scheme.basicOpen_zero]

/-- The locally nilpotent functions as a subpresheaf of `U ↦ Γ(U, O_U)`. -/
private def locNilSub : Subfunctor (structPresheaf S) where
  obj V := {f : Γ(V.unop.left, ⊤) | f ∈ locNil V.unop.left}
  map {_ V} g x h := show g.unop.left.appTop x ∈ locNil V.unop.left from appTop_mem_locNil _ h

variable {S}

private theorem mem_locNil_of_mem_fpqc {U : Over S} (f : Γ(U.left, ⊤))
    (hf : (locNilSub S).sieveOfSection (U := op U) f ∈ (Scheme.fpqcTopology.over S) U) :
    f ∈ locNil U.left := by
  rw [GrothendieckTopology.mem_over_iff] at hf
  rw [mem_locNil, eq_bot_iff]
  intro x hx
  obtain ⟨Y, u, hu, y, rfl⟩ := exists_of_mem_fpqc hf x
  rw [Sieve.overEquiv_iff] at hu
  have h0 : u.appTop f ∈ locNil Y := hu
  have : y ∈ u ⁻¹ᵁ U.left.basicOpen f := hx
  rw [Scheme.preimage_basicOpen_top, (mem_locNil _).mp h0] at this
  exact this

variable (S)

/-- The additive map `g^* : Ĝ_a(U) → Ĝ_a(V)`. -/
private def locNilMap {X Y : Scheme.{0}} (g : Y ⟶ X) : locNil X →+ locNil Y where
  toFun f := ⟨g.appTop f.1, appTop_mem_locNil g f.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- The formal additive group `Ĝ_a` over `S`: `U ↦ {f ∈ Γ(U, O_U) | f locally nilpotent}`,
the colimit of `Spec O_S[x]/(x)^{n+1}` as an fpqc sheaf, with its additive group law. -/
private def gaPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (locNil U.unop.left)
  map g := AddCommGrpCat.ofHom (locNilMap g.unop.left)
  map_id U := by
    ext f
    change (𝟙 U.unop.left : U.unop.left ⟶ _).appTop f.1 = f.1
    simp only [Hom.id_app, CommRingCat.hom_id, RingHom.id_apply]
  map_comp {U V W} f g := by
    ext a
    change (g.unop.left ≫ f.unop.left).appTop a.1 = g.unop.left.appTop (f.unop.left.appTop a.1)
    rw [Scheme.Hom.comp_appTop]
    rfl

private theorem gaPresheaf_isSheaf :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (gaPresheaf S) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{0}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  have h := ((locNilSub S).isSheaf_iff (structPresheaf_isSheaf S)).mpr
    fun U f hf => mem_locNil_of_mem_fpqc (U := U.unop) f hf
  exact Presieve.isSheaf_iso _ (NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun x => (⟨x.1, x.2⟩ : locNil U.unop.left)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } : ∀ U, (locNilSub S).toFunctor.obj U ≅
        (gaPresheaf S ⋙ CategoryTheory.forget AddCommGrpCat.{0}).obj U) (fun _ => rfl)) h

/-- `Ĝ_a` over `S` as an fpqc sheaf of abelian groups. -/
private def gaSheaf : Sheaf (Scheme.fpqcTopology.over S) AddCommGrpCat.{0} :=
  ⟨gaPresheaf S, gaPresheaf_isSheaf S⟩

/-- The underlying function of a section of `Ĝ_a`. -/
private def gaVal {U : (Over S)ᵒᵖ} (a : (gaSheaf S).obj.obj U) : Γ(U.unop.left, ⊤) :=
  Subtype.val (p := fun f => f ∈ locNil U.unop.left) a

private theorem gaVal_mem {U : (Over S)ᵒᵖ} (a : (gaSheaf S).obj.obj U) :
    gaVal S a ∈ locNil U.unop.left :=
  Subtype.property (p := fun f => f ∈ locNil U.unop.left) a

private theorem gaVal_injective {U : (Over S)ᵒᵖ} {a b : (gaSheaf S).obj.obj U}
    (h : gaVal S a = gaVal S b) : a = b :=
  Subtype.ext (p := fun f => f ∈ locNil U.unop.left) h

/-- A section of `Ĝ_a` from a locally nilpotent function. -/
private def gaMk {U : (Over S)ᵒᵖ} (f : Γ(U.unop.left, ⊤)) (hf : f ∈ locNil U.unop.left) :
    (gaSheaf S).obj.obj U :=
  (⟨f, hf⟩ : locNil U.unop.left)

private theorem gaVal_map {U V : (Over S)ᵒᵖ} (g : U ⟶ V) (a : (gaSheaf S).obj.obj U) :
    gaVal S (((gaSheaf S).obj ⋙ CategoryTheory.forget _).map g a) =
      g.unop.left.appTop (gaVal S a) := rfl

/-- The zero section `e = 0 : S → Ĝ_a`. -/
private abbrev gaZero := AlgebraicGeometry.Scheme.zeroSection (gaSheaf S).obj

variable {k}

private theorem mem_range_gaZero {U : (Over (base k))ᵒᵖ} (a : (gaSheaf (base k)).obj.obj U) :
    a ∈ (Subfunctor.range (gaZero (base k))).obj U ↔ gaVal _ a = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ha
    exact ⟨Over.homMk U.unop.hom (by simp only [Over.mk_left, Over.mk_hom, Category.comp_id]),
        gaVal_injective _ ha.symm⟩

/-- `Xₙ = Inf^n_S(Ĝ_a)` is `{f | f^{n+1} = 0}`. -/
private theorem ga_mem_infinitesimalNeighborhood_iff (n : ℕ) {U : (Over (base k))ᵒᵖ}
    (a : ((gaSheaf (base k)).obj ⋙ CategoryTheory.forget _).obj U) :
    a ∈ ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood n).obj U ↔
      gaVal _ a ^ (n + 1) = 0 := by
  constructor
  · intro ha
    simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
    obtain ⟨U', a', hcov, g, rfl⟩ := ha
    suffices h : gaVal _ a' ^ (n + 1) = 0 by
      rw [gaVal_map, ← map_pow, h, map_zero]
    refine eq_zero_of_mem_fpqc hcov _ ?_
    rintro V f ⟨W, h, f', ⟨J, hJ, hmem⟩, rfl⟩
    rw [mem_range_gaZero, gaVal_map] at hmem
    have hb : (f'.left.appTop.hom (gaVal _ a')) ^ (n + 1) = 0 := by
      refine eq_zero_of_forall_affine _ fun V' => ?_
      have hV' := (subschemeι_app_eq_zero_iff J ⊤ _).mp hmem V' le_top
      have hm : W.left.presheaf.map (homOfLE le_top : (V' : W.left.Opens) ⟶ ⊤).op
          ((f'.left.appTop.hom (gaVal _ a')) ^ (n + 1)) ∈ (J ^ (n + 1)).ideal V' := by
        rw [map_pow, IdealSheafData.ideal_pow, Pi.pow_apply]
        exact Ideal.pow_mem_pow hV' _
      rw [hJ] at hm
      exact hm
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change h.left.appTop.hom (f'.left.appTop.hom (gaVal _ a' ^ (n + 1))) = 0
    rw [map_pow f'.left.appTop.hom, hb, map_zero]
  · intro ha
    let J : U.unop.left.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {gaVal _ a})
    have hJ : J ^ (n + 1) = ⊥ := by
      ext V : 2
      rw [IdealSheafData.ideal_pow, Pi.pow_apply, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow,
        Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
      rfl
    refine (le_iSup₂_of_le U a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
      le_rfl) : Subfunctor.ofSection a ≤ _) U (Subfunctor.mem_ofSection_obj a)
    refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ U.unop)
    rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
    refine ⟨_, 𝟙 _, 𝟙 _, ⟨J, hJ, ?_⟩, Category.id_comp _⟩
    rw [mem_range_gaZero, gaVal_map]
    change J.subschemeι.app ⊤ ((𝟙 U.unop.left : U.unop.left ⟶ _).appTop.hom (gaVal _ a)) = 0
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, subschemeι_app_eq_zero_iff]
    intro V _
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

variable (k) in
/-- `Xₙ = Inf^n_S(Ĝ_a)` is represented by `Spec k[x]/(x)^{n+1}`. -/
private def gaTruncRepresentableBy (n : ℕ) :
    ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (truncScheme k n) where
  homEquiv {U} :=
    { toFun g := ⟨gaMk _ (ptOf g) (mem_locNil_of_pow_eq_zero (ptOf_pow g)),
        (ga_mem_infinitesimalNeighborhood_iff n _).mpr (ptOf_pow g)⟩
      invFun a := homOfPt U (gaVal _ a.1) ((ga_mem_infinitesimalNeighborhood_iff n _).mp a.2)
      left_inv g := homOfPt_ptOf g
      right_inv a := Subtype.ext (gaVal_injective _ (ptOf_homOfPt _ _ _)) }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply gaVal_injective
    change ptOf (f ≫ g) = f.left.appTop.hom (ptOf g)
    simp only [ptOf, Over.mk_left, Over.comp_left, Hom.comp_app, TopologicalSpace.Opens.map_top,
        CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rfl

private theorem ga_homEquiv_zeroPt (n : ℕ) :
    ((gaTruncRepresentableBy k n).homEquiv (zeroPt k n)).1 = (gaZero (base k)).app _ (𝟙 _) :=
  gaVal_injective _ (ptOf_zeroPt n)

private theorem isIndInfinitesimal_ga : IsIndInfinitesimal (gaZero (base k)) := by
  intro U a
  rw [GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_
    (zariskiTopology_le_fpqcTopology _ (U.unop.left.affineCover.mem_grothendieckTopology))
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff]
  have hn : IsNilpotent ((U.unop.left.affineCover.f i).appTop (gaVal _ a)) :=
    (Scheme.isNilpotent_iff_basicOpen_eq_bot _).mpr (appTop_mem_locNil _ (gaVal_mem _ a))
  obtain ⟨m, hm⟩ := hn
  change ((gaSheaf (base k)).obj ⋙ CategoryTheory.forget _).map _ a ∈ _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨m, (ga_mem_infinitesimalNeighborhood_iff m _).mpr (by
    rw [gaVal_map, pow_succ]
    change (U.unop.left.affineCover.f i).appTop (gaVal _ a) ^ m * _ = 0
    rw [hm, zero_mul])⟩

section GenConormal

variable {T : Scheme.{0}} (i : base k ⟶ T) (ε : Γ(T, ⊤))

/-- What the conormal computation of a section `i : Spec k → T` uses: `ε` generates `ker i^♯`
and `ε² = 0`, with annihilator `ker i^♯` (`T ≅ Spec k[x]/(x)²`, `ε ↔ x`). -/
private structure DualData : Prop where
  app_eps : i.appTop ε = 0
  eps_mul_eps : ε * ε = 0
  exists_eq_mul : ∀ x, i.appTop x = 0 → ∃ c, x = ε * c
  app_eq_zero : ∀ c, c * ε = 0 → i.appTop c = 0

variable {i ε} [QuasiCompact i]

private theorem DualData.subschemeι_appTop (hD : DualData i ε) : i.ker.subschemeι.app ⊤ ε = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [hD.app_eps]
  exact map_zero _

/-- `O_T → ℐ`, `1 ↦ ε`. -/
private def DualData.idealπ (hD : DualData i ε) : unitMod T ⟶ i.ker.idealModule :=
  kernel.lift _ (mulSection ε) (mulSection_comp_eq_zero i.ker.subschemeι _ hD.subschemeι_appTop _)

variable (i) in
/-- `ℐ ⊆ O_T`. -/
private abbrev idealι' : i.ker.idealModule ⟶ unitMod T := kernel.ι _

private instance mono_idealι' : Mono (idealι' i) := inferInstanceAs (Mono (kernel.ι
  (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom)))

private theorem DualData.idealπ_ι (hD : DualData i ε) : hD.idealπ ≫ idealι' i = mulSection ε :=
  kernel.lift_ι _ _ _

private theorem DualData.mulSection_comp_idealπ (hD : DualData i ε) :
    mulSection ε ≫ hD.idealπ = 0 := by
  rw [← cancel_mono (idealι' i), Category.assoc, hD.idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ hD.eps_mul_eps

private theorem opens_cases_of_subsingleton [Subsingleton T] (W : T.Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set T).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

private theorem app_top_eq_zero_of_subschemeι' [IsAffine T] (x : Γ(T, ⊤))
    (h : i.ker.subschemeι.app ⊤ x = 0) : i.app ⊤ x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  convert this using 2
  exact (res_top_top x).symm

variable [Subsingleton T] [IsAffine T]

private theorem DualData.epi_idealπ (hD : DualData i ε) : Epi hD.idealπ := by
  have hsurj : ∀ W : T.Opensᵒᵖ, Function.Surjective
      (((SheafOfModules.forget _).map hD.idealπ).app W) := by
    intro W y
    have : Mono ((SheafOfModules.forget T.ringCatSheaf).map (idealι' i)) :=
      inferInstanceAs (Mono ((SheafOfModules.forget _).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom))))
    have hinj := PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map
      (idealι' i)) W
    induction W using Opposite.rec with | op W => ?_
    rcases opens_cases_of_subsingleton W with rfl | rfl
    · exact ⟨0, hinj (Subsingleton.elim (α := Γ(T, ⊥)) _ _)⟩
    · let x : Γ(T, ⊤) := (idealι' i).val.app (op ⊤) y
      have hx0 : i.ker.subschemeι.app ⊤ x = 0 := congrArg (fun g => g.val.app (op ⊤) y)
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
          i.ker.subschemeι.toRingCatSheafHom))
      obtain ⟨c, hc⟩ := hD.exists_eq_mul x (app_top_eq_zero_of_subschemeι' x hx0)
      refine ⟨c, hinj ?_⟩
      change (hD.idealπ ≫ idealι' i).val.app (op ⊤) _ = x
      rw [hD.idealπ_ι, mulSection_app]
      erw [res_top_top]
      rw [mul_comm, ← hc]
  have : Epi ((SheafOfModules.forget _).map hD.idealπ) :=
    PresheafOfModules.epi_of_surjective hsurj
  exact (SheafOfModules.forget _).epi_of_epi_map this

omit [IsAffine T] in
private theorem DualData.kernel_comp_eq_zero (hD : DualData i ε) {Z : T.Modules} (g : unitMod T ⟶ Z)
    (hg : mulSection ε ≫ g = 0) : kernel.ι hD.idealπ ≫ g = 0 := by
  apply SheafOfModules.hom_ext
  ext W z
  let c := (kernel.ι hD.idealπ).val.app W z
  have hc0 : hD.idealπ.val.app W c = 0 := congrArg (fun h => h.val.app W z)
    (kernel.condition hD.idealπ)
  have hc1 : (show Γ(T, W.unop) from c) *
      T.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op ε = 0 := by
    refine (mulSection_app ε W c).symm.trans ?_
    refine (congrArg (fun h => h.val.app W c) hD.idealπ_ι).symm.trans ?_
    change (idealι' i).val.app W (hD.idealπ.val.app W c) = 0
    erw [hc0]
    exact map_zero _
  change g.val.app W c = 0
  induction W using Opposite.rec with | op W => ?_
  rcases opens_cases_of_subsingleton W with rfl | rfl
  · rw [Subsingleton.elim (α := Γ(T, ⊥)) c 0]
    exact map_zero _
  · erw [res_top_top] at hc1
    let c' : Γ(T, ⊤) := c
    change g.val.app (op ⊤) c' = 0
    change c' * ε = 0 at hc1
    obtain ⟨d, hd⟩ := hD.exists_eq_mul c' (hD.app_eq_zero c' hc1)
    have hcd : c' = (mulSection ε).val.app (op ⊤) d := by
      rw [mulSection_app]
      erw [res_top_top]
      rw [mul_comm, ← hd]
    rw [hcd]
    change (mulSection ε ≫ g).val.app (op ⊤) _ = 0
    rw [hg]
    rfl

/-- `ℐ = coker(ε : O_T → O_T)`. -/
private def DualData.idealIsColimit (hD : DualData i ε) :
    IsColimit (CokernelCofork.ofπ hD.idealπ hD.mulSection_comp_idealπ) :=
  haveI := hD.epi_idealπ
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc hD.idealπ g (hD.kernel_comp_eq_zero g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi hD.idealπ, hm, Abelian.comp_epiDesc])

omit [QuasiCompact i] [Subsingleton T] [IsAffine T] in
private theorem DualData.pullback_map_mulSection (hD : DualData i ε) :
    (Scheme.Modules.pullback i).map (mulSection ε) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero i _ hD.app_eps _

/-- `i^* O_T ≅ ω_i = i^* ℐ`. -/
private def DualData.conormalIso (hD : DualData i ε) :
    (Scheme.Modules.pullback i).obj (unitMod T) ≅ i.conormalSheaf :=
  @asIso _ _ _ _ ((Scheme.Modules.pullback i).map hD.idealπ)
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ hD.idealIsColimit (Scheme.Modules.pullback i))
      hD.pullback_map_mulSection)

omit [QuasiCompact i] [IsAffine T] in
private theorem final_opensMap_of_subsingleton : (TopologicalSpace.Opens.map i.base).Final := by
  have ho : IsOpenMap i.base := fun U _ => by
    rcases (i.base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

variable (i) in
/-- `i^* O_T → O_S`, adjoint to `O_T → i_* O_S`. -/
private def pullbackUnitToUnit' : (Scheme.Modules.pullback i).obj (unitMod T) ⟶ unitMod (base k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)

omit [QuasiCompact i] [IsAffine T] in
private theorem isIso_pullbackUnitToUnit' : IsIso (pullbackUnitToUnit' i) := by
  have := final_opensMap_of_subsingleton (i := i)
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).bijective.of_comp_iff']
  refine ((SheafOfModules.unitHomEquiv
    ((Scheme.Modules.pushforward i).obj M)).bijective.of_comp_iff' _).mp ?_
  have key : (SheafOfModules.unitHomEquiv ((Scheme.Modules.pushforward i).obj M)) ∘
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _) ∘
        (fun x => pullbackUnitToUnit' i ≫ x) =
      (SheafOfModules.pushforwardSections i.toRingCatSheafHom) ∘
        (SheafOfModules.unitHomEquiv M) := by
    funext f
    refine Eq.trans ?_
      (SheafOfModules.pushforwardSections_unitHomEquiv i.toRingCatSheafHom f).symm
    refine congrArg (SheafOfModules.unitHomEquiv _) (((Scheme.Modules.pullbackPushforwardAdjunction
      i).homEquiv_naturality_right _ _).trans ?_)
    exact congrArg (fun g => g ≫ (Scheme.Modules.pushforward i).map f)
      (Equiv.apply_symm_apply _ _)
  have hb := (SheafOfModules.bijective_pushforwardSections i.toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv M).bijective
  rw [← key] at hb
  exact hb

/-- `ω_i ≅ O_S`: locally free of rank one. -/
private theorem DualData.conormal_rankOne (hD : DualData i ε) :
    i.conormalSheaf.IsLocallyFreeOfRank 1 :=
  exists_localGenerators_of_iso_free (R := (base k).ringCatSheaf) PUnit 1 ⟨Equiv.ofUnique _ _⟩
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit' i) isIso_pullbackUnitToUnit').symm ≪≫
        hD.conormalIso)

end GenConormal

variable (k) in
/-- A section `i : Spec k → T` with `i ≫ q = e` for an isomorphism `q : T ≅ Spec k[x]/(x)²` has
the data of the conormal computation, with `ε = q^♯ x`. -/
private theorem dualData_of_iso {T : Scheme.{0}} (i : base k ⟶ T) (q : T ⟶ T1 k) [IsIso q]
    (h : i ≫ q = i1 k) : DualData i (q.appTop (eps k)) := by
  have hcomp : ∀ y, i.appTop (q.appTop y) = (i1 k).appTop y := fun y => by
    rw [← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hl : ∀ y, (inv q).appTop (q.appTop y) = y := fun y => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
  have hr : ∀ x, q.appTop ((inv q).appTop x) = x := fun x => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
  let e := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
  have hy : ∀ y, (i1 k).appTop y = 0 → ∃ c, y = eps k * c := fun y hy => by
    have ha : aug k 1 (e.hom y) = 0 := by
      rw [aug_hom_eq]
      erw [hy]
      exact map_zero _
    obtain ⟨c, hc⟩ := exists_eq_xbar_mul k _ ha
    refine ⟨e.inv c, ?_⟩
    rw [eps, ← map_mul, ← hc]
    exact (e.hom_inv_id_apply y).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact i1_appTop_eps k
  · rw [← map_mul, eps_mul_eps, map_zero]
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, q.appTop y = x := ⟨_, hr x⟩
    obtain ⟨c, rfl⟩ := hy y ((hcomp y).symm.trans hx)
    exact ⟨q.appTop c, map_mul _ _ _⟩
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, q.appTop y = x := ⟨_, hr x⟩
    rw [← map_mul] at hx
    have hy0 : y * eps k = 0 := by rw [← hl (y * eps k), hx, map_zero]
    rw [hcomp]
    have ha : aug k 1 (e.hom y) = 0 := by
      refine aug_eq_zero_of_xbar_mul k _ ?_
      have : e.hom (y * eps k) = 0 := by rw [hy0, map_zero]
      rw [map_mul, eps, e.inv_hom_id_apply, mul_comm] at this
      exact this
    rw [aug_hom_eq] at ha
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
      (ha.trans (map_zero _).symm)

variable (k) in
/-- `ω_G` of `Ĝ_a` is locally free of rank one for every representation of `G₁`: any
`(T, s)` representing `Inf¹_S(Ĝ_a)` is isomorphic to `(Spec k[x]/(x)², 0)`. -/
private theorem ga_conormal_rank_one {T : Over (base k)}
    (r : Functor.RepresentableBy
      ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood 1).toFunctor T)
    (s : Over.mk (𝟙 (base k)) ⟶ T)
    (hs : (r.homEquiv s).1 = (gaZero (base k)).app _ (𝟙 _)) :
    (conormalSheafOfSection _ r s hs).IsLocallyFreeOfRank 1 := by
  let r0 := gaTruncRepresentableBy k 1
  let f : T ⟶ truncScheme k 1 := r0.homEquiv.symm (r.homEquiv (𝟙 T))
  let g : truncScheme k 1 ⟶ T := r.homEquiv.symm (r0.homEquiv (𝟙 _))
  have kf : ∀ {Z} (u : Z ⟶ T), r0.homEquiv (u ≫ f) = r.homEquiv u := fun u => by
    rw [Functor.RepresentableBy.homEquiv_comp, Equiv.apply_symm_apply,
      ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]
  have kg : ∀ {Z} (u : Z ⟶ truncScheme k 1), r.homEquiv (u ≫ g) = r0.homEquiv u := fun u => by
    rw [Functor.RepresentableBy.homEquiv_comp, Equiv.apply_symm_apply,
      ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]
  let φ : T ≅ truncScheme k 1 :=
    { hom := f
      inv := g
      hom_inv_id := r.homEquiv.injective (by rw [kg, ← Category.id_comp f, kf])
      inv_hom_id := r0.homEquiv.injective (by rw [kf, ← Category.id_comp g, kg]) }
  have hφ : s ≫ φ.hom = zeroPt k 1 := r0.homEquiv.injective
    ((kf s).trans (Subtype.ext (hs.trans (ga_homEquiv_zeroPt 1).symm)))
  obtain ⟨ψ, hq⟩ : ∃ ψ : T.left ≅ T1 k, s.left ≫ ψ.hom = i1 k :=
    ⟨(Over.forget _).mapIso φ, congrArg CommaMorphism.left hφ⟩
  have hs' : s.left = i1 k ≫ ψ.inv := (Iso.eq_comp_inv ψ).mpr hq
  have : QuasiCompact s.left := by
    rw [hs']
    infer_instance
  have : IsAffine T.left := IsAffine.of_isIso ψ.hom
  have : Subsingleton T.left := by
    have hinj := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ψ)).injective
    exact ⟨fun a b => hinj (Subsingleton.elim (α := T1 k) _ _)⟩
  exact (dualData_of_iso k s.left ψ.hom hq).conormal_rankOne

variable (k) in
/-- The formal additive group `Ĝ_a = Spf k[[x]]` over `Spec k` (Goerss, *Quasi-coherent sheaves on
the moduli stack of formal groups*, Def. 2.2 and Rem. 1.31): the fpqc sheaf of locally nilpotent
functions `U ↦ {f ∈ Γ(U, O_U) | D(f) = ∅}` under addition, pointed at `0`. It is a formal Lie
variety with `Xₙ = Spec k[x]/(x)^{n+1}` and `ω ≅ O_S` free of rank one. -/
private def formalGroup_ga : (base k).FormalGroup where
  sheaf := gaSheaf (base k)
  isFormalLieVariety :=
    { isIndInfinitesimal := isIndInfinitesimal_ga
      exists_rep := ⟨truncScheme k, gaTruncRepresentableBy k, zeroPt k, ga_homEquiv_zeroPt,
        fun n => (inferInstance : IsAffineHom (Spec.map (truncAlg k n))),
        (conormal_locallyFree k).1, (conormal_locallyFree k).2, hasLocalCoordinates_truncScheme⟩ }
  conormal_rank_one r s hs := ga_conormal_rank_one k r s hs

end FormalGroupGa

end

end GaModel

/-- `Ĝ_a` over `Spec ℚ` is a formal group. Its sheaf is `U ↦ {f ∈ Γ(U, O_U) | D(f) = ∅}`,
the locally nilpotent functions under addition, pointed at `0` (`GaModel.gaSheaf`); its
neighbourhoods are `Spec ℚ[x]/(x)^{n+1}` and `ω` has rank `1`. -/
theorem FormalGroup.exists_sheaf_eq_gaSheaf :
    ∃ G : (Spec (CommRingCat.of ℚ)).FormalGroup, G.sheaf = GaModel.gaSheaf (Spec (.of ℚ)) :=
  ⟨GaModel.formalGroup_ga ℚ, rfl⟩

/-- Non-degenerate: `q^*Ω_{G/S} = lim_n q_*Ω_{Xₙ/S}` of the formal line over `Spec ℚ`
(`Xₙ = Spec ℚ[x]/(x)^{n+1}`) is not zero: the `dxₙ` form a cone from `O_S`, and at `n = 1` the map
induced by `b ↦ b − (q ≫ e)^* b` sends `dx` to `x ≠ 0` in `q_*O_{X₁}`. -/
theorem qOmega_formalLine_ne_zero :
    ¬ IsZero (PushforwardDifferentialsSystem.lim (GaModel.zeroSection ℚ)
      (GaModel.truncRepresentableBy ℚ)) :=
  GaModel.qOmega_formalLine_ne_zero' ℚ

/-- Non-degenerate: `q_*Ω_{(G ×_S G)/G} = lim_n q_*Ω_{(Xₙ ×_S Xₙ)/Xₙ}` of the formal line over
`Spec ℚ` is not zero: the `dyₙ` (`y = pr₂^* x`) form a cone from `O_S`, and at `n = 1` the map
induced by `b ↦ u^* b − v^* b` (`u = (𝟙, 𝟙)`, `v = (𝟙, q ≫ e)`) sends `dy` to `x ≠ 0`. -/
theorem qOmegaFst_formalLine_ne_zero :
    ¬ IsZero (PushforwardFstDifferentialsSystem.lim (GaModel.zeroSection ℚ)
      (GaModel.truncRepresentableBy ℚ)) :=
  GaModel.qOmegaFst_formalLine_ne_zero' ℚ

end AlgebraicGeometry.Scheme

