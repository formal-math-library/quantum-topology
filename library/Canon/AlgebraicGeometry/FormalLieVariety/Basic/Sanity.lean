import Canon.AlgebraicGeometry.FormalLieVariety.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme

attribute [local instance] Over.cartesianMonoidalCategory

/-- The identity `S → S` has local coordinates of every order, with no coordinates (`t = 0`). -/
theorem hasLocalCoordinates_id (S : Scheme.{u}) (n : ℕ) :
    AlgebraicGeometry.Scheme.Hom.HasLocalCoordinates (𝟙 S) (𝟙 S) n := by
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

/-- The infinitesimal neighbourhoods `Xₙ` of a formal Lie variety are represented by schemes
quasi-compact over `S` (they are affine over `S`). -/
theorem IsFormalLieVariety.exists_quasiCompact {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    {e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y} (h : IsFormalLieVariety e) :
    ∃ T : ℕ → Over S, (∀ n, Nonempty
      (((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))) ∧
      ∀ n, QuasiCompact (T n).hom := by
  obtain ⟨T, r, s, hs, haff, -, -, -⟩ := h.exists_rep
  exact ⟨T, fun n => ⟨r n⟩, fun n => have := haff n; inferInstance⟩

/-- The constant presheaf `Bool` on schemes over `S`. -/
abbrev boolPresheaf (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ Type u := (Functor.const _).obj (ULift Bool)

/-- Its section `false`. -/
def boolFalse (S : Scheme.{u}) : yoneda.obj (Over.mk (𝟙 S)) ⟶ boolPresheaf S where
  app _ := TypeCat.ofHom fun _ => ULift.up false
  naturality _ _ _ := by ext; rfl

/-- For the constant presheaf `Bool` pointed at `false`, the tangent vector `true` is not in
`Lie(X/S)`: `Lie(X/S)` is cut out by restricting to `e` along `ε ↦ 0`. -/
theorem not_mem_lieAlgebra_boolFalse {S : Scheme.{u}} (U : (Over S)ᵒᵖ) :
    (ULift.up true : (relTangent (boolPresheaf S)).obj U) ∉ (lieAlgebra (boolFalse S)).obj U := by
  rintro ⟨g, hg⟩
  exact absurd (congrArg ULift.down hg) Bool.false_ne_true

/-- The zero section `U → U[ε]` splits the projection `U[ε] → U`: `Tan_{X/S} → X` is a retraction
of `X → Tan_{X/S}`. -/
theorem relTangent.proj_map_fst {S : Scheme.{u}} (Y : (Over S)ᵒᵖ ⥤ Type u) (U : (Over S)ᵒᵖ)
    (x : Y.obj U) :
    (relTangent.proj Y).app U (Y.map (CartesianMonoidalCategory.fst U.unop (dualNumbers S)).op x) =
      x := by
  have h : dualNumbersι U.unop ≫ CartesianMonoidalCategory.fst U.unop (dualNumbers S) = 𝟙 _ := by
    simp only [dualNumbersι, Over.mk_left, AlgHom.toRingHom_eq_coe, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.rightUnitor_inv_fst]
  change Y.map (dualNumbersι U.unop).op (Y.map _ x) = x
  rw [← Functor.map_comp_apply, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- `Lie(X/S) = (Tan_{X/S})₀ ⊆ (Tan_{X/S})ₙ`: `S ⊆ Xₙ`. -/
theorem lieAlgebra_le_tangentInfinitesimalPart {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (n : ℕ) :
    lieAlgebra e ≤ tangentInfinitesimalPart e n := by
  intro U t ht
  have key : ∀ (V : (Over S)ᵒᵖ) (a : Y.obj V), a ∈ (Subfunctor.range e).obj V →
      a ∈ ((Subfunctor.range e).infinitesimalNeighborhood n).obj V := by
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
  exact key U _ ht

/-- For `X = S` with `e = 𝟙`, every tangent vector lies over `e`: `Lie(S/S) = Tan_{S/S}`. -/
theorem lieAlgebra_id_eq_top (S : Scheme.{u}) :
    lieAlgebra (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) = ⊤ :=
  eq_top_iff.2 fun U t _ => ⟨(relTangent.proj _).app U t, rfl⟩

/-- `Inf^n_S(Z) ⊆ Inf^{n+1}_S(Z)`: an ideal with `J^{n+1} = 0` has `J^{n+2} = 0`. -/
theorem infinitesimalNeighborhood_le_succ {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (Z : Subfunctor Y) (n : ℕ) :
    Z.infinitesimalNeighborhood n ≤ Z.infinitesimalNeighborhood (n + 1) :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h =>
    ⟨GrothendieckTopology.superset_covering _ (Sieve.generate_mono fun _ _ ⟨J, hJ, hJa⟩ =>
      ⟨J, by rw [pow_succ, hJ, bot_eq_zero, zero_mul], hJa⟩) h, le_rfl⟩

/-- `(Tan_{X/S})ₙ ⊆ (Tan_{X/S})_{n+1}`, from `Xₙ ⊆ X_{n+1}`. -/
theorem tangentInfinitesimalPart_le_succ {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (n : ℕ) :
    tangentInfinitesimalPart e n ≤ tangentInfinitesimalPart e (n + 1) :=
  fun _ _ ht => infinitesimalNeighborhood_le_succ _ n _ ht

/-- For `X = S` with `e = 𝟙`, `(Tan_{S/S})ₙ = Tan_{S/S}` for every `n`. -/
theorem tangentInfinitesimalPart_id_eq_top (S : Scheme.{u}) (n : ℕ) :
    tangentInfinitesimalPart (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) n = ⊤ :=
  eq_top_iff.2 ((lieAlgebra_id_eq_top S).symm.le.trans
    (lieAlgebra_le_tangentInfinitesimalPart _ n))

/-- The empty sieve does not cover a nonempty scheme in the fpqc topology: an fpqc covering
family is jointly surjective. -/
theorem bot_not_mem_fpqcTopology {X : Scheme.{u}} [Nonempty X] :
    (⊥ : Sieve X) ∉ Scheme.fpqcTopology X := by
  intro h
  obtain ⟨R, hR, hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp h
  obtain ⟨𝒰, -, rfl⟩ := (mem_propQCPrecoverage_iff_exists_quasiCompactCover (P := @Flat)).mp hR
  obtain ⟨i, -⟩ := ((presieve₀_mem_precoverage_iff _).1 𝒰.mem₀).1 (Classical.arbitrary X)
  exact hle _ _ (𝒰.presieve₀_f i)

/-- For the constant presheaf `Bool` pointed at `false` and `U` nonempty, the tangent vector `true`
is not in `(Tan_{X/S})ₙ(U)` for any `n`: its projection `true` lies in `Inf^n_S({false})` only
over a scheme covered by the empty sieve, that is an empty one. -/
theorem not_mem_tangentInfinitesimalPart_boolFalse {S : Scheme.{u}} (U : (Over S)ᵒᵖ)
    [Nonempty U.unop.left] (n : ℕ) :
    (ULift.up true : (relTangent (boolPresheaf S)).obj U) ∉
      (tangentInfinitesimalPart (boolFalse S) n).obj U := by
  intro h
  change ULift.up true ∈ ((Subfunctor.range (boolFalse S)).infinitesimalNeighborhood n).obj U at h
  simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨V, a, hcov, f, hf⟩ := h
  have : Nonempty V.unop.left := ⟨f.unop.left (Classical.arbitrary _)⟩
  obtain rfl : a = ULift.up true := hf
  refine bot_not_mem_fpqcTopology (X := V.unop.left) ?_
  rw [← (Sieve.overEquiv V.unop).map_bot, ← GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_ hcov
  rintro W g ⟨W', g', g'', ⟨J, -, y, hy⟩, -⟩
  exact absurd (congrArg ULift.down hy) Bool.false_ne_true

/-- `(Ω)_j` relative to `π = 𝟙 S` vanishes, since `Ω_{S/S} = 0`. -/
theorem restrictedDifferentials_id_isZero {S T' : Scheme.{u}} (j : T' ⟶ S) (p : T' ⟶ S)
    (h : j ≫ 𝟙 S = p) : IsZero (j.restrictedDifferentials (𝟙 S) p h) := by
  have := (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 _)
    (R := ((TopologicalSpace.Opens.map p.base).op ⋙ T'.presheaf) ⋙ forget₂ CommRingCat RingCat)
    (Functor.whiskerRight (j.pushforwardRingMap (𝟙 S) p h)
      (forget₂ CommRingCat RingCat))).isLeftAdjoint
  unfold Hom.restrictedDifferentials
  refine Functor.map_isZero _ ?_
  rw [IsZero.iff_id_eq_zero]
  refine PresheafOfModules.hom_ext fun U => ?_
  exact ModuleCat.hom_ext (LinearMap.ext fun _ =>
    @Subsingleton.elim _ (KaehlerDifferential.subsingleton_of_surjective _ _ fun b => ⟨b, rfl⟩) _ _)

/-- The sheafification of `(Ω)_j` relative to `π = 𝟙 S` vanishes. -/
theorem restrictedDifferentialsSheaf_id_isZero {S T' : Scheme.{u}} (j : T' ⟶ S) (p : T' ⟶ S)
    (h : j ≫ 𝟙 S = p) : IsZero (j.restrictedDifferentialsSheaf (𝟙 S) p h) := by
  have := (PresheafOfModules.sheafificationAdjunction.{u}
    (J := Opens.grothendieckTopology S)
    (𝟙 (((TopologicalSpace.Opens.map p.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology S)
      (Opens.grothendieckTopology T')).obj T'.ringCatSheaf).obj)).isLeftAdjoint
  exact Functor.map_isZero _ (restrictedDifferentials_id_isZero j p h)

/-- `(Ω_{X/S})ₙ` receives every `O_S`-derivation of `O_{X_{n+1}}` into an `O_{Xₙ}`-module, and
distinct derivations give distinct maps out of it: two distinct derivations of
`(T (n+1)).hom_* O` over `O_S` into a sheaf `M` of `(T n).hom_* O`-modules force
`(Ω_{X/S})ₙ ≠ 0`. -/
theorem not_isZero_restrictedDifferentialsOfSection_of_derivation {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _)) (n : ℕ)
    (M : SheafOfModules.{u} (((TopologicalSpace.Opens.map (T n).hom.base).sheafPushforwardContinuous
      RingCat.{u} (Opens.grothendieckTopology S)
      (Opens.grothendieckTopology (T n).left)).obj (T n).left.ringCatSheaf))
    (d d' : ((PresheafOfModules.pushforward.{u} (F := 𝟭 _)
      (R := ((TopologicalSpace.Opens.map (T n).hom.base).op ⋙ (T n).left.presheaf) ⋙
        forget₂ CommRingCat RingCat) (Functor.whiskerRight
      ((infinitesimalInclusionOfSection e r n).left.pushforwardRingMap (T (n + 1)).hom (T n).hom
        (Over.w _)) (forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 _)).obj M.val)).Derivation' (T (n + 1)).hom.c)
    (hd : d ≠ d') : ¬ IsZero (restrictedDifferentialsOfSection e r s hs n) := by
  intro hZ
  apply hd
  let u := PresheafOfModules.DifferentialsConstruction.isUniversal' (T (n + 1)).hom.c
  let adjP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 _)
    (R := ((TopologicalSpace.Opens.map (T n).hom.base).op ⋙ (T n).left.presheaf) ⋙
      forget₂ CommRingCat RingCat) (Functor.whiskerRight
      ((infinitesimalInclusionOfSection e r n).left.pushforwardRingMap (T (n + 1)).hom (T n).hom
        (Over.w _)) (forget₂ CommRingCat RingCat))
  let adjS := PresheafOfModules.sheafificationAdjunction.{u}
    (J := Opens.grothendieckTopology S) (𝟙 (((TopologicalSpace.Opens.map
      (T n).hom.base).sheafPushforwardContinuous RingCat.{u} (Opens.grothendieckTopology S)
      (Opens.grothendieckTopology (T n).left)).obj (T n).left.ringCatSheaf).obj)
  have h1 : u.desc d = u.desc d' :=
    (adjP.homEquiv _ _).symm.injective ((adjS.homEquiv _ M).symm.injective
      (hZ.eq_of_src ((adjS.homEquiv _ M).symm ((adjP.homEquiv _ _).symm (u.desc d)))
        ((adjS.homEquiv _ M).symm ((adjP.homEquiv _ _).symm (u.desc d')))))
  exact (u.fac d).symm.trans ((congrArg _ h1).trans (u.fac d'))

section

open TopologicalSpace

/-- Generating sections with invertible `π`, pushed along an isomorphism, have invertible `π`. -/
theorem formalLieVariety_isIso_ofEpi_π {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (σ : M.GeneratingSections) [IsIso σ.π]
    (p : M ⟶ N) [IsIso p] : IsIso (σ.ofEpi p).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' ‹_› ‹_›

/-- Finitely many generating sections stay finitely many when pushed along an epimorphism. -/
theorem isFiniteType_ofEpi {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (σ : M.GeneratingSections)
    [Finite σ.I] (p : M ⟶ N) [Epi p] : (σ.ofEpi p).IsFiniteType :=
  ⟨‹Finite σ.I›⟩

/-- A sheaf of modules isomorphic to a free module of finite rank is locally free of finite
type (helper; the generators of the free module, transported along the isomorphism). -/
theorem isLocallyFree_and_isFiniteType_of_iso_free {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {M : SheafOfModules.{u} R}
    (I : Type u) [Finite I] (e : SheafOfModules.free (R := R) I ≅ M) :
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
    exact formalLieVariety_isIso_ofEpi_π (q0.generators x) (e.hom.over (q0.X x))
  have h2 : q.IsFiniteType := by
    constructor
    intro x
    have : Finite (q0.generators x).I := (inferInstance : Finite I)
    exact isFiniteType_ofEpi (q0.generators x) (e.hom.over (q0.X x))
  refine ⟨q.isLocallyFree, ?_⟩
  constructor
  refine ⟨q.shrink.{u}, ?_⟩
  constructor
  intro x
  exact h2.isFiniteType _

end

/-- The free module on no generators is zero. -/
theorem isZero_sheafOfModulesFree_pEmpty (X : Scheme.{u}) :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]
  exact (SheafOfModules.free _).freeHomEquiv.injective (funext fun i => i.elim)

/-- The ideal sheaf of `⊥` is zero. -/
theorem isZero_idealModule_bot' (X : Scheme.{u}) :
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

/-- The range of `e` lies in each `Inf^n`. -/
theorem range_le_infinitesimalNeighborhood' {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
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

/-- For `X = S`, `e = 𝟙`, `Inf^n_S(S)` is represented by `S` itself. -/
def selfInfRepresentableBy (S : Scheme.{u}) (n : ℕ) :
    ((Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
      n).toFunctor.RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv :=
    { toFun := fun f => ⟨f, range_le_infinitesimalNeighborhood' _ n _ ⟨f, rfl⟩⟩
      invFun := fun a => a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_comp := fun _ _ => rfl

/-- For `X = S` with `e = 𝟙`, `(Ω_{S/S})ₙ = 0` for every `n`: `Ω_{S/S} = 0`. -/
theorem restrictedDifferentialsOfSection_self_isZero (S : Scheme.{u}) (n : ℕ) :
    IsZero (restrictedDifferentialsOfSection (𝟙 (yoneda.obj (Over.mk (𝟙 S))))
      (selfInfRepresentableBy S) (fun _ => 𝟙 _) (fun _ => rfl) n) :=
  restrictedDifferentialsSheaf_id_isZero _ _ _

/-- The degenerate formal Lie variety: `X = S` with `e = 𝟙` (no coordinates, `ω_e = 0`). -/
private theorem isFormalLieVariety_self (S : Scheme.{u}) :
    IsFormalLieVariety (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) where
  isIndInfinitesimal U a := by
    have h1 : (⨆ n, (Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
        n).sieveOfSection a (𝟙 U.unop) := by
      show (yoneda.obj (Over.mk (𝟙 S))).map (𝟙 U.unop).op a ∈ _
      rw [op_id, CategoryTheory.Functor.map_id, Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨0, range_le_infinitesimalNeighborhood' _ 0 U ⟨a, rfl⟩⟩
    rw [Sieve.id_mem_iff_eq_top.mp h1]
    exact (Scheme.fpqcTopology.over S).top_mem _
  exists_rep := by
    have hz : IsZero (Hom.conormalSheaf (𝟙 S)) := by
      unfold Hom.conormalSheaf
      rw [Hom.ker_eq_bot_of_isIso]
      exact Functor.map_isZero _ (isZero_idealModule_bot' S)
    obtain ⟨h1, h2⟩ := isLocallyFree_and_isFiniteType_of_iso_free (R := S.ringCatSheaf)
      PEmpty.{u + 1} ((isZero_sheafOfModulesFree_pEmpty S).iso hz)
    exact ⟨fun _ => Over.mk (𝟙 S), selfInfRepresentableBy S, fun _ => 𝟙 _, fun _ => rfl,
      fun _ => (inferInstance : IsAffineHom (𝟙 S)), h1, h2, fun n => hasLocalCoordinates_id S n⟩

/-- The degenerate formal Lie variety over `Spec ℤ`: `X = S`, `e = 𝟙`, `t = 0` (`ω_e = 0`). It
shows the fields of `IsFormalLieVariety` jointly satisfiable; it is not the formal line. -/
theorem isFormalLieVariety_specInt :
    IsFormalLieVariety (𝟙 (yoneda.obj (Over.mk (𝟙 (Spec (.of (ULift.{u} ℤ))))))) :=
  isFormalLieVariety_self _

/-- A section of a presheaf of singletons is a formal Lie variety: every `Xₙ` is `S` itself. -/
theorem isFormalLieVariety_of_subsingleton {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) (hY : ∀ U, Subsingleton (Y.obj U)) :
    IsFormalLieVariety e := by
  have hinf : ∀ n (U : (Over S)ᵒᵖ) (a : Y.obj U),
      a ∈ ((Subfunctor.range e).infinitesimalNeighborhood n).obj U := fun n U a =>
    range_le_infinitesimalNeighborhood' e n U
      ⟨Over.homMk U.unop.hom (Category.comp_id _), (hY U).elim _ _⟩
  let r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (Over.mk (𝟙 S)) := fun n =>
    { homEquiv := fun {V} =>
        { toFun := fun f => ⟨e.app _ f, hinf n _ _⟩
          invFun := fun _ => Over.homMk V.hom (Category.comp_id _)
          left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
          right_inv := fun _ => Subtype.ext ((hY _).elim _ _) }
      homEquiv_comp := fun _ _ => Subtype.ext ((hY _).elim _ _) }
  refine ⟨fun U a => ?_, ?_⟩
  · have h1 : (⨆ n, (Subfunctor.range e).infinitesimalNeighborhood n).sieveOfSection a
        (𝟙 U.unop) := by
      show Y.map (𝟙 U.unop).op a ∈ _
      rw [op_id, CategoryTheory.Functor.map_id, Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨0, hinf 0 U _⟩
    rw [Sieve.id_mem_iff_eq_top.mp h1]
    exact (Scheme.fpqcTopology.over S).top_mem _
  · have hz : IsZero (Hom.conormalSheaf (𝟙 S)) := by
      unfold Hom.conormalSheaf
      rw [Hom.ker_eq_bot_of_isIso]
      exact Functor.map_isZero _ (isZero_idealModule_bot' S)
    obtain ⟨h1, h2⟩ := isLocallyFree_and_isFiniteType_of_iso_free (R := S.ringCatSheaf)
      PEmpty.{u + 1} ((isZero_sheafOfModulesFree_pEmpty S).iso hz)
    exact ⟨fun _ => Over.mk (𝟙 S), r, fun _ => 𝟙 _, fun _ => (hY _).elim _ _,
      fun _ => (inferInstance : IsAffineHom (𝟙 S)), h1, h2, fun n => hasLocalCoordinates_id S n⟩

/-- The one-point pointed set is terminal. -/
def isTerminalPointedPUnit : IsTerminal (Pointed.of PUnit.unit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => PUnit.unit, rfl⟩)
    fun _ _ => Pointed.Hom.ext (funext fun _ => rfl)

/-- Rings with a nonzero nilpotent, all of whose nilpotents square to zero. -/
def NilpotentsSquareZero (A : Type*) [CommRing A] : Prop :=
  (∃ a : A, IsNilpotent a ∧ a ≠ 0) ∧ ∀ a : A, IsNilpotent a → a ^ 2 = 0

/-- The property transports along ring isomorphisms. -/
theorem NilpotentsSquareZero.of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (h : NilpotentsSquareZero A) : NilpotentsSquareZero B := by
  obtain ⟨⟨a, ha, ha0⟩, h2⟩ := h
  refine ⟨⟨f a, ha.map f, by simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using ha0⟩,
    fun b hb => ?_⟩
  have := h2 (f.symm b) (hb.map f.symm)
  simpa only [map_pow, RingEquiv.apply_symm_apply, map_zero] using congrArg f this

/-- `k[ε]` has the nonzero nilpotent `ε`, and `(a + bε)` nilpotent forces `a = 0`. -/
theorem nilpotentsSquareZero_dualNumber (k : Type*) [Field k] :
    NilpotentsSquareZero (DualNumber k) := by
  refine ⟨⟨DualNumber.eps, ⟨2, by simp only [pow_two, DualNumber.eps_mul_eps]⟩, fun h => by
    simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero] using
      congrArg TrivSqZeroExt.snd h⟩, fun a ha => ?_⟩
  have h0 : a.fst = 0 := (ha.map (TrivSqZeroExt.fstHom k k k)).eq_zero
  have : a = TrivSqZeroExt.inr a.snd := TrivSqZeroExt.ext h0 rfl
  rw [this, pow_two, TrivSqZeroExt.inr_mul_inr]

/-- `A[x₁, …, x_t]/(x)³` over a reduced nontrivial `A` fails it: for `t = 0` it is `A`, reduced;
for `t ≥ 1`, `x₁` is nilpotent with `x₁² ≠ 0`. -/
theorem not_nilpotentsSquareZero_quotient (R : Type*) [CommRing R] [_root_.IsReduced R]
    [Nontrivial R] (t : ℕ) : ¬ NilpotentsSquareZero (MvPolynomial (Fin t) R ⧸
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

/-- Over a field `k`, a section of a scheme `T` with `Γ(T) ≅ k[ε]` has no local coordinates of
order 2: `k[ε]` is not `Γ(U)[x₁, …, x_t]/(x)³` for any `t` (condition (3) fails at `X₂`). -/
theorem not_hasLocalCoordinates_two {k : Type u} [Field k] {T : Scheme.{u}}
    (s : Spec (.of k) ⟶ T) (π : T ⟶ Spec (.of k))
    (e : Γ(T, ⊤) ≅ CommRingCat.of (DualNumber k)) : ¬ s.HasLocalCoordinates π 2 := by
  intro h
  obtain ⟨⟨U, hU⟩, hxU, t, ψ, -, -, -⟩ := h (default : PrimeSpectrum k)
  obtain rfl : U = ⊤ := eq_top_iff.2 fun y _ => Subsingleton.elim (α := PrimeSpectrum k) _ y ▸ hxU
  let g := (ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have : _root_.IsReduced Γ(Spec (.of k), ⊤) := isReduced_of_injective g g.injective
  have : Nontrivial Γ(Spec (.of k), ⊤) := g.symm.injective.nontrivial
  exact not_nilpotentsSquareZero_quotient Γ(Spec (.of k), ⊤) t
    (NilpotentsSquareZero.of_ringEquiv (ψ ≪≫ e).commRingCatIsoToRingEquiv.symm
      (nilpotentsSquareZero_dualNumber k))

/-- A section `e` over `Spec k` whose `X₂ = Inf²_S(X)` is represented by `Spec k[ε]` is not a
formal Lie variety: `X₂` has no local coordinates (condition (3)). This is the case of
`X = Spec k[ε]` with its zero section, where `X₂ = X₁ = X`. -/
theorem not_isFormalLieVariety_of_representableBy {k : Type u} [Field k]
    {Y : (Over (Spec (.of k)))ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 (Spec (.of k)))) ⟶ Y)
    (r : ((Subfunctor.range e).infinitesimalNeighborhood 2).toFunctor.RepresentableBy
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))))) :
    ¬ IsFormalLieVariety e := by
  rintro ⟨-, T, r', s, -, -, -, -, hloc⟩
  exact not_hasLocalCoordinates_two (s 2).left (T 2).hom
    ((Scheme.Γ.mapIso ((Over.forget _).mapIso ((r' 2).uniqueUpToIso r)).op).symm ≪≫
      ΓSpecIso _) (hloc 2)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- Over a fixed scheme `S`, a morphism `(𝟙, ψ)` of `∫ᶜ` (pointed fpqc sheaves over schemes) is a
morphism of `M_flv` exactly when `ψ : X → X'` is an isomorphism of sheaves: the fibre of `M_flv`
over `S` is a groupoid. -/
theorem ModuliFormalLieVariety.fiberIsIso_ι_map_iff {S : Scheme.{u}}
    {X X' : (Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).obj ⟨op S⟩} (ψ : X ⟶ X') :
    ModuliFormalLieVariety.fiberIsIso
      ((Pseudofunctor.CoGrothendieck.ι (Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}) S).map
        ψ) ↔
      IsIso ψ := by
  let e := (Cat.Hom.toNatIso ((Scheme.fpqcTopology.pseudofunctorOver Pointed.{u}).mapId
    ⟨op S⟩)).app X'
  change IsIso (ψ ≫ e.inv) ↔ IsIso ψ
  refine ⟨fun h => ?_, fun h => IsIso.comp_isIso' h inferInstance⟩
  rw [show ψ = (ψ ≫ e.inv) ≫ e.hom by
    simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]]
  exact IsIso.comp_isIso' h inferInstance

/-- `M_flv` is non-empty: over `S = Spec ℤ`, the constant one-point pointed fpqc sheaf is the
degenerate formal Lie variety `X = S`. -/
theorem ModuliFormalLieVariety.nonempty : Nonempty ModuliFormalLieVariety.{u} :=
  ⟨⟨⟨⟨Spec (.of (ULift.{u} ℤ)), ⟨(Functor.const _).obj (Pointed.of PUnit.unit.{u + 1}),
      Presheaf.isSheaf_of_isTerminal _ Scheme.isTerminalPointedPUnit⟩⟩⟩,
    Scheme.isFormalLieVariety_of_subsingleton _ fun _ => inferInstanceAs (Subsingleton PUnit)⟩⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.FormalLinePrep

open Scheme

noncomputable section

variable (k : Type) [Field k]

/-- The base `S = Spec k`. -/
abbrev base : Scheme.{0} := Spec (CommRingCat.of k)

/-- The formal line over `Spec k`: `U ↦ {f ∈ Γ(U, O_U) | f nilpotent}`. -/
def formalLine : (Over (base k))ᵒᵖ ⥤ Type where
  obj U := {f : Γ(U.unop.left, ⊤) // IsNilpotent f}
  map g := TypeCat.ofHom fun f => ⟨g.unop.left.appTop.hom f.1, f.2.map _⟩
  map_id U := by
    ext f
    simp
  map_comp f g := by
    ext a
    simp
    rfl

/-- The zero section `e = 0` of the formal line. -/
def zeroSection : yoneda.obj (Over.mk (𝟙 (base k))) ⟶ formalLine k where
  app _ := TypeCat.ofHom fun _ => ⟨0, IsNilpotent.zero⟩
  naturality _ _ _ := by
    ext
    simp [formalLine]

/-- A section of an ideal sheaf's subscheme vanishes iff it lies in the ideal on every affine. -/
theorem subschemeι_app_eq_zero_iff {Y : Scheme.{0}} (A : Y.IdealSheafData) (U : Y.Opens)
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
theorem eq_zero_of_forall_affine {X : Scheme.{0}} (x : Γ(X, ⊤))
    (h : ∀ V : X.affineOpens, X.presheaf.map (homOfLE le_top : (V : X.Opens) ⟶ ⊤).op x = 0) :
    x = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun z hz => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  change X.presheaf.germ _ z hz _ = X.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) z hzV, h ⟨V, hV⟩]
  simp only [map_zero]

/-- The structure presheaf `U ↦ Γ(U, O_U)` is separated for the fpqc topology over `X`. -/
theorem eq_zero_of_mem_fpqc {X : Scheme.{0}} {U : Over X} {R : Sieve U}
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
    · simp [φ]
    · simp [φ, hc]
  have := congrArg (fun s => ((Scheme.ΓSpecIso B).inv ≫ s.appTop).hom Polynomial.X) key
  simp only [ht, φ, CommRingCat.hom_ofHom] at this
  exact (Polynomial.eval₂_X _ c).symm.trans (this.trans (Polynomial.eval₂_X _ 0))

variable {k}

theorem mem_range_zeroSection {U : (Over (base k))ᵒᵖ} (a : (formalLine k).obj U) :
    a ∈ (Subfunctor.range (zeroSection k)).obj U ↔ a.1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ha
    exact ⟨Over.homMk U.unop.hom (by simp), Subtype.ext ha.symm⟩

theorem formalLine_map_coe {U V : (Over (base k))ᵒᵖ} (g : U ⟶ V) (a : (formalLine k).obj U) :
    ((formalLine k).map g a).1 = g.unop.left.appTop.hom a.1 := rfl

/-- `Xₙ = Inf^n_S(X)` of the formal line is `{f | f^{n+1} = 0}`. -/
theorem mem_infinitesimalNeighborhood_iff (n : ℕ) {U : (Over (base k))ᵒᵖ}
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

/-- In one variable, `(x₁, …, x_t) = (x)`. -/
theorem span_range_X_eq (R : Type) [CommRing R] :
    Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin 1))) =
      Ideal.span {MvPolynomial.X 0} := by
  rw [Set.range_unique]
  rfl

variable (k)

/-- `k[x]/(x)^{n+1}`, the coordinate ring of `Xₙ`. -/
abbrev truncRing (n : ℕ) : Type :=
  MvPolynomial (Fin 1) k ⧸ Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ^ (n + 1)

/-- `k → k[x]/(x)^{n+1}`. -/
def truncAlg (n : ℕ) : CommRingCat.of k ⟶ CommRingCat.of (truncRing k n) :=
  CommRingCat.ofHom (algebraMap k _)

/-- `Xₙ = Spec k[x]/(x)^{n+1}` over `Spec k`. -/
abbrev truncScheme (n : ℕ) : Over (base k) := Over.mk (Spec.map (truncAlg k n))

/-- The coordinate `x ∈ k[x]/(x)^{n+1}`. -/
def xbar (n : ℕ) : truncRing k n := Ideal.Quotient.mk _ (MvPolynomial.X 0)

theorem span_X_le_ker :
    Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ≤
      RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 1)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

/-- The augmentation `x ↦ 0`. -/
def aug (n : ℕ) : truncRing k n →+* k :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff fun _ ha =>
    RingHom.mem_ker.mp (span_X_le_ker k (Ideal.pow_le_self n.succ_ne_zero ha))

theorem xbar_pow (n : ℕ) : xbar k n ^ (n + 1) = 0 := by
  rw [xbar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) _

theorem aug_algebraMap (n : ℕ) (c : k) : aug k n (algebraMap k _ c) = c := by
  change aug k n (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
  rw [aug, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_C]

theorem aug_xbar (n : ℕ) : aug k n (xbar k n) = 0 := by
  rw [aug, xbar, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_X]

/-- The zero section `S → Xₙ`, `x ↦ 0`. -/
def zeroPt (n : ℕ) : Over.mk (𝟙 (base k)) ⟶ truncScheme k n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aug k n))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact aug_algebraMap k n c)

variable {k}

/-- The point of `Xₙ` given by `g : U → Xₙ`: the pullback of `x`. -/
def ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) : Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv ≫ g.left.appTop).hom (xbar k n)

theorem ptOf_pow {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    ptOf g ^ (n + 1) = 0 := by
  rw [ptOf, ← map_pow, xbar_pow, map_zero]

/-- `k → Γ(U, O_U)` for `U` over `Spec k`. -/
def structHom (U : Over (base k)) : k →+* Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop).hom

/-- `k[x]/(x)^{n+1} → Γ(U, O_U)`, `x ↦ b`, for `b^{n+1} = 0`. -/
def evalHom {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    truncRing k n →+* Γ(U.left, ⊤) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (structHom U) fun _ => b) fun p hp => by
    rw [span_range_X_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [hb]

theorem truncAlg_comp_appTop {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    truncAlg k n ≫ (Scheme.ΓSpecIso _).inv ≫ g.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
  congr 2
  exact Over.w g

/-- The morphism `U → Xₙ` with `x ↦ b`. -/
def homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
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
    simp [evalHom])

theorem appTop_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    (Scheme.ΓSpecIso _).inv ≫ (homOfPt U b hb).left.appTop = CommRingCat.ofHom (evalHom U b hb) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

theorem ptOf_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    ptOf (homOfPt U b hb) = b := by
  rw [ptOf, appTop_homOfPt]
  simp [evalHom, xbar]

theorem homOfPt_ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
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
    simp [evalHom, ptOf, xbar]

variable (k) in
/-- `Xₙ = Inf^n_S(X)` of the formal line is represented by `Spec k[x]/(x)^{n+1}`. -/
def truncRepresentableBy (n : ℕ) :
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
    simp [ptOf]
    rfl

theorem ptOf_zeroPt (n : ℕ) : ptOf (zeroPt k n) = 0 := by
  rw [ptOf]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (aug k n))).appTop).hom _ = 0
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, aug_xbar, map_zero]

theorem homEquiv_zeroPt (n : ℕ) :
    ((truncRepresentableBy k n).homEquiv (zeroPt k n)).1 = (zeroSection k).app _ (𝟙 _) :=
  Subtype.ext (ptOf_zeroPt n)

theorem isIndInfinitesimal_formalLine : IsIndInfinitesimal (zeroSection k) := by
  intro U a
  obtain ⟨m, hm⟩ := a.2
  have h1 : (⨆ n, (Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).sieveOfSection
      a (𝟙 U.unop) := by
    change (formalLine k).map (𝟙 U.unop).op a ∈ _
    rw [op_id, CategoryTheory.Functor.map_id, Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨m, (mem_infinitesimalNeighborhood_iff m a).mpr (by rw [pow_succ, hm, zero_mul])⟩
  rw [Sieve.id_mem_iff_eq_top.mp h1]
  exact (Scheme.fpqcTopology.over (base k)).top_mem _

variable (k) in
/-- `Γ(S, ⊤)[x]/(x)^{n+1} ≃ k[x]/(x)^{n+1}`, through `Γ(Spec k, ⊤) ≅ k`. -/
def coeffEquiv (n : ℕ) :
    (MvPolynomial (Fin 1) Γ(base k, ⊤) ⧸ Ideal.span (Set.range (MvPolynomial.X
      (R := Γ(base k, ⊤)) (σ := Fin 1))) ^ (n + 1)) ≃+* truncRing k n :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin 1)
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv) (by
    rw [span_range_X_eq, span_range_X_eq, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    simp)

section Conormal

variable {X : Scheme.{0}}

variable (X) in
/-- `O_X` as an object of `X.Modules`. -/
abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Multiplication by a global function `r`, an endomorphism of `O_X`. -/
def mulSection (r : Γ(X, ⊤)) : unitMod X ⟶ unitMod X :=
  (SheafOfModules.unitHomEquiv _).symm
    ⟨fun U => (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r : Γ(X, U.unop)), fun {U V} f => by
      change X.presheaf.map f (X.presheaf.map _ r) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl⟩

theorem mulSection_app (r : Γ(X, ⊤)) (U : X.Opensᵒᵖ) (y : Γ(X, U.unop)) :
    (mulSection r).val.app U y = y * X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r := by
  have h1 := SheafOfModules.unitHomEquiv_apply_coe _ (mulSection r) U
  erw [mulSection, Equiv.apply_symm_apply] at h1
  have h2 := ((mulSection r).val.app U).hom.map_smul y (1 : Γ(X, U.unop))
  refine (congrArg _ (mul_one y).symm).trans (h2.trans ?_)
  erw [← h1]
  rfl

theorem res_top_top (r : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op r = r := by
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply]

/-- Maps out of `O_X` agree when they agree on `1 ∈ Γ(X, O_X)`. -/
theorem unit_hom_ext {M : X.Modules} {f g : unitMod X ⟶ M}
    (h : f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
      g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  ext U
  rw [← (M.unitHomEquiv f).property (homOfLE le_top).op,
    ← (M.unitHomEquiv g).property (homOfLE le_top).op]
  exact congrArg _ h

/-- `r` acts by `0` on `f_* M` when `f^♯ r = 0`. -/
theorem mulSection_comp_eq_zero {Y : Scheme.{0}} (f : Y ⟶ X) (r : Γ(X, ⊤))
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

theorem mulSection_comp_mulSection (r s : Γ(X, ⊤)) (h : s * r = 0) :
    mulSection r ≫ mulSection s = 0 := by
  apply unit_hom_ext
  change (mulSection s).val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, mulSection_app, res_top_top, res_top_top, one_mul, mul_comm, h]
  rfl

end Conormal

variable (k)

/-- `T = X₁ = Spec k[x]/(x²)`. -/
abbrev T1 : Scheme.{0} := (truncScheme k 1).left

/-- The zero section `i : S → X₁`. -/
abbrev i1 : base k ⟶ T1 k := (zeroPt k 1).left

/-- `ε = x ∈ Γ(X₁, O)`. -/
def eps : Γ(T1 k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).inv (xbar k 1)

theorem i1_appTop_eps : (i1 k).appTop (eps k) = 0 := ptOf_zeroPt 1

theorem eps_mul_eps : eps k * eps k = 0 := by
  rw [eps, ← map_mul, ← pow_two, xbar_pow, map_zero]

instance : QuasiCompact (i1 k) :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (aug k 1))))

theorem subschemeι_appTop_eps : (i1 k).ker.subschemeι.app ⊤ (eps k) = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [i1_appTop_eps k]
  exact map_zero _

/-- `O_{X₁} → ℐ`, `1 ↦ ε`. -/
def idealπ : unitMod (T1 k) ⟶ (i1 k).ker.idealModule :=
  kernel.lift _ (mulSection (eps k)) (mulSection_comp_eq_zero (i1 k).ker.subschemeι _
    (subschemeι_appTop_eps k) _)

/-- `ℐ ⊆ O_{X₁}`. -/
abbrev idealι : (i1 k).ker.idealModule ⟶ unitMod (T1 k) := kernel.ι _

instance mono_idealι : Mono (idealι k) := inferInstanceAs (Mono (kernel.ι
  (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom)))

theorem idealπ_ι : idealπ k ≫ idealι k = mulSection (eps k) := kernel.lift_ι _ _ _

theorem mulSection_comp_idealπ : mulSection (eps k) ≫ idealπ k = 0 := by
  rw [← cancel_mono (idealι k), Category.assoc, idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ (eps_mul_eps k)

theorem exists_eq_xbar_mul {n : ℕ} (a : truncRing k n) (ha : aug k n a = 0) :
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

theorem aug_eq_zero_of_xbar_mul (a : truncRing k 1) (h : xbar k 1 * a = 0) : aug k 1 a = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [xbar, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, span_range_X_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_two] at h
  obtain ⟨c, rfl⟩ := (mul_dvd_mul_iff_left (MvPolynomial.X_ne_zero (R := k) (0 : Fin 1))).mp h
  rw [aug, Ideal.Quotient.lift_mk, map_mul, MvPolynomial.constantCoeff_X, zero_mul]

instance : Subsingleton (PrimeSpectrum (truncRing k 1)) := by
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

instance : Subsingleton (T1 k) := inferInstanceAs (Subsingleton (PrimeSpectrum (truncRing k 1)))

theorem opens_cases (W : (T1 k).Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set (T1 k)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

theorem app_top_eq_zero_of_subschemeι (x : Γ(T1 k, ⊤))
    (h : (i1 k).ker.subschemeι.app ⊤ x = 0) : (i1 k).app ⊤ x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  convert this using 2
  exact (res_top_top x).symm

theorem aug_hom_eq (x : Γ(T1 k, ⊤)) :
    aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom x) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((i1 k).appTop x) := by
  have := congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (aug k 1)))
  exact this.symm

theorem epi_idealπ : Epi (idealπ k) := by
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

theorem kernel_comp_eq_zero {Z : (T1 k).Modules} (g : unitMod (T1 k) ⟶ Z)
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
def idealIsColimit : IsColimit (CokernelCofork.ofπ (idealπ k) (mulSection_comp_idealπ k)) :=
  haveI := epi_idealπ k
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc (idealπ k) g (kernel_comp_eq_zero k g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi (idealπ k), hm, Abelian.comp_epiDesc])

theorem pullback_map_mulSection :
    (Scheme.Modules.pullback (i1 k)).map (mulSection (eps k)) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero (i1 k) _ (i1_appTop_eps k) _

/-- `i^* O_{X₁} ≅ ω_e = i^* ℐ`: the pullback of the cokernel presentation, whose first map
`i^* ε` vanishes. -/
def conormalIso : (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ≅ (i1 k).conormalSheaf :=
  @asIso _ _ _ _ ((Scheme.Modules.pullback (i1 k)).map (idealπ k))
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ (idealIsColimit k) (Scheme.Modules.pullback (i1 k)))
      (pullback_map_mulSection k))

instance : (TopologicalSpace.Opens.map (i1 k).base).Final := by
  have ho : IsOpenMap (i1 k).base := fun U _ => by
    rcases ((i1 k).base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

/-- `i^* O_{X₁} → O_S`, adjoint to `O_{X₁} → i_* O_S`. -/
def pullbackUnitToUnit : (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ⟶ unitMod (base k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit (i1 k).toRingCatSheafHom)

theorem isIso_pullbackUnitToUnit : IsIso (pullbackUnitToUnit k) := by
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

variable {k} in
/-- Condition (3) on the formal line: `Xₙ = Spec k[x]/(x)^{n+1}` has the local coordinate `x`
over the single affine open `Spec k`, with the zero section at `x = 0`.
Catalogue: ht-def-formal-lie-variety. -/
theorem hasLocalCoordinates_truncScheme (n : ℕ) :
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

/-- Condition (2) on the formal line: `ω_e = i^* ℐ ≅ i^* O_{X₁} ≅ O_S` is free of rank one, so
locally free of finite type. -/
theorem conormal_locallyFree : SheafOfModules.IsLocallyFree (i1 k).conormalSheaf ∧
    SheafOfModules.IsFiniteType (i1 k).conormalSheaf :=
  isLocallyFree_and_isFiniteType_of_iso_free (R := (base k).ringCatSheaf) PUnit
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit k) (isIso_pullbackUnitToUnit k)).symm ≪≫
        conormalIso k)

/-- The formal line `Spf k[[x]]` over `Spec k`, pointed at `0`, is a formal Lie variety:
`Xₙ = Spec k[x]/(x)^{n+1}`, `ω_e ≅ O_S` free of rank one, local coordinate `x`
(Goerss, *Quasi-coherent sheaves on the moduli stack of formal groups*, Remark 1.31).
Catalogue: ht-def-formal-lie-variety. -/
theorem isFormalLieVariety_formalLine : IsFormalLieVariety (zeroSection k) where
  isIndInfinitesimal := isIndInfinitesimal_formalLine
  exists_rep := ⟨truncScheme k, truncRepresentableBy k, zeroPt k, homEquiv_zeroPt,
    fun n => (inferInstance : IsAffineHom (Spec.map (truncAlg k n))),
    (conormal_locallyFree k).1, (conormal_locallyFree k).2, hasLocalCoordinates_truncScheme⟩

end

end AlgebraicGeometry.FormalLinePrep

/-- The formal line `Spf ℚ[[x]]` over `Spec ℚ` with its zero section (Goerss, Remark 1.31,
`A = ℚ`, `t = 1`): a formal Lie variety with `ω_e` free of rank one, `Xₙ = Spec ℚ[x]/(x)^{n+1}`
of length `n + 1` — not the degenerate `X = S`.
Catalogue: ht-def-formal-lie-variety. -/
theorem isFormalLieVariety_formalLineRat_prepWitness :
    AlgebraicGeometry.Scheme.IsFormalLieVariety
      (AlgebraicGeometry.FormalLinePrep.zeroSection ℚ) :=
  AlgebraicGeometry.FormalLinePrep.isFormalLieVariety_formalLine ℚ

namespace AlgebraicGeometry.Scheme

/-- Condition (1) of a formal Lie variety, read through its field `isIndInfinitesimal`: on the
fpqc covering of `U` that the field provides for a section `a ∈ X(U)`, the section lies in some
`Xₙ = Inf^n_S(X)`. A definition without condition (1) has no such covering. -/
theorem IsFormalLieVariety.exists_mem_infinitesimalNeighborhood {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} {e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y} (h : IsFormalLieVariety e)
    (U : (Over S)ᵒᵖ) (a : Y.obj U) {V : Over S} (f : V ⟶ U.unop)
    (hf : (⟨_, h.isIndInfinitesimal U a⟩ : (Scheme.fpqcTopology.over S).Cover U.unop).1 f) :
    ∃ n, Y.map f.op a ∈ ((Subfunctor.range e).infinitesimalNeighborhood n).obj (op V) := by
  have hf' : Y.map f.op a ∈ (⨆ n, (Subfunctor.range e).infinitesimalNeighborhood n).obj (op V) :=
    hf
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hf'
  exact hf'

end AlgebraicGeometry.Scheme

