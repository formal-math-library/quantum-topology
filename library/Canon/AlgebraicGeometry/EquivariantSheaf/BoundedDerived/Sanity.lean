/-
Tests for the bounded derived category of equivariant coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.BoundedDerived
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward.Sanity
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentSubsheaf
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.ProjectiveLineVariety
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.WeightPart
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.GlobalCohomology
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LineBundleCoherent
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LineVariety
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Instances
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Tests for the bounded derived category of equivariant coherent sheaves

Its objects are the finite complexes of coherent sheaves.  Over a point they have finite total
dimension.  On the line with the coordinate of weight one the functions that vanish at the origin
have a non-trivial extension by the sheaf of the origin, which is a map of degree one.  On a smooth
projective variety all cohomology has finite dimension, and on the projective line that of `O(k)` is
the known one.
-/

noncomputable section

namespace FurtherTheory.EquivariantSheaf.BoundedDerivedSanity

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram DerivedCategory Pretriangulated
open CategoryTheory.Linear

section Objects

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

variable (X) in
/-- `D(X)` is Mathlib's bounded derived category of the abelian category of coherent sheaves. -/
theorem boundedDerived_eq : BoundedDerived X = DerivedCategory.Bounded (Coh X) :=
  rfl

/-- **The objects of `D(X)` are the finite complexes of coherent sheaves**, up to isomorphism. -/
theorem exists_complex (K : BoundedDerived X) :
    ∃ (C : CochainComplex (Coh X) ℤ) (a b : ℤ),
      C.IsStrictlyGE a ∧ C.IsStrictlyLE b ∧ Nonempty (K.obj ≅ Q.obj C) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := K.property
  have := ha
  have := hb
  obtain ⟨C, hC, hC', h⟩ := exists_iso_Q_obj_of_isGE_of_isLE K.obj a b
  exact ⟨C, a, b, hC, hC', h⟩

/-- Every finite complex of coherent sheaves is an object of `D(X)`. -/
theorem exists_object (C : CochainComplex (Coh X) ℤ) (a b : ℤ) [C.IsStrictlyGE a]
    [C.IsStrictlyLE b] : ∃ K : BoundedDerived X, K.obj = Q.obj C :=
  ⟨⟨Q.obj C, ⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩, rfl⟩

/-- The cohomology in the degree `n`, as a module. -/
def cohomology (n : ℤ) (K : BoundedDerived X) : X.Modules :=
  ((homologyFunctor _ n).obj K.obj).obj

/-- **The cohomology is bounded on both sides.** -/
theorem exists_isZero_cohomology (K : BoundedDerived X) :
    ∃ a b : ℤ, ∀ n : ℤ, n < a ∨ b < n → IsZero (cohomology n K) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := K.property
  have := ha
  have := hb
  exact ⟨a, b, fun n hn => (isCoherent X).ι.map_isZero (hn.elim
    (fun h => K.obj.isZero_of_isGE a n h) fun h => K.obj.isZero_of_isLE b n h)⟩

end Objects

/-- **Over a point the cohomology has finite total dimension.** -/
theorem finite_point (K : BoundedDerived point) (n : ℤ) :
    (∀ j, Module.Finite ℂ ((cohomology n K).obj.obj (⟨PUnit.unit, j⟩ : point.Site))) ∧
      {j : ℤ | Nontrivial ((cohomology n K).obj.obj (⟨PUnit.unit, j⟩ : point.Site))}.Finite := by
  obtain ⟨h, t, ht⟩ := (isCoherent_point_iff _).1 ((homologyFunctor _ n).obj K.obj).property
  refine ⟨h, t.finite_toSet.subset fun j (hj : Nontrivial _) => ?_⟩
  by_contra hj'
  have h1 := ht j hj'
  have h2 := h j
  have h3 : Subsingleton (pointEquivalence.functor.obj ((homologyFunctor _ n).obj K.obj).obj j) :=
    Module.finrank_zero_iff.1 h1
  exact not_subsingleton_iff_nontrivial.2 hj h3

/-! ### Extensions on the line -/

section Extension

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- An object in the degree `n`. -/
def inDegree (n : ℤ) (F : C) : DerivedCategory.Bounded C :=
  ⟨(singleFunctor C n).obj F, ⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩

/-- A short exact sequence that does not split gives a map of degree one that is not zero. -/
theorem exists_ne_zero_of_not_split {S : ShortComplex C} (hS : S.ShortExact)
    (h : ∀ t : S.X₃ ⟶ S.X₂, t ≫ S.g ≠ 𝟙 _) :
    ∃ f : inDegree 0 S.X₃ ⟶ inDegree (-1) S.X₁, f ≠ 0 := by
  let i := ((singleFunctors C).shiftIso 1 (-1) 0 (by simp)).app S.X₁
  refine ⟨ObjectProperty.homMk (hS.singleδ ≫ i.hom), fun h0 => ?_⟩
  have h1 : hS.singleδ ≫ i.hom = 0 := congrArg (fun f => f.hom) h0
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished (𝟙 _)
    ((Category.id_comp _).trans ((cancel_mono i.hom).1 (h1.trans zero_comp.symm)))
  obtain ⟨t, rfl⟩ := (singleFunctor C 0).map_surjective s
  exact h t ((singleFunctor C 0).map_injective (((singleFunctor C 0).map_comp _ _).trans
    (hs.symm.trans ((singleFunctor C 0).map_id _).symm)))

end Extension

/-- The functions on the line, the constants having the weight `w`. -/
def lineFunctions (w : ℤ) : Coh weightOneLine :=
  ⟨RightModule.corep ℂ (lineAt w), isCoherent_corep_line w⟩

/-- The sheaf of the origin. -/
def originLine : Coh weightOneLine :=
  ⟨originSheaf, isCoherent_originSheaf⟩

/-- Functions that vanish at the origin, functions, and values at the origin. -/
def originSequence : ShortComplex (Coh weightOneLine) where
  X₁ := lineFunctions 1
  X₂ := lineFunctions 0
  X₃ := originLine
  f := ObjectProperty.homMk (RightModule.corepMap ℂ (coordHom 0))
  g := ObjectProperty.homMk (cokernel.π _)
  zero := ObjectProperty.hom_ext _ (cokernel.condition _)

theorem shortExact_originSequence : originSequence.ShortExact :=
  CategoryTheory.ShortExact.reflects_shortExact_of_faithful (isCoherent weightOneLine).ι
    shortExact_originSheaf

/-- A map of functions that kills the coordinate is zero. -/
theorem eq_zero_of_corepMap_comp
    {φ : RightModule.corep ℂ (lineAt 0) ⟶ RightModule.corep ℂ (lineAt 0)}
    (h : RightModule.corepMap ℂ (coordHom 0) ≫ φ = 0) : φ = 0 := by
  have h1 : φ.hom.app (lineAt 1) (coordHom 0 ≫ 𝟙 _) = 0 :=
    congrArg (fun ψ : RightModule.corep ℂ (lineAt 1) ⟶ _ => ψ.hom.app (lineAt 1) (𝟙 _)) h
  have h2 : φ.hom.app (lineAt 1) (𝟙 _ ≫ coordHom 0) = φ.hom.app (lineAt 0) (𝟙 _) ≫ coordHom 0 :=
    congrArg (fun k => k.hom (𝟙 (lineAt 0))) (φ.hom.naturality (coordHom 0))
  rw [Category.id_comp, ← Category.comp_id (coordHom 0), h1, Category.comp_id] at h2
  refine corep_hom_ext (Subtype.ext ?_)
  have h3 : ((φ.hom.app (lineAt 0) (𝟙 _) : lineAt 0 ⟶ lineAt 0).1 * Polynomial.X :
      Polynomial ℂ) = 0 :=
    (Site.compVal_eq (φ.hom.app (lineAt 0) (𝟙 _) : lineAt 0 ⟶ lineAt 0).2.2 (coordHom 0).1
      le_rfl).symm.trans (congrArg Subtype.val h2.symm)
  exact (mul_eq_zero.1 h3).resolve_right Polynomial.X_ne_zero

/-- The coordinate is not a generator. -/
theorem cokernel_π_ne_zero : cokernel.π (RightModule.corepMap ℂ (coordHom 0)) ≠ 0 := fun h => by
  have h1 := shortExact_originSheaf.mono_f
  have h2 : Epi (RightModule.corepMap ℂ (coordHom 0)) := shortExact_originSheaf.exact.epi_f h
  have h3 : IsIso (RightModule.corepMap ℂ (coordHom 0)) := isIso_of_mono_of_epi _
  have h4 := congrArg (fun φ : RightModule.corep ℂ (lineAt 0) ⟶ RightModule.corep ℂ (lineAt 0) =>
    (φ.hom.app (lineAt 0) (𝟙 (lineAt 0)) : lineAt 0 ⟶ lineAt 0).1)
    (IsIso.inv_hom_id (RightModule.corepMap ℂ (coordHom 0)))
  exact Polynomial.not_isUnit_X (.of_mul_eq_one _ ((coordHom_comp_val _).symm.trans h4))

/-- Values at the origin do not lift to functions by a map of sheaves. -/
theorem comp_π_ne_id (t : originSheaf ⟶ RightModule.corep ℂ (lineAt 0)) :
    t ≫ cokernel.π (RightModule.corepMap ℂ (coordHom 0)) ≠ 𝟙 _ := fun h => by
  have h1 : cokernel.π (RightModule.corepMap ℂ (coordHom 0)) ≫ t = 0 :=
    eq_zero_of_corepMap_comp (by rw [cokernel.condition_assoc, zero_comp])
  refine cokernel_π_ne_zero ?_
  rw [← Category.comp_id (cokernel.π _), ← h, ← Category.assoc, h1, zero_comp]

/-- **A map of degree one** goes from the sheaf of the origin to the functions that vanish there,
and it is not zero. -/
theorem exists_hom_ne_zero :
    ∃ f : (inDegree 0 originLine : BoundedDerived weightOneLine) ⟶ inDegree (-1) (lineFunctions 1),
      f ≠ 0 :=
  exists_ne_zero_of_not_split shortExact_originSequence fun t h =>
    comp_π_ne_id t.hom (congrArg (fun f => f.hom) h)

open FurtherNotions.EquivariantSheaf

/-! ### Sheaves in one degree -/

section Single

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

/-- A coherent sheaf in the degree `n`. -/
def sheafIn (n : ℤ) (F : Coh X) : BoundedDerived X :=
  inDegree n F

/-- **Every coherent sheaf is an object**, in any degree, and has itself as cohomology there. -/
theorem nonempty_cohomology_sheafIn_iso (n : ℤ) (F : Coh X) :
    Nonempty (cohomology n (sheafIn n F) ≅ F.obj) :=
  ⟨(isCoherent X).ι.mapIso ((nonempty_homology_singleFunctor_iso F n n).some ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ n F)⟩

/-- It has no cohomology in the other degrees. -/
theorem isZero_cohomology_sheafIn {i n : ℤ} (h : i ≠ n) (F : Coh X) :
    IsZero (cohomology i (sheafIn n F)) :=
  (isCoherent X).ι.map_isZero (h.lt_or_gt.elim
    (fun h => isZero_of_isGE ((singleFunctor _ n).obj F) n i h)
    fun h => isZero_of_isLE ((singleFunctor _ n).obj F) n i h)

/-- **Maps between sheaves in one degree are the maps of sheaves.** -/
theorem nonempty_hom_sheafIn_equiv (n : ℤ) (F G : Coh X) :
    Nonempty ((sheafIn n F ⟶ sheafIn n G) ≃ (F.obj ⟶ G.obj)) :=
  ⟨(bounded X).fullyFaithfulι.homEquiv.trans
    ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor (Coh X) n)).homEquiv.symm.trans
      (isCoherent X).fullyFaithfulι.homEquiv)⟩

/-- **Among the complexes of modules** on the cover `D(X)` consists of those whose cohomology is
bounded and coherent. -/
theorem exists_equivalence_boundedCoherentDerived :
    ∃ e : BoundedDerived X ≌ BoundedCoherentDerived X,
      Nonempty (e.functor ⋙ (isBoundedCoherent X).ι ≅ toModules X) := by
  let F := (isBoundedCoherent X).lift (toModules X) isBoundedCoherent_toModules
  have : F.EssSurj := ⟨fun K => by
    obtain ⟨A, ⟨i⟩⟩ := mem_essImage_toModules K.property
    exact ⟨A, ⟨ObjectProperty.isoMk _ i⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨Iso.refl _⟩⟩

end Single

/-- The sheaf of the origin has no map of sheaves to the functions. -/
theorem eq_zero_of_origin (t : originSheaf ⟶ RightModule.corep ℂ (lineAt 1)) : t = 0 := by
  have := shortExact_originSheaf.mono_f
  let g := RightModule.corepMap ℂ (coordHom 0)
  have h : cokernel.π g ≫ t ≫ g = 0 :=
    eq_zero_of_corepMap_comp (by rw [cokernel.condition_assoc, zero_comp])
  exact (cancel_mono g).1 (((cancel_epi (cokernel.π g)).1 (h.trans comp_zero.symm)).trans
    zero_comp.symm)

/-- **An extension is a map of degree one**: the sheaf of the origin of the line maps to the
functions that vanish there, though no map of sheaves does. -/
theorem exists_extension :
    (∃ f : sheafIn 0 originLine ⟶ sheafIn (-1) (lineFunctions 1), f ≠ 0) ∧
      ∀ f : sheafIn 0 originLine ⟶ sheafIn 0 (lineFunctions 1), f = 0 :=
  have : Subsingleton (originSheaf ⟶ RightModule.corep ℂ (lineAt 1)) :=
    ⟨fun s t => (eq_zero_of_origin s).trans (eq_zero_of_origin t).symm⟩
  ⟨exists_hom_ne_zero, fun _ =>
    (nonempty_hom_sheafIn_equiv 0 originLine (lineFunctions 1)).some.injective
      (Subsingleton.elim (α := originSheaf ⟶ RightModule.corep ℂ (lineAt 1)) _ _)⟩

/-! ### Cohomology -/

section Global

variable {P : Type} [Preorder P]

/-- The functions, with the constants in the weight `m`. -/
def functions (X : GradedRingDiagram P) [IsSmoothVariety X] (m : ℤ) : Coh X :=
  ⟨(X.twist m).obj (unitSheaf X), (Subquotient.isCoherent_toModule
    (Subquotient.isQuasicoherent_unit X)).twist m⟩

/-- **On a smooth projective variety the cohomology of every object has finite dimension**: there
are maps from the functions to a shift of the object in finitely many weights and degrees alone, and
they form a space of finite dimension. -/
theorem finite_cohomology {ι : Type} (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    [hX : IsSmoothProjective X] (L : BoundedDerived X) :
    (∀ m n : ℤ, Module.Finite ℂ (sheafIn 0 (functions X m) ⟶ L⟦n⟧)) ∧
      {p : ℤ × ℤ | Nontrivial (sheafIn 0 (functions X p.1) ⟶ L⟦p.2⟧)}.Finite := by
  have := hX.finite
  have : Finite ι := .of_injective
    (fun i => (⟨{i}, Finset.singleton_nonempty i⟩ : {s : Finset ι // s.Nonempty}))
    fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h)
  have := Fintype.ofFinite ι
  have : Nonempty ι := hX.nonempty.elim fun s => s.2.to_type
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  exact finite_hom (fun m => toModulesSingleIso (Iso.refl _) (Iso.refl _)) L

/-- So it is on the varieties `Y_n` of Cautis and Kamnitzer. -/
theorem finite_cohomology_chartDiagram {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
    (L : BoundedDerived (CautisKamnitzer.chartDiagram hn d w)) :
    {p : ℤ × ℤ | Nontrivial (sheafIn 0 (functions _ p.1) ⟶ L⟦p.2⟧)}.Finite :=
  (finite_cohomology _ L).2

/-- Maps between functions on the line. -/
theorem nontrivial_hom_functions_line_iff (m : ℤ) :
    Nontrivial (sheafIn 0 (functions weightOneLine m) ⟶ sheafIn 0 (functions weightOneLine 0)) ↔
      0 ≤ m := by
  let i (m : ℤ) := corepTwistIso (X := weightOneLine) PUnit.unit (fun _ => le_rfl) m
  exact ((nonempty_hom_sheafIn_equiv 0 (functions weightOneLine m)
    (functions weightOneLine 0)).some.trans ((Iso.homCongr (i m) (i 0)).symm.trans
      (sectionLinear _ _).toEquiv)).nontrivial_congr.trans
        (FurtherNotions.CautisKamnitzer.nontrivial_lineHom_iff 0 m)

/-- **This fails on the affine line**, which is not projective. -/
theorem not_finite_cohomology_line :
    ¬{p : ℤ × ℤ | Nontrivial (sheafIn 0 (functions weightOneLine p.1) ⟶
      (sheafIn 0 (functions weightOneLine 0))⟦p.2⟧)}.Finite := fun h => by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m : ℤ), (0 : ℤ)))
    (fun a b hab => by simpa using hab) (fun m => ?_) h
  exact (Iso.homToEquiv ((shiftFunctorZero (BoundedDerived weightOneLine) ℤ).app
    (sheafIn 0 (functions weightOneLine 0)))).nontrivial_congr.2
      ((nontrivial_hom_functions_line_iff m).2 (by omega))

end Global

/-! ### The projective line -/

open ProjectiveLine PushforwardSanity

/-- The line bundle `O(k)` on the projective line. -/
def lineSheaf (k : ℤ) : Coh (projectiveLine.prod point) :=
  ⟨lineBundle k, isCoherent_lineBundle k⟩

/-- There is no cohomology beyond the number of charts. -/
theorem isZero_pushCohomology_of_two_le (M : (projectiveLine.prod point).Modules) {n : ℤ}
    (hn : 2 ≤ n) : IsZero (pushCohomology M n) := by
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  obtain ⟨i⟩ := pushCohomology_iso M q
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _
    ((IsZero.iff_id_eq_zero _).2 (FinsetComplex.hom_ext _ fun s hs => ?_))) i
  have := s.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- **The cohomology of `O(k)` on the projective line**: the weights from `0` to `k` in degree zero,
and the weights between `k` and `0` in degree one. -/
theorem nontrivial_hom_lineSheaf_iff (k m n : ℤ) :
    Nontrivial (sheafIn 0 (functions (projectiveLine.prod point) m) ⟶
      (sheafIn 0 (lineSheaf k))⟦n⟧) ↔ n = 0 ∧ 0 ≤ m ∧ m ≤ k ∨ n = 1 ∧ k < m ∧ m < 0 := by
  obtain ⟨e⟩ := exists_linearEquiv_of_functor (toModules (projectiveLine.prod point))
    (A := sheafIn 0 (functions (projectiveLine.prod point) m))
    (toModulesSingleIso (Iso.refl _) (Iso.refl _)) (sheafIn 0 (lineSheaf k)) n
  let i : (toModules (projectiveLine.prod point)).obj (sheafIn 0 (lineSheaf k)) ≅
      (singleFunctor _ 0).obj (lineBundle k) := toModulesSingleIso (Iso.refl _) (Iso.refl _)
  let j := (homologyFunctor point.Modules n ⋙ evalAt (⟨PUnit.unit, m⟩ : point.Site)).mapIso
    ((derivedPushforwardSnd projectiveLine point).mapIso i)
  refine (e.toEquiv.trans j.toLinearEquiv.toEquiv).nontrivial_congr.trans ?_
  have hzero (h : IsZero (pushCohomology (lineBundle k) n)) :
      ¬Nontrivial ((pushCohomology (lineBundle k) n).obj.obj (⟨PUnit.unit, m⟩ : point.Site)) :=
    not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero
      ((evalAt (⟨PUnit.unit, m⟩ : point.Site)).map_isZero h))
  obtain h | rfl | rfl | h : n < 0 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · exact iff_of_false (hzero (isZero_pushCohomology_of_neg _ h)) (by omega)
  · exact (nontrivial_pushforward_zero_iff k m).trans (by omega)
  · exact (nontrivial_pushforward_one_iff k m).trans (by omega)
  · exact iff_of_false (hzero (isZero_pushCohomology_of_two_le _ h)) (by omega)

/-! ### A point -/

/-- **Over a point all spaces of maps have finite dimension.** -/
theorem finite_hom_point (K L : BoundedDerived point) : Module.Finite ℂ (K ⟶ L) :=
  have := finite_hom_of_isBoundedCoherent_point (isBoundedCoherent_toModules K)
    (isBoundedCoherent_toModules L)
  .equiv (fullyFaithfulLinear ℂ (toModules point) K L).symm

end FurtherTheory.EquivariantSheaf.BoundedDerivedSanity

end
