import Canon.AlgebraicGeometry.DModule.LambdaModule
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Higgs
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Algebra.Category.Grp.Zero

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A zero `𝒪_X`-module has only the zero section over every open. -/
theorem Modules.subsingleton_of_isZero {M : X.Modules} (h : IsZero M) (U : X.Opens) :
    Subsingleton Γ(M, U) := by
  have key : ∀ c : Γ(M, U), c = 0 := fun c => by
    simpa using congrArg (fun φ : M ⟶ M => φ.app U c) (h.eq_of_src (𝟙 M) 0)
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- A zero `𝒪_X`-module has empty support. -/
theorem Modules.support_eq_empty_of_isZero {M : X.Modules} (h : IsZero M) : M.support = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x (hx : ¬ IsZero (M.presheaf.stalk x)) => hx ?_
  have : Subsingleton (M.presheaf.stalk x) := ⟨fun a b => by
    obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq a
    obtain ⟨V, hV, t, rfl⟩ := M.presheaf.exists_germ_eq b
    have := Modules.subsingleton_of_isZero h U
    have := Modules.subsingleton_of_isZero h V
    rw [Subsingleton.elim s 0, Subsingleton.elim t 0, map_zero, map_zero]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- A zero `𝒪_X`-module has dimension `⊥`. -/
theorem Modules.lambda_dimension_eq_bot_of_isZero {M : X.Modules} (h : IsZero M) :
    M.dimension = ⊥ := by
  have hs := Modules.support_eq_empty_of_isZero h
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds M.support) :=
    ⟨fun c => by obtain ⟨⟨y, hy⟩, -⟩ := c.isIrreducible'.nonempty; rw [hs] at hy; exact hy⟩
  unfold Modules.dimension topologicalKrullDim
  exact Order.krullDim_eq_bot

/-- A coherent zero sheaf has rank `0`. -/
theorem HilbertPolynomialData.lambda_rank_eq_zero_of_isZero (H : X.HilbertPolynomialData)
    {M : X.Modules} (hc : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M)
    (h : IsZero M) : H.rank M = 0 := by
  have hd := H.degree_hilbertPoly M hc
  rw [Modules.lambda_dimension_eq_bot_of_isZero h, WithBot.map_eq_bot_iff,
    Polynomial.degree_eq_bot] at hd
  simp [HilbertPolynomialData.rank, hd]

/-- A coherent sheaf of positive rank is nonzero. -/
theorem HilbertPolynomialData.not_isZero_of_rank_pos (H : X.HilbertPolynomialData)
    {M : X.Modules} (hc : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M)
    (h0 : 0 < H.rank M) : ¬ IsZero M := fun hz => by
  rw [H.lambda_rank_eq_zero_of_isZero hc hz] at h0
  exact lt_irrefl _ h0

/-- The free `𝒪_X`-module on the empty type is zero. -/
theorem Modules.isZero_free_pempty :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) :=
  (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.freeHomEquiv _).injective (Subsingleton.elim _ _))

/-- Local freeness near `Z` passes to subsets of `Z`. Catches a definition taking an open inside
`Z` (rather than an open neighbourhood of `Z`), or `Z` itself open.
Catalogue: rt-def-condition-lf. -/
theorem Modules.IsLocallyFreeNear.mono {M : X.Modules} {Z Z' : Set X} (hZ : Z' ⊆ Z)
    (h : M.IsLocallyFreeNear Z) : M.IsLocallyFreeNear Z' :=
  let ⟨W, hW, hf⟩ := h
  ⟨W, hZ.trans hW, hf⟩

section LambdaModule

variable {Λ : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u}} (ι : X.ringCatSheaf ⟶ Λ)

/-- The underlying subsheaf of the whole `Λ`-module is the whole underlying sheaf. Catches a
kernel (or zero) in place of the image of `E' → E`.
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
theorem underlyingSubsheaf_top (E : SheafOfModules.{u} Λ) :
    underlyingSubsheaf ι (⊤ : Subobject E) = ⊤ := by
  rw [underlyingSubsheaf, imageSubobject_mono]
  exact Subobject.mk_eq_top_of_isIso _

/-- The underlying subsheaf of the sub-`Λ`-module `mk f` is `mk (𝕌 f)` when `𝕌 f` is mono. -/
theorem underlyingSubsheaf_mk {E A : SheafOfModules.{u} Λ} (f : A ⟶ E) [Mono f]
    [Mono ((underlyingModule ι).map f)] :
    underlyingSubsheaf ι (Subobject.mk f) = Subobject.mk ((underlyingModule ι).map f) := by
  unfold underlyingSubsheaf
  simp only [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp]
  rw [imageSubobject_iso_comp, imageSubobject_mono]

/-- At `ι = 𝟙 𝒪_X` every subsheaf of the underlying sheaf is the underlying subsheaf of a
sub-`𝒪_X`-module: restriction of scalars along `𝟙` is the identity on sections. -/
theorem exists_underlyingSubsheaf_id_eq (E : SheafOfModules.{u} X.ringCatSheaf)
    (F : Subobject ((underlyingModule (𝟙 X.ringCatSheaf)).obj E)) :
    ∃ G : Subobject E, underlyingSubsheaf (𝟙 X.ringCatSheaf) G = F := by
  induction F using Subobject.ind with
  | @h A f hf =>
    let f' : @Quiver.Hom (SheafOfModules.{u} X.ringCatSheaf) _ A E := f
    have : Mono f' := ⟨fun g h w => hf.right_cancellation g h w⟩
    have : Mono ((underlyingModule (𝟙 X.ringCatSheaf)).map f') :=
      ⟨fun g h w => hf.right_cancellation g h w⟩
    exact ⟨Subobject.mk f', (underlyingSubsheaf_mk _ f').trans rfl⟩

/-- The underlying `𝒪_X`-module of `E` has the sections of `E`, with `a ∈ 𝒪_X(U)` acting as
`ι a`. Catches a carrier that is not `E` itself (a constant sheaf, an invariant of `E`).
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
theorem underlyingModule_smul (E : SheafOfModules.{u} Λ) (U : X.Opens)
    (a : X.ringCatSheaf.obj.obj (.op U))
    (m : E.val.obj (.op U)) :
    a • (show ((underlyingModule ι).obj E).val.obj (.op U) from m) = ι.hom.app (.op U) a • m :=
  rfl

/-- The dimension of a pure `Λ`-module is determined by `E`. Catches `dimension ≤ d`.
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
theorem IsPureOfDimension.unique {d d' : WithBot ℕ∞} {E : SheafOfModules.{u} Λ}
    (h : IsPureOfDimension ι d E) (h' : IsPureOfDimension ι d' E) : d = d' :=
  h.2.symm.trans h'.2

/-- A `Λ`-module with zero underlying sheaf is pure of dimension `⊥` (by convention).
Catches a definition requiring a nonzero sheaf, or `d ∈ ℕ`.
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
theorem isPureOfDimension_bot_of_isZero {E : SheafOfModules.{u} Λ}
    (h : IsZero ((underlyingModule ι).obj E)) : IsPureOfDimension ι ⊥ E :=
  ⟨fun _ i _ hF => (hF (IsZero.of_mono i h)).elim, Modules.lambda_dimension_eq_bot_of_isZero h⟩

/-- A `Λ`-module with zero underlying sheaf is not pure of dimension `0`. Catches `≤ d`.
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
theorem not_isPureOfDimension_zero_of_isZero {E : SheafOfModules.{u} Λ}
    (h : IsZero ((underlyingModule ι).obj E)) : ¬ IsPureOfDimension ι 0 E := fun hE => by
  have := hE.2
  rw [Modules.lambda_dimension_eq_bot_of_isZero h] at this
  simp at this

/-- Generating sections transported along an isomorphism stay free generators. -/
theorem isIso_ofEpi_π {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (σ : M.GeneratingSections) (p : M ⟶ N) [hp : IsIso p]
    [hσ : IsIso σ.π] : IsIso (σ.ofEpi p).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' hσ hp

/-- Local freeness of `𝒪_X`-modules is invariant under isomorphism. -/
theorem isLocallyFree_of_iso {M N : X.Modules} (e : M ≅ N)
    [hM : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) M] :
    SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) N := by
  obtain ⟨q, _⟩ := hM.exists_isLocallyFreeData
  obtain ⟨hq⟩ := ‹q.IsLocallyFreeData›
  have hiso : ∀ i, IsIso (SheafOfModules.Hom.over e.hom (q.X i)) := fun i =>
    ((SheafOfModules.overFunctor _ (q.X i)).mapIso e).isIso_hom
  let q' : N.LocalGeneratorsData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i => (q.generators i).ofEpi (SheafOfModules.Hom.over e.hom (q.X i)) }
  have : q'.IsLocallyFreeData := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.mk (q := q')
    fun i => isIso_ofEpi_π (q.generators i) _ (hp := hiso i) (hσ := hq i)
  exact q'.isLocallyFree

/-- Degenerate case: a `Λ`-module with zero underlying sheaf satisfies LF(X) (that sheaf is the
free sheaf on the empty type). Catches local freeness asked over `Λ` instead of `𝒪_X`.
Catalogue: rt-def-condition-lf-2. -/
theorem satisfiesLFX_of_isZero {E : SheafOfModules.{u} Λ}
    (hE : IsZero ((underlyingModule ι).obj E)) : SatisfiesLFX ι E :=
  isLocallyFree_of_iso (Modules.isZero_free_pempty.iso hE)

/-- A `Λ`-module whose underlying sheaf is free, `𝕌 E ≅ 𝒪_X^{(I)}`, satisfies LF(X). The
non-degenerate positive case. Catches local freeness asked over `Λ` instead of `𝒪_X`.
Catalogue: rt-def-condition-lf-2. -/
theorem satisfiesLFX_of_iso_free {E : SheafOfModules.{u} Λ} {I : Type u}
    (e : (underlyingModule ι).obj E ≅ SheafOfModules.free (R := X.ringCatSheaf) I) :
    SatisfiesLFX ι E :=
  isLocallyFree_of_iso e.symm

namespace HilbertPolynomialData

variable (H : X.HilbertPolynomialData)

/-- μ-semistability of the underlying sheaf implies μ-semistability as a `Λ`-module (fewer
subsheaves are tested). Catches a reversed inequality or a different test range.
Catalogue: rt-def-slope-semistability-lambda-module. -/
theorem isLambdaSlopeSemistable_of_isSlopeSemistable {E : SheafOfModules.{u} Λ}
    (h : H.IsSlopeSemistable ((underlyingModule ι).obj E)) : H.IsLambdaSlopeSemistable ι E :=
  ⟨h.1, h.2.1, fun _ hF h0 _ => h.2.2 _ hF (H.not_isZero_of_rank_pos hF h0)⟩

/-- μ-stable implies μ-semistable. Catches a reversed semistable inequality.
Catalogue: rt-def-slope-semistability-lambda-module. -/
theorem isLambdaSlopeSemistable_of_isLambdaSlopeStable {E : SheafOfModules.{u} Λ}
    (h : H.IsLambdaSlopeStable ι E) : H.IsLambdaSlopeSemistable ι E :=
  ⟨h.2.1, h.2.2.1, fun F hF h0 hr => (h.2.2.2 F hF h0 hr).le⟩

/-- The zero `Λ`-module is not μ-stable. Catches a dropped nonzero condition.
Catalogue: rt-def-slope-semistability-lambda-module. -/
theorem not_isLambdaSlopeStable_of_isZero {E : SheafOfModules.{u} Λ} (h : IsZero E) :
    ¬ H.IsLambdaSlopeStable ι E := fun hs => hs.1 h

/-- Test, the direction `Λ ⇒ 𝒪_X`, on the test range: at `ι = 𝟙 𝒪_X` a μ-semistable module
satisfies `μ(F) ≤ μ(E)` for every coherent subsheaf `F` of the underlying sheaf with
`0 < r(F) < r(E)`. Catches a deleted (or weakened) sub-`Λ`-module test.
Catalogue: rt-def-slope-semistability-lambda-module. -/
theorem slope_le_of_isLambdaSlopeSemistable_id {E : SheafOfModules.{u} X.ringCatSheaf}
    (h : H.IsLambdaSlopeSemistable (𝟙 X.ringCatSheaf) E)
    (F : Subobject ((underlyingModule (𝟙 X.ringCatSheaf)).obj E))
    (hF : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (F : X.Modules))
    (h0 : 0 < H.rank F) (hr : H.rank F < H.rank ((underlyingModule (𝟙 X.ringCatSheaf)).obj E)) :
    H.slope F ≤ H.slope ((underlyingModule (𝟙 X.ringCatSheaf)).obj E) := by
  obtain ⟨G, rfl⟩ := exists_underlyingSubsheaf_id_eq E F
  exact h.2.2 G hF h0 hr

/-- p-semistability of the underlying sheaf implies p-semistability as a `Λ`-module. Catches the
strict (stable) inequality in the semistable notion.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
theorem isLambdaGiesekerSemistable_of_isGiesekerSemistable {E : SheafOfModules.{u} Λ}
    (h : H.IsGiesekerSemistable ((underlyingModule ι).obj E)) :
    H.IsLambdaGiesekerSemistable ι E :=
  ⟨h.1, h.2.1, fun _ hF h0 _ => h.2.2 _ hF (H.not_isZero_of_rank_pos hF h0)⟩

/-- p-stable implies p-semistable.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
theorem isLambdaGiesekerSemistable_of_isLambdaGiesekerStable {E : SheafOfModules.{u} Λ}
    (h : H.IsLambdaGiesekerStable ι E) : H.IsLambdaGiesekerSemistable ι E :=
  ⟨h.2.1, h.2.2.1, fun F hF h0 hr => (h.2.2.2 F hF h0 hr).imp fun _ hN n hn => (hN n hn).le⟩

/-- The zero `Λ`-module is not p-stable. Catches a dropped nonzero condition.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
theorem not_isLambdaGiesekerStable_of_isZero {E : SheafOfModules.{u} Λ} (h : IsZero E) :
    ¬ H.IsLambdaGiesekerStable ι E := fun hs => hs.1 h

/-- Test, the direction `Λ ⇒ 𝒪_X`, on the test range: at `ι = 𝟙 𝒪_X` a p-semistable module
satisfies `p(F, n) / r(F) ≤ p(E, n) / r(E)` for `n ≫ 0`, for every coherent subsheaf `F` of the
underlying sheaf with `0 < r(F) < r(E)`. Catches a deleted (or weakened) sub-`Λ`-module test.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
theorem eventually_le_of_isLambdaGiesekerSemistable_id {E : SheafOfModules.{u} X.ringCatSheaf}
    (h : H.IsLambdaGiesekerSemistable (𝟙 X.ringCatSheaf) E)
    (F : Subobject ((underlyingModule (𝟙 X.ringCatSheaf)).obj E))
    (hF : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (F : X.Modules))
    (h0 : 0 < H.rank F) (hr : H.rank F < H.rank ((underlyingModule (𝟙 X.ringCatSheaf)).obj E)) :
    ∃ N : ℕ, ∀ n ≥ N, (H.normalizedHilbertPoly F).eval (n : ℚ) ≤
      (H.normalizedHilbertPoly ((underlyingModule (𝟙 X.ringCatSheaf)).obj E)).eval (n : ℚ) := by
  obtain ⟨G, rfl⟩ := exists_underlyingSubsheaf_id_eq E F
  exact h.2.2 G hF h0 hr

/-- LF near `Z` passes to subsets of `Z`.
Catalogue: rt-def-condition-lf. -/
theorem IsGrLocallyFreeNear.mono {E : SheafOfModules.{u} Λ} {Z Z' : Set X} (hZ : Z' ⊆ Z)
    (h : H.IsGrLocallyFreeNear ι E Z) : H.IsGrLocallyFreeNear ι E Z' := by
  obtain ⟨hs, k, F, hm, h0, htop, hF⟩ := h
  exact ⟨hs, k, F, hm, h0, htop, fun i hi => ⟨(hF i hi).1, (hF i hi).2.1, (hF i hi).2.2.mono hZ⟩⟩

/-- Under LF near `Z` the Jordan–Hölder factors (not `E` itself) are locally free near `Z`.
Catches a definition asking `E` to be locally free near `Z`.
Catalogue: rt-def-condition-lf. -/
theorem IsGrLocallyFreeNear.exists_factor {E : SheafOfModules.{u} Λ} {Z : Set X}
    (h : H.IsGrLocallyFreeNear ι E Z) : ∃ (k : ℕ) (F : Fin (k + 1) → Subobject E),
      Monotone F ∧ F (Fin.last k) = ⊤ ∧ ∀ (i : Fin k) (hi : F i.castSucc ≤ F i.succ),
        ((underlyingModule ι).obj (cokernel (Subobject.ofLE _ _ hi))).IsLocallyFreeNear Z :=
  let ⟨_, k, F, hm, _, htop, hF⟩ := h
  ⟨k, F, hm, htop, fun i hi => (hF i hi).2.2⟩

/-- LF near `Z` implies LF(ξ) at every point of `Z`. Catches the point read as its complement.
Catalogue: rt-def-condition-lf-local-freeness-gr-along-section. -/
theorem isGrLocallyFreeAt_of_mem {E : SheafOfModules.{u} Λ} {Z : Set X} {x : X} (hx : x ∈ Z)
    (h : H.IsGrLocallyFreeNear ι E Z) : H.IsGrLocallyFreeAt ι E x :=
  IsGrLocallyFreeNear.mono ι H (Set.singleton_subset_iff.2 hx) h

/-- LF(ξ) at `x`: every Jordan–Hölder factor is locally free on an open neighbourhood of `x`.
Catches the complement of `x`, and `E` in place of its factors.
Catalogue: rt-def-condition-lf-local-freeness-gr-along-section. -/
theorem IsGrLocallyFreeAt.exists_nhds {E : SheafOfModules.{u} Λ} {x : X}
    (h : H.IsGrLocallyFreeAt ι E x) : ∃ (k : ℕ) (F : Fin (k + 1) → Subobject E),
      Monotone F ∧ F (Fin.last k) = ⊤ ∧ ∀ (i : Fin k) (hi : F i.castSucc ≤ F i.succ),
        ∃ W : X.Opens, x ∈ W ∧ SheafOfModules.IsLocallyFree
          (((underlyingModule ι).obj (cokernel (Subobject.ofLE _ _ hi))).restrict W.ι) :=
  let ⟨_, k, F, hm, _, htop, hF⟩ := h
  ⟨k, F, hm, htop, fun i hi =>
    let ⟨W, hW, hf⟩ := (hF i hi).2.2
    ⟨W, hW (Set.mem_singleton x), hf⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate case: a zero `Λ`-module with coherent underlying sheaf satisfies LF near every `Z`:
the one-term filtration `0 = E₀ = E` (`k = 0`); p-semistability is vacuous since `r(E) = 0`.
Catches a definition demanding a nonzero `E` or at least one Jordan–Hölder factor.
Catalogue: rt-def-condition-lf. -/
theorem isGrLocallyFreeNear_of_isZero {E : SheafOfModules.{u} Λ} (hE : IsZero E)
    (hc : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) ((underlyingModule ι).obj E))
    (Z : Set X) : H.IsGrLocallyFreeNear ι E Z := by
  have hU : IsZero ((underlyingModule ι).obj E) :=
    (SheafOfModules.restrictScalars.{u} ι).map_isZero hE
  refine ⟨⟨hc, (isPureOfDimension_bot_of_isZero ι hU).1, fun F _ h0 hr => ?_⟩, 0, fun _ => ⊤,
    fun _ _ _ => le_rfl, hE.of_iso (asIso (⊤ : Subobject E).arrow), rfl, fun i => i.elim0⟩
  rw [H.lambda_rank_eq_zero_of_isZero hc hU] at hr
  exact absurd (h0.trans hr) (lt_irrefl _)

/-- Degenerate case: a zero `Λ`-module with coherent underlying sheaf satisfies LF(ξ) at every
point. Catches a definition demanding a nonzero `E` or at least one Jordan–Hölder factor.
Catalogue: rt-def-condition-lf-local-freeness-gr-along-section. -/
theorem isGrLocallyFreeAt_of_isZero {E : SheafOfModules.{u} Λ} (hE : IsZero E)
    (hc : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) ((underlyingModule ι).obj E))
    (x : X) : H.IsGrLocallyFreeAt ι E x :=
  isGrLocallyFreeNear_of_isZero ι H hE hc {x}

end HilbertPolynomialData

variable (H : X.HilbertPolynomialData)

/-- A p-stable `Λ`-module is semisimple, with one summand (`gr E = E`). Catches a
definition excluding stable modules (at least two summands, or strictly semistable).
Catalogue: rt-def-semisimple-object. -/
theorem isLambdaPolystable_of_isLambdaGiesekerStable {E : SheafOfModules.{u} Λ}
    (h : H.IsLambdaGiesekerStable ι E) : H.IsLambdaPolystable ι E :=
  ⟨H.isLambdaGiesekerSemistable_of_isLambdaGiesekerStable ι h, 1, fun _ => E,
    fun _ => ⟨h, rfl⟩, ⟨(coproductUniqueIso fun _ : Fin 1 => E).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate: a zero `Λ`-module with coherent underlying sheaf is semisimple, the empty direct
sum (`k = 0`). Catches a definition demanding at least one summand, or a nonzero `E`.
Catalogue: rt-def-semisimple-object. -/
theorem isLambdaPolystable_of_isZero {E : SheafOfModules.{u} Λ} (hE : IsZero E)
    (hc : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) ((underlyingModule ι).obj E)) :
    H.IsLambdaPolystable ι E := by
  have hU : IsZero ((underlyingModule ι).obj E) :=
    (SheafOfModules.restrictScalars.{u} ι).map_isZero hE
  refine ⟨⟨hc, (isPureOfDimension_bot_of_isZero ι hU).1, fun F _ h0 hr => ?_⟩, 0, Fin.elim0,
    fun i => Fin.elim0 i, ⟨hE.iso (IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => Fin.elim0 i)
      fun _ _ => Sigma.hom_ext _ _ fun i => Fin.elim0 i).isZero⟩⟩
  rw [H.lambda_rank_eq_zero_of_isZero hc hU] at hr
  exact absurd (h0.trans hr) (lt_irrefl _)

end LambdaModule

/-- Twisting by a zero sheaf gives zero: `E ⊗ 0 = 0` (the presheaf tensor product has sections
`E(U) ⊗ 0 = 0`, and sheafification, a left adjoint, preserves zero objects). Catches a twist that
ignores `W` (the identity functor, under which this reads `IsZero W → IsZero E`).
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem Modules.isZero_tensorRight_obj_of_isZero {W : X.Modules} (hW : IsZero W)
    (E : X.Modules) : IsZero ((Modules.tensorRight W).obj E) := by
  have hW' : IsZero ((SheafOfModules.forget.{u} X.ringCatSheaf).obj W) :=
    (SheafOfModules.forget _).map_isZero hW
  have h : IsZero (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      (MonoidalCategory.tensorObj ((SheafOfModules.forget.{u} X.ringCatSheaf).obj E)
        ((SheafOfModules.forget.{u} X.ringCatSheaf).obj W)) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext U x
    have : Subsingleton ((SheafOfModules.forget.{u} X.ringCatSheaf).obj W |>.obj U) :=
      ModuleCat.subsingleton_of_isZero ((_root_.PresheafOfModules.evaluation _ U).map_isZero hW')
    have hx : x = 0 :=
      @Subsingleton.elim _ (@Unique.instSubsingleton _ TensorProduct.uniqueRight) _ _
    simp [hx]
  exact (@_root_.PresheafOfModules.sheafification.{u} _ _ _ _ _ (𝟙 X.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).map_isZero
      h

namespace Modules.SheafWithOperator

variable {W : X.Modules} (E : W.SheafWithOperator)

/-- Degenerate case: for the zero operator every subsheaf is invariant. Catches an invariance
condition that is not about `ψ`.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem isInvariant_of_operator_eq_zero (h : E.operator = 0) (F : Subobject E.sheaf) :
    E.IsInvariant F :=
  ⟨0, by simp [h]⟩

/-- Test (Higgs sheaves are the case `W = Ω¹_X`): if `- ⊗ W` is the Higgs twist `- ⊗ Ω¹_{X/k}`
(through `τ`), a subsheaf is `θ`-invariant for a Higgs sheaf `(E, θ)` exactly when it is invariant
for the `W`-valued operator `θ ≫ τ⁻¹`. Catches a different invariance condition.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem isInvariant_iff_higgsSheaf {H : X.HilbertPolynomialData}
    (τ : Modules.tensorRight W ≅ H.kaehlerTwist) (E : X.HiggsSheaf H) (F : Subobject E.sheaf) :
    (⟨E.sheaf, E.field ≫ τ.inv.app _⟩ : W.SheafWithOperator).IsInvariant F ↔ E.IsInvariant F := by
  constructor
  · rintro ⟨ψF, h⟩
    refine ⟨ψF ≫ τ.hom.app _, ?_⟩
    rw [Category.assoc, ← τ.hom.naturality, reassoc_of% h]
    simp
  · rintro ⟨θF, h⟩
    refine ⟨θF ≫ τ.inv.app _, ?_⟩
    rw [Category.assoc, ← τ.inv.naturality, reassoc_of% h]

/-- Test (Higgs case): under `τ : - ⊗ W ≅ - ⊗ Ω¹_{X/k}`, `W`-valued semistability of `θ ≫ τ⁻¹` is
Higgs semistability of `(E, θ)`.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem isSemistable_iff_higgsSheaf {H : X.HilbertPolynomialData}
    (τ : Modules.tensorRight W ≅ H.kaehlerTwist) (E : X.HiggsSheaf H) :
    (⟨E.sheaf, E.field ≫ τ.inv.app _⟩ : W.SheafWithOperator).IsSemistable H ↔
      E.IsSemistable := by
  simp only [IsSemistable, HiggsSheaf.IsSemistable, isInvariant_iff_higgsSheaf τ]

/-- Test (Higgs case): under `τ : - ⊗ W ≅ - ⊗ Ω¹_{X/k}`, `W`-valued stability of `θ ≫ τ⁻¹` is
Higgs stability of `(E, θ)`. Catches a different strict inequality or test range.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem isStable_iff_higgsSheaf {H : X.HilbertPolynomialData}
    (τ : Modules.tensorRight W ≅ H.kaehlerTwist) (E : X.HiggsSheaf H) :
    (⟨E.sheaf, E.field ≫ τ.inv.app _⟩ : W.SheafWithOperator).IsStable H ↔ E.IsStable := by
  simp only [IsStable, HiggsSheaf.IsStable, isSemistable_iff_higgsSheaf τ,
    isInvariant_iff_higgsSheaf τ]

/-- Degenerate case: a sheaf with operator whose sheaf is zero is not semistable (its generic rank
is `0`; torsion-free means pure of positive rank, the decided convention). Catches a dropped
positive-rank condition.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
theorem not_isSemistable_of_isZero (H : X.HilbertPolynomialData) (hE : IsZero E.sheaf) :
    ¬ E.IsSemistable H := fun h => by
  have hd := H.degree_hilbertPoly E.sheaf h.1
  rw [Modules.lambda_dimension_eq_bot_of_isZero hE, WithBot.map_eq_bot_iff,
    Polynomial.degree_eq_bot] at hd
  have h0 := h.2.2.1
  simp [HilbertPolynomialData.genericRank, hd] at h0

end Modules.SheafWithOperator

namespace Modules

variable {T : Scheme.{u}} {G : T.Modules}

/-- The empty family is a frame only of a sheaf all of whose sections vanish. Catches a frame
without the spanning condition.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem IsFrame.eq_zero_of_fin_zero {e : Fin 0 → Γ(G, ⊤)} (h : IsFrame G e) (U : T.Opens)
    (s : Γ(G, U)) : s = 0 := by
  have := (h U).2
  rw [Set.range_eq_empty, Submodule.span_empty] at this
  have hs : s ∈ (⊥ : Submodule Γ(T, U) Γ(G, U)) := by rw [this]; exact Submodule.mem_top
  exact (Submodule.mem_bot _).1 hs

/-- The empty family is a frame of a sheaf all of whose sections vanish.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem isFrame_of_fin_zero (h : ∀ U, Subsingleton Γ(G, U)) (e : Fin 0 → Γ(G, ⊤)) :
    IsFrame G e := fun U =>
  ⟨linearIndependent_empty_type, Submodule.eq_top_iff'.2 fun x => by
    rw [@Subsingleton.elim _ (h U) x 0]
    exact Submodule.zero_mem _⟩

/-- The members of a frame are distinct (over nonzero global functions). Catches a frame without
linear independence.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem IsFrame.injective [Nontrivial Γ(T, ⊤)] {n : ℕ} {e : Fin n → Γ(G, ⊤)} (h : IsFrame G e) :
    Function.Injective e :=
  fun i j hij => (h ⊤).1.injective (by simp only [hij])

/-- Rank one: the unit section `1` is a frame of `𝒪_T`. The minimal non-degenerate frame; catches
a frame condition that no nonzero family satisfies.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem isFrame_unit {T : Scheme.{u}} :
    IsFrame (SheafOfModules.unit T.ringCatSheaf) (n := 1) (fun _ => (1 : Γ(T, ⊤))) := fun U => by
  have h1 : (fun i : Fin 1 => (Modules.presheaf (SheafOfModules.unit T.ringCatSheaf)).map
      (homOfLE (le_top : U ≤ ⊤)).op ((fun _ => (1 : Γ(T, ⊤))) i)) =
      ⇑(Module.Basis.singleton (Fin 1) Γ(T, U)) := by
    funext i
    rw [Module.Basis.singleton_apply]
    exact map_one (T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  rw [h1]
  exact ⟨(Module.Basis.singleton (Fin 1) Γ(T, U)).linearIndependent,
    (Module.Basis.singleton (Fin 1) Γ(T, U)).span_eq⟩

end Modules

/-- The classifying map of a frame is unique. Catches a universal property with existence only.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem FrameBundle.classifying_unique {Y : Scheme.{u}} {F : Y.Modules} {n : ℕ}
    (P : FrameBundle F n) {T : Scheme.{u}} (g : T ⟶ Y)
    (e : Fin n → Γ((Modules.pullback g).obj F, ⊤)) (he : Modules.IsFrame _ e) (h h' : T ⟶ P.total)
    (w : h ≫ P.proj = g) (w' : h' ≫ P.proj = g)
    (hw : ∀ i, e i = ((Modules.pullbackCongr w).hom.app F).app ⊤
      (((Modules.pullbackComp h P.proj).hom.app F).app ⊤
        (((Modules.pullback h).obj _).presheaf.map (homOfLE (Scheme.Hom.preimage_top h).ge).op
          (((Modules.pullbackPushforwardAdjunction h).unit.app _).app ⊤ (P.frame i)))))
    (hw' : ∀ i, e i = ((Modules.pullbackCongr w').hom.app F).app ⊤
      (((Modules.pullbackComp h' P.proj).hom.app F).app ⊤
        (((Modules.pullback h').obj _).presheaf.map (homOfLE (Scheme.Hom.preimage_top h').ge).op
          (((Modules.pullbackPushforwardAdjunction h').unit.app _).app ⊤ (P.frame i))))) :
    h = h' :=
  (P.universal T g e he).unique ⟨w, hw⟩ ⟨w', hw'⟩

/-- Over a zero sheaf, `Y` itself with the empty frame is a frame bundle of rank `0`: the
universal property is satisfiable. Catches an over-strong universal property.
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
theorem FrameBundle.nonempty_of_isZero {Y : Scheme.{u}} {F : Y.Modules} (hF : IsZero F) :
    Nonempty (FrameBundle F 0) :=
  ⟨{ total := Y
     proj := 𝟙 Y
     frame := Fin.elim0
     isFrame := Modules.isFrame_of_fin_zero
       (Modules.subsingleton_of_isZero ((Modules.pullback (𝟙 Y)).map_isZero hF)) _
     universal := fun _ g _ _ => ⟨g, ⟨Category.comp_id g, fun i => i.elim0⟩,
       fun h ⟨w, _⟩ => by simpa using w⟩ }⟩

variable {S : Scheme.{u}}

namespace InvolutiveVerticalSubsheaf

/-- The zero subsheaf (the free sheaf on the empty type, zero anchor) is an involutive vertical
subsheaf. Catches an over-strong definition (surjective anchor, nonzero `V`).
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem nonempty (f : X ⟶ S) : Nonempty (InvolutiveVerticalSubsheaf f) :=
  ⟨{ sheaf := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}
     isLocallyFree := inferInstance
     anchor := fun _ => 0
     anchor_injective := fun U => by
       intro a b _
       exact @Subsingleton.elim _ (Modules.subsingleton_of_isZero Modules.isZero_free_pempty _) a b
     anchor_map := by intros; simp
     vertical := by intros; simp
     involutive := fun _ _ _ => by simp }⟩

/-- Degenerate case: over `f = 𝟙 X` no nonzero derivation is vertical (for affine `U ⊆ W`,
`𝒪(U)` is formally unramified over `𝒪(W)`), so every `V` (e.g. the zero subsheaf of `nonempty`) is
the relative tangent sheaf. Catches verticality tested against too few functions (then nonzero
derivations would be vertical and not in the zero `V`).
Catalogue: rt-con-sheaf-h-degenerating-family-lambda-d-sing. -/
theorem isRelativeTangent_of_id (V : InvolutiveVerticalSubsheaf (𝟙 X)) : V.IsRelativeTangent := by
  intro U W h D hD
  refine ⟨0, ?_⟩
  rw [map_zero]
  let := ((𝟙 X : X ⟶ X).appLE W U h).hom.toAlgebra
  have : Algebra.FormallyUnramified Γ(X, W) Γ(X, U) :=
    (𝟙 X : X ⟶ X).formallyUnramified_appLE W.2 U.2 h
  let D' : Derivation Γ(X, W) Γ(X, U) Γ(X, U) :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun r a => by
        rw [Algebra.smul_def, D.leibniz, smul_eq_mul, RingHom.id_apply]
        have : D (algebraMap Γ(X, W) Γ(X, U) r) = 0 := hD r
        rw [this, smul_zero, add_zero]
        exact (Algebra.smul_def r (D a)).symm
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext a
  have ha : D' a = 0 := by
    rw [← D'.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D _ _ a) 0,
      map_zero]
  exact ha.symm

variable {f : X ⟶ S} (V : InvolutiveVerticalSubsheaf f)

/-- The anchor is `f⁻¹𝒪_S`-linear: `v (t a) = t (v a)` for `t` pulled back from any open of `S`.
Catches verticality tested only against global functions of `S`.
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem anchor_pullback_mul (U : X.affineOpens) (W : S.Opens) (h : (U : X.Opens) ≤ f ⁻¹ᵁ W)
    (v : Γ(V.sheaf, U)) (t : Γ(S, W)) (a : Γ(X, U)) :
    V.anchor U v (X.presheaf.map (homOfLE h).op (f.app W t) * a) =
      X.presheaf.map (homOfLE h).op (f.app W t) * V.anchor U v a := by
  rw [Derivation.leibniz, V.vertical U W h v t, smul_zero, add_zero, smul_eq_mul]

/-- For `V = T(X/S)`, on affine `U ⊆ f⁻¹ W` with `W` affine, a derivation lies in `V` exactly when
it kills the functions pulled back from `W`. Catches verticality tested only against global
functions of `S`, and a non-local test (against every open `W' ⊇ f(U)`).
Catalogue: rt-con-sheaf-h-degenerating-family-lambda-d-sing. -/
theorem IsRelativeTangent.mem_range_iff (hV : V.IsRelativeTangent) (U : X.affineOpens)
    (W : S.affineOpens) (h : (U : X.Opens) ≤ f ⁻¹ᵁ W) (D : Derivation ℤ Γ(X, U) Γ(X, U)) :
    D ∈ LinearMap.range (V.anchor U) ↔
      ∀ t : Γ(S, W), D (X.presheaf.map (homOfLE h).op (f.app W t)) = 0 := by
  refine ⟨fun hD => ?_, hV U W h D⟩
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hD
  exact fun t => V.vertical U W h v t

/-- For `V = T(X/S)` the bracket of two derivations of `𝒪(U)` killing `𝒪_S(W)` (`U ⊆ f⁻¹ W`, both
affine) lies in `V`.
Catalogue: rt-con-sheaf-h-degenerating-family-lambda-d-sing. -/
theorem IsRelativeTangent.lie_mem (hV : V.IsRelativeTangent) (U : X.affineOpens)
    (W : S.affineOpens) (h : (U : X.Opens) ≤ f ⁻¹ᵁ W) (D₁ D₂ : Derivation ℤ Γ(X, U) Γ(X, U))
    (h₁ : ∀ t : Γ(S, W), D₁ (X.presheaf.map (homOfLE h).op (f.app W t)) = 0)
    (h₂ : ∀ t : Γ(S, W), D₂ (X.presheaf.map (homOfLE h).op (f.app W t)) = 0) :
    ⁅D₁, D₂⁆ ∈ LinearMap.range (V.anchor U) :=
  hV U W h _ fun t => by
    rw [Derivation.commutator_apply, h₁ t, h₂ t, map_zero, map_zero, sub_zero]

variable {V}

/-- An endomorphism of `Λ(V)` fixing `𝒪_X` and `V` is the identity. Catches a universal
property with existence only.
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem Envelope.eq_id (P : V.Envelope) (φ : P.ring ⟶ P.ring) (h₁ : P.unit ≫ φ = P.unit)
    (h₂ : ∀ U v, φ.hom.app (.op U) (P.gen U v) = P.gen U v) : φ = 𝟙 _ :=
  (P.universal _ P.unit P.gen P.isRepresentation).unique ⟨h₁, h₂⟩
    ⟨Category.comp_id _, fun _ _ => rfl⟩

/-- Non-vacuity of `Envelope`: a `V` with only zero sections (the zero subsheaf) has `𝒪_X`, with
unit `𝟙` and `gen = 0`, as envelope. Catches a universal property too strong to be satisfied.
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem Envelope.nonempty_of_subsingleton (hV : ∀ U, Subsingleton Γ(V.sheaf, U)) :
    Nonempty V.Envelope := by
  have h0 : ∀ U (v : Γ(V.sheaf, U)), v = 0 := fun U v => @Subsingleton.elim _ (hV U) v 0
  refine ⟨⟨X.ringCatSheaf, 𝟙 _, fun _ => 0, ?_, ?_⟩⟩
  · refine ⟨fun i v => by simp, fun U v a => ?_, fun U v w z _ => by simp, fun U a v => by simp⟩
    rw [h0 _ v, map_zero, mul_zero, zero_mul, sub_zero]
    rw [map_zero (V.anchor U), Derivation.zero_apply]
    exact (map_zero _).symm
  · intro R u g hg
    refine ⟨u, ⟨Category.id_comp u, fun U v => ?_⟩,
      fun φ ⟨h1, _⟩ => (Category.id_comp φ).symm.trans h1⟩
    rw [h0 U v, map_zero, map_zero]
    exact (map_zero _).symm

/-- In `Λ(V)`, functions pulled back from `S` commute with `V` (commutator relation and
verticality). Catches verticality tested only against global functions of `S`, and the opposite
sign of the commutator relation.
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem Envelope.gen_commute_pullback (P : V.Envelope) (U : X.affineOpens) (W : S.Opens)
    (h : (U : X.Opens) ≤ f ⁻¹ᵁ W) (v : Γ(V.sheaf, U)) (t : Γ(S, W)) :
    P.gen U v * P.unit.hom.app _ (X.presheaf.map (homOfLE h).op (f.app W t)) =
      P.unit.hom.app _ (X.presheaf.map (homOfLE h).op (f.app W t)) * P.gen U v := by
  have hr := P.isRepresentation.2.1 U v (X.presheaf.map (homOfLE h).op (f.app W t))
  have h0 : P.unit.hom.app (.op U) (V.anchor U v (X.presheaf.map (homOfLE h).op (f.app W t))) =
      0 := by
    rw [V.vertical U W h v t]
    exact (P.unit.hom.app _).hom.map_zero
  rw [h0] at hr
  exact sub_eq_zero.mp hr

/-- The generators are `𝒪_X`-linear: `gen (a • v) = a * gen v` in `Λ(V)`. Catches a presentation
without this relation, whose envelope is larger than Simpson's `Λ(V)` (on `𝔸¹` with `V = 𝒪 ∂`,
`g' (a ∂) = a ∂ + a'` satisfies the other relations).
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem Envelope.gen_smul (P : V.Envelope) (U : X.Opens) (a : Γ(X, U)) (v : Γ(V.sheaf, U)) :
    P.gen U (a • v) = P.unit.hom.app _ a * P.gen U v :=
  P.isRepresentation.2.2.2 U a v

/-- Catches a dropped linearity relation.
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
theorem Envelope.gen_smul_add_smul (P : V.Envelope) (M : SheafOfModules.{u} P.ring)
    (U : X.Opens) (a : Γ(X, U)) (v w : Γ(V.sheaf, U)) (m : M.val.obj (.op U)) :
    P.gen U (a • v + w) • m = P.unit.hom.app _ a • P.gen U v • m + P.gen U w • m := by
  rw [map_add, add_smul, P.isRepresentation.2.2.2, mul_smul]

namespace DSingModule

variable {hV : V.IsRelativeTangent} {P : V.Envelope} (E : V.DSingModule hV P)

/-- Leibniz rule `∇_v (a e) = a ∇_v e + v(a) e` on affine opens. Catches the opposite sign of
the commutator relation `[v, a] = v(a)` and a sign flip of `∇`.
Catalogue: rt-def-lambda-d-sing-module. -/
theorem connection_smul (U : X.affineOpens) (v : Γ(V.sheaf, U)) (a : Γ(X, U))
    (e : E.module.val.obj (.op U)) :
    E.connection U v (P.unit.hom.app _ a • e) =
      P.unit.hom.app _ a • E.connection U v e + P.unit.hom.app _ (V.anchor U v a) • e := by
  have h := P.isRepresentation.2.1 U v a
  simp only [connection]
  rw [smul_smul, smul_smul, ← add_smul, ← h]
  congr 1
  abel

/-- `∇` is `𝒪_X`-linear in the vector field: `∇_{a v} = a ∇_v`. Catches a dropped linearity
relation in `Λ(V)`.
Catalogue: rt-def-lambda-d-sing-module. -/
theorem connection_smul_left (U : X.Opens) (a : Γ(X, U)) (v : Γ(V.sheaf, U))
    (e : E.module.val.obj (.op U)) :
    E.connection U (a • v) e = P.unit.hom.app _ a • E.connection U v e := by
  simp only [connection]
  rw [P.isRepresentation.2.2.2, mul_smul]

/-- Flatness: `∇_{[v, w]} = [∇_v, ∇_w]` on affine opens. Catches a sign flip of `∇`.
Catalogue: rt-def-lambda-d-sing-module. -/
theorem connection_bracket (U : X.affineOpens) (v w z : Γ(V.sheaf, U))
    (hz : V.anchor U z = ⁅V.anchor U v, V.anchor U w⁆) (e : E.module.val.obj (.op U)) :
    E.connection U z e =
      E.connection U v (E.connection U w e) - E.connection U w (E.connection U v e) := by
  simp only [connection]
  rw [← P.isRepresentation.2.2.1 U v w z hz, sub_smul, mul_smul, mul_smul]

/-- Every `𝒪_X`-coherent `Λ(T(X/S))`-module is a `Λ^{D,sing}`-module. Catches a definition
asking for a vector bundle (local freeness) at the singular fibre.
Catalogue: rt-def-lambda-d-sing-module. -/
theorem exists_module_eq (M : SheafOfModules.{u} P.ring)
    (hM : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)
      ((underlyingModule P.unit).obj M)) : ∃ E : V.DSingModule hV P, E.module = M :=
  ⟨⟨M, hM⟩, rfl⟩

end DSingModule

end InvolutiveVerticalSubsheaf

/-- Degenerate: over the zero sheaf on `Spec ℚ`, `Spec ℚ` itself with the empty frame is a frame
bundle of rank `0`. -/
theorem FrameBundle.nonempty_degenerate :
    Nonempty (FrameBundle (SheafOfModules.free (R := (Spec (.of ℚ)).ringCatSheaf) PEmpty.{1}) 0) :=
  FrameBundle.nonempty_of_isZero Modules.isZero_free_pempty

namespace InvolutiveVerticalSubsheaf

/-- Degenerate: the zero subsheaf of `T(Spec ℚ / Spec ℚ)` (the free sheaf on the empty type, zero
anchor). -/
noncomputable def zeroOfId : InvolutiveVerticalSubsheaf (𝟙 (Spec (.of ℚ))) where
  sheaf := SheafOfModules.free (R := (Spec (.of ℚ)).ringCatSheaf) PEmpty.{1}
  isLocallyFree := inferInstance
  anchor := fun _ => 0
  anchor_injective := fun U => by
    intro a b _
    exact @Subsingleton.elim _ (Modules.subsingleton_of_isZero Modules.isZero_free_pempty _) a b
  anchor_map := by intros; simp
  vertical := by intros; simp
  involutive := fun _ _ _ => by simp

theorem zeroOfId_eq_zero (U : (Spec (.of ℚ)).Opens) (v : Γ(zeroOfId.sheaf, U)) : v = 0 :=
  @Subsingleton.elim _ (Modules.subsingleton_of_isZero Modules.isZero_free_pempty U) v 0

/-- Degenerate: `𝒪_{Spec ℚ}`, with unit `𝟙` and `gen = 0`, is the envelope of the zero
subsheaf `zeroOfId`. -/
noncomputable def Envelope.degenerate : zeroOfId.Envelope where
  ring := (Spec (.of ℚ)).ringCatSheaf
  unit := 𝟙 _
  gen := fun _ => 0
  isRepresentation := by
    refine ⟨fun i v => by simp, fun U v a => ?_, fun U v w z _ => by simp, fun U a v => by simp⟩
    rw [zeroOfId_eq_zero _ v, map_zero, mul_zero, zero_mul, sub_zero]
    rw [map_zero (zeroOfId.anchor U), Derivation.zero_apply]
    exact (map_zero _).symm
  universal := by
    intro R u g hg
    refine ⟨u, ⟨Category.id_comp u, fun U v => ?_⟩,
      fun φ ⟨h1, _⟩ => (Category.id_comp φ).symm.trans h1⟩
    rw [zeroOfId_eq_zero U v, map_zero, map_zero]
    exact (map_zero _).symm

/-- A zero `𝒪`-module is finitely presented (empty presentation). -/
theorem isFinitePresentation_of_isZero' {Z : Scheme.{u}} {E : Z.Modules} (hE : IsZero E) :
    SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) E := by
  let P : SheafOfModules.Presentation (R := Z.ringCatSheaf) E :=
    SheafOfModules.presentationOfIsCokernelFree
      (𝟙 (SheafOfModules.free (R := Z.ringCatSheaf) PEmpty)) (0 : _ ⟶ E)
      comp_zero (CokernelCofork.IsColimit.ofEpiOfIsZero _ inferInstance hE)
  let Q : SheafOfModules.QuasicoherentData (R := Z.ringCatSheaf) E := P.quasicoherentData
  constructor
  refine ⟨Q.shrink, ?_⟩
  constructor
  intro i
  exact ⟨⟨inferInstanceAs (Finite PEmpty)⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩

/-- Degenerate: the zero module over the degenerate envelope `𝒪_{Spec ℚ}` of the zero subsheaf
(for `𝟙 (Spec ℚ)` every `V` is the relative tangent sheaf). -/
noncomputable def DSingModule.degenerate :
    zeroOfId.DSingModule (isRelativeTangent_of_id zeroOfId) Envelope.degenerate where
  module := SheafOfModules.free (R := (Spec (.of ℚ)).ringCatSheaf) PEmpty.{1}
  coherent := isFinitePresentation_of_isZero'
    ((SheafOfModules.restrictScalars _).map_isZero Modules.isZero_free_pempty)

end InvolutiveVerticalSubsheaf

/-- Degenerate: the zero sheaf on `Spec ℚ` with the zero operator, `W` the zero sheaf. -/
noncomputable def Modules.SheafWithOperator.degenerate :
    Modules.SheafWithOperator (SheafOfModules.free (R := (Spec (.of ℚ)).ringCatSheaf) PEmpty.{1})
    where
  sheaf := SheafOfModules.free (R := (Spec (.of ℚ)).ringCatSheaf) PEmpty.{1}
  operator := Modules.isZero_free_pempty.to_ _

/-- The presheaf map `𝒪 ⟶ a(𝒪 ⊗ 𝒪)`, `e ↦ e ⊗ 1` followed by sheafification. -/
noncomputable def Modules.unitTensorPre (X : Scheme.{u}) :
    (SheafOfModules.forget _).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (SheafOfModules.forget _).obj ((Modules.tensorRight (SheafOfModules.unit X.ringCatSheaf)).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
  let P₀ : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (SheafOfModules.forget _).obj (SheafOfModules.unit X.ringCatSheaf)
  let α : X.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ X.ringCatSheaf.obj := 𝟙 X.ringCatSheaf.obj
  haveI : Presheaf.IsLocallyInjective (_root_.Opens.grothendieckTopology X) α :=
    Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id
  haveI : Presheaf.IsLocallySurjective (_root_.Opens.grothendieckTopology X) α :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id
  let η := (_root_.PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) α).unit.app
    (MonoidalCategory.tensorObj P₀ P₀)
  let φ := (MonoidalCategory.rightUnitor P₀).inv ≫ η
  _root_.PresheafOfModules.homMk ((_root_.PresheafOfModules.toPresheaf _).map φ)
    (fun X r m => (φ.app X).hom.map_smul r m)

/-- The operator `e ↦ e ⊗ 1 : 𝒪_X ⟶ 𝒪_X ⊗ 𝒪_X`. -/
noncomputable def Modules.unitTensor (X : Scheme.{u}) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (Modules.tensorRight (SheafOfModules.unit X.ringCatSheaf)).obj
        (SheafOfModules.unit X.ringCatSheaf) :=
  (SheafOfModules.fullyFaithfulForget _).preimage (Modules.unitTensorPre X)

/-- `e ↦ e ⊗ 1 : 𝒪_X ⟶ 𝒪_X ⊗ 𝒪_X` is a monomorphism. -/
theorem Modules.mono_unitTensor (X : Scheme.{u}) : Mono (Modules.unitTensor X) := by
  let P₀ : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (SheafOfModules.forget _).obj (SheafOfModules.unit X.ringCatSheaf)
  let α : X.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ X.ringCatSheaf.obj := 𝟙 X.ringCatSheaf.obj
  have : Presheaf.IsLocallyInjective (_root_.Opens.grothendieckTopology X) α :=
    Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id
  have : Presheaf.IsLocallySurjective (_root_.Opens.grothendieckTopology X) α :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id
  have e : MonoidalCategory.tensorObj P₀ P₀ ≅
      (SheafOfModules.forget _ ⋙ _root_.PresheafOfModules.restrictScalars α).obj
        (SheafOfModules.unit X.ringCatSheaf) :=
    MonoidalCategory.rightUnitor P₀ ≪≫ Iso.refl _
  have hη := (_root_.PresheafOfModules.sheafificationAdjunction
    (R := X.ringCatSheaf) α).isIso_unit_app_of_iso e
  refine (SheafOfModules.forget _).mono_of_mono_map ?_
  rw [show (SheafOfModules.forget _).map (Modules.unitTensor X) = Modules.unitTensorPre X from
    (SheafOfModules.fullyFaithfulForget _).map_preimage _]
  refine (_root_.PresheafOfModules.toPresheaf _).mono_of_mono_map ?_
  change Mono ((_root_.PresheafOfModules.toPresheaf _).map ((MonoidalCategory.rightUnitor P₀).inv ≫
    (_root_.PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) α).unit.app
    (MonoidalCategory.tensorObj P₀ P₀)))
  have : IsIso ((MonoidalCategory.rightUnitor P₀).inv ≫
    (_root_.PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) α).unit.app
    (MonoidalCategory.tensorObj P₀ P₀)) := IsIso.comp_isIso' inferInstance hη
  infer_instance

/-- Multiplication by a global function `s ∈ Γ(X, ⊤)` on `𝒪_X`. -/
noncomputable def Modules.mulSection (s : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm
    (_root_.PresheafOfModules.sectionsMk (fun U => X.presheaf.map (homOfLE le_top).op s)
      (fun U V f => by
        change X.presheaf.map f (X.presheaf.map _ s) = _
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl))

/-- Distinct global functions multiply differently. -/
theorem Modules.mulSection_injective : Function.Injective (Modules.mulSection (X := X)) := by
  intro s t h
  have h' := congrArg (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv h
  simp only [Modules.mulSection, Equiv.apply_symm_apply] at h'
  have := congrArg (fun σ => σ.val (.op ⊤)) h'
  change X.presheaf.map (homOfLE le_top).op s = X.presheaf.map (homOfLE le_top).op t at this
  simpa using this

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]`. -/
noncomputable abbrev affineLineQ : Scheme.{0} := Spec (.of (Polynomial ℚ))

/-- The coordinate `x ∈ Γ(𝔸¹_ℚ, ⊤)`. -/
noncomputable def affineLineQ.coord : Γ(affineLineQ, ⊤) :=
  (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv.hom Polynomial.X

/-- The constant `c ∈ Γ(𝔸¹_ℚ, ⊤)`. -/
noncomputable def affineLineQ.const (c : ℚ) : Γ(affineLineQ, ⊤) :=
  (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv.hom (Polynomial.C c)

/-- Non-degenerate: the operator `ψ = x · (e ↦ e ⊗ 1) : 𝒪 → 𝒪 ⊗ 𝒪` of `𝒪_{𝔸¹_ℚ}` with values in
`W = 𝒪_{𝔸¹_ℚ}` (multiplication by the coordinate, then `e ↦ e ⊗ 1`). -/
noncomputable def Modules.SheafWithOperator.coordOperatorLine :
    Modules.SheafWithOperator (SheafOfModules.unit affineLineQ.ringCatSheaf) where
  sheaf := SheafOfModules.unit affineLineQ.ringCatSheaf
  operator := Modules.mulSection affineLineQ.coord ≫ Modules.unitTensor affineLineQ

/-- Non-degeneracy of `coordOperatorLine`: `ψ = x · (e ⊗ 1)` is not a constant multiple
`c · (e ⊗ 1)`, `c ∈ ℚ`, of the identity operator `e ↦ e ⊗ 1`. -/
theorem Modules.SheafWithOperator.coordOperatorLine_ne (c : ℚ) :
    coordOperatorLine.operator ≠
      Modules.mulSection (affineLineQ.const c) ≫ Modules.unitTensor affineLineQ := by
  intro h
  have := Modules.mono_unitTensor affineLineQ
  have h1 := Modules.mulSection_injective ((cancel_mono (Modules.unitTensor _)).1 h)
  have h2 := congrArg (Scheme.ΓSpecIso (.of (Polynomial ℚ))).hom.hom h1
  simp only [affineLineQ.coord, affineLineQ.const] at h2
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h2
  exact Polynomial.X_ne_C c h2

end AlgebraicGeometry.Scheme
