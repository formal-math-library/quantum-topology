import Canon.AlgebraicGeometry.Moduli.SemistableSheaf
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.FinitePresentation
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.CoherentPresentation
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.StatementNotions.RankOne
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Stability on schemes that are finite over a field

The Hilbert polynomials of a scheme that is finite over a field are the dimensions of the spaces of
global sections, and all slopes are zero. So a coherent sheaf is stable exactly when it has no
coherent subsheaves but zero and itself, and the structure sheaf is stable if the functions form a
field, but not if there are zero divisors.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Modules

noncomputable section

namespace ComplementaryLemmas.FinitePolarisation

variable {Y : Scheme.{u}}

/-- A point lies in the support exactly when the stalk is not zero. -/
theorem notMem_support_iff (M : Y.Modules) (y : Y) : y ∉ M.support ↔ IsZeroAt M y := by
  refine not_not.trans (AddCommGrpCat.isZero_iff_subsingleton.trans ?_)
  exact ⟨fun h a => h.elim a 0, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩

/-- A sheaf on a discrete scheme has dimension zero, unless it is zero. -/
theorem dimension_eq_zero [DiscreteTopology Y] {M : Y.Modules} (h : ¬ IsZero M) :
    M.dimension = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ M.support := by
    by_contra! h'
    exact h (isZero_of_forall_isZeroAt fun y => (notMem_support_iff M y).1 (h' y))
  exact (topologicalKrullDim_zero_of_discreteTopology _).antisymm (Order.krullDim_nonneg_iff.2
    ⟨⟨{⟨y, hy⟩}, isIrreducible_singleton, isClosed_discrete _⟩⟩)

/-- The zero sheaf has no sections other than zero. -/
theorem eq_zero_of_isZero {M : Y.Modules} (h : IsZero M) {U : Y.Opens} (x : Γ(M, U)) : x = 0 :=
  congrArg (fun φ : M ⟶ M => φ.app U x) (h.eq_of_src (𝟙 M) 0)

/-- The zero sheaf has dimension `⊥`. -/
theorem dimension_eq_bot {M : Y.Modules} (h : IsZero M) : M.dimension = ⊥ := by
  have : IsEmpty M.support := ⟨fun y => (notMem_support_iff M y).2 (fun a => by
    obtain ⟨U, hy, s, rfl⟩ := M.presheaf.exists_germ_eq a
    rw [eq_zero_of_isZero h s]
    exact map_zero _) y.2⟩
  exact Order.krullDim_eq_bot_iff.2 ⟨fun s => isEmptyElim s.isIrreducible.nonempty.some⟩

/-- Tensoring with the structure sheaf is the identity. -/
def twistIso {L : Y.Modules} (e : L ≅ SheafOfModules.unit Y.ringCatSheaf) :
    Modules.tensorRight L ≅ 𝟭 Y.Modules :=
  let F := SheafOfModules.forget.{u} Y.ringCatSheaf
  let C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
  Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
    ((MonoidalCategory.tensoringRight C).mapIso (F.mapIso e) ≪≫
      MonoidalCategory.rightUnitorNatIso C) _) ≪≫
    (asIso (@_root_.PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _
      (𝟙 Y.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
      (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).counit
      :)

section Sections

variable {k : Type u} [Field k] (p : Y ⟶ Spec (.of k)) {E F : Y.Modules}

/-- The elements of the ground field as functions. -/
def constants : k →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom

/-- The global sections, as a vector space over the ground field. -/
def Sections (_p : Y ⟶ Spec (.of k)) (E : Y.Modules) : Type u :=
  Γ(E, ⊤)

instance : AddCommGroup (Sections p E) :=
  inferInstanceAs (AddCommGroup Γ(E, ⊤))

instance : Module k (Sections p E) :=
  Module.compHom Γ(E, ⊤) (constants p)

/-- The map of global sections. -/
def sectionsMap (φ : E ⟶ F) : Sections p E →ₗ[k] Sections p F where
  toFun := φ.app ⊤
  map_add' := map_add _
  map_smul' c x := Hom.app_smul φ (constants p c) x

/-- Isomorphic sheaves have as many sections. -/
theorem finrank_of_iso (φ : E ≅ F) :
    Module.finrank k (Sections p E) = Module.finrank k (Sections p F) :=
  (LinearEquiv.ofLinearMap (sectionsMap p φ.hom) (sectionsMap p φ.inv)
    (LinearMap.ext fun x => congrArg (fun ψ : F ⟶ F => ψ.app ⊤ x) φ.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun ψ : E ⟶ E => ψ.app ⊤ x) φ.hom_inv_id)).finrank_eq

/-- Every sheaf is flat over a field. -/
theorem isStalkwiseFlatOver (E : Y.Modules) : E.IsStalkwiseFlatOver p := fun y => by
  have h : IsField ((Spec (.of k)).presheaf.stalk (p y)) := by
    rw [(Subsingleton.elim _ _ : p y = genericPoint (Spec (.of k)))]
    exact Field.toIsField (Spec (.of k)).functionField
  intro M
  let _ := h.toField
  infer_instance

variable [IsFinite p]

include p in
/-- A scheme that is finite over a field is affine. -/
theorem isAffine : IsAffine Y :=
  isAffine_of_isAffineHom p

/-- There are finitely many independent functions. -/
theorem finite_constants : (constants p).Finite :=
  (IsFinite.finite_app (f := p) ⊤ (isAffineOpen_top _)).comp
    (.of_surjective _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)

/-- Coherent sheaves have finite-dimensional spaces of sections. -/
theorem finite_sections (E : Y.Modules) [SheafOfModules.IsFinitePresentation.{u}
    (R := Y.ringCatSheaf) E] : Module.Finite k (Sections p E) := by
  have := isAffine p
  have h := hasFiniteSections_of_isFinitePresentation E ⊤ (isAffineOpen_top Y)
  let _ : Algebra k Γ(Y, ⊤) := (constants p).toAlgebra
  let _ : Module Γ(Y, ⊤) (Sections p E) := inferInstanceAs (Module Γ(Y, ⊤) Γ(E, ⊤))
  have : IsScalarTower k Γ(Y, ⊤) (Sections p E) := ⟨fun a b x => mul_smul (constants p a) b x⟩
  have : Module.Finite k Γ(Y, ⊤) := finite_constants p
  have : Module.Finite Γ(Y, ⊤) (Sections p E) := h
  exact Module.Finite.trans Γ(Y, ⊤) _

/-- The dimension of the space of sections is additive. -/
theorem finrank_sections {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₂ : SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf) S.X₂)
    (h₃ : SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf) S.X₃) :
    Module.finrank k (Sections p S.X₂) =
      Module.finrank k (Sections p S.X₁) + Module.finrank k (Sections p S.X₃) := by
  have := isAffine p
  have := isQuasicoherent_of_isFinitePresentation S.X₂
  have := isQuasicoherent_of_isFinitePresentation S.X₃
  have := finite_sections p S.X₂
  have := hS.mono_f
  have := hS.epi_g
  have hf : Function.Injective (sectionsMap p S.f) := app_injective_of_mono S.f ⊤
  have hg : Function.Surjective (sectionsMap p S.g) :=
    app_surjective_of_epi (isAffineOpen_top Y) S.g
  have hfg : LinearMap.ker (sectionsMap p S.g) = LinearMap.range (sectionsMap p S.f) := by
    refine le_antisymm (fun x hx => exists_app_eq_of_exact hS.exact ⊤ x hx) ?_
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.app ⊤ x) S.zero
  rw [← LinearMap.finrank_range_add_finrank_ker (sectionsMap p S.g), hfg,
    LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.2 hg, finrank_top, add_comm]

include p in
/-- A scheme that is finite over a field is Artinian. -/
theorem isLocallyArtinian : IsLocallyArtinian Y := by
  have := isAffine p
  let _ : Algebra k Γ(Y, ⊤) := (constants p).toAlgebra
  have : Module.Finite k Γ(Y, ⊤) := finite_constants p
  have : IsArtinianRing Γ(Y, ⊤) := IsArtinianRing.of_finite k _
  exact IsLocallyArtinian.of_isImmersion Y.isoSpec.hom

/-- A coherent sheaf without global sections is zero. -/
theorem finrank_eq_zero_iff (E : Y.Modules) [SheafOfModules.IsFinitePresentation.{u}
    (R := Y.ringCatSheaf) E] : Module.finrank k (Sections p E) = 0 ↔ IsZero E := by
  have := finite_sections p E
  have := isAffine p
  have := isQuasicoherent_of_isFinitePresentation E
  rw [Module.finrank_zero_iff]
  refine ⟨fun (h : Subsingleton Γ(E, ⊤)) => isZero_of_forall_isZeroAt fun y => ?_,
    fun h => ⟨fun x y => (eq_zero_of_isZero h x).trans (eq_zero_of_isZero h y).symm⟩⟩
  · rw [isZeroAt_iff_notMem_support (isAffineOpen_top Y) (show y ∈ (⊤ : Y.Opens) from trivial),
      Module.support_eq_empty]
    exact Set.notMem_empty _

/-- The dimension of a coherent sheaf is zero, unless it is zero. -/
theorem dimension_eq (E : Y.Modules) [SheafOfModules.IsFinitePresentation.{u}
    (R := Y.ringCatSheaf) E] :
    E.dimension = if Module.finrank k (Sections p E) = 0 then ⊥ else 0 := by
  have := isLocallyArtinian p
  split_ifs with h
  · exact dimension_eq_bot ((finrank_eq_zero_iff p E).1 h)
  · exact dimension_eq_zero fun h' => h ((finrank_eq_zero_iff p E).2 h')

/-- The Hilbert polynomial data of a scheme that is finite over a field. -/
def data {L : Y.Modules} (e : L ≅ SheafOfModules.unit Y.ringCatSheaf) :
    Y.HilbertPolynomialData where
  baseField := k
  structureMorphism := p
  lineBundle := L
  isLocallyFreeOfRank_lineBundle :=
    StatementNotions.isLocallyFreeOfRank_one ((isInvertible_unit Y).of_iso e.symm)
  twist_additive := Functor.additive_of_iso (twistIso e).symm
  isFinitePresentation_twist E h :=
    (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso ((twistIso e).app E).symm h
  shortExact_twist S hS _ _ _ := by
    have : (Modules.tensorRight L).Additive := Functor.additive_of_iso (twistIso e).symm
    exact ShortComplex.shortExact_of_iso (S.mapNatIso (twistIso e).symm) hS
  eulerChar E := Module.finrank k (Sections p E)
  eulerChar_additive S hS h₁ h₂ h₃ := by exact_mod_cast finrank_sections p hS h₂ h₃
  eulerChar_eq_finrank_global _ _ := ⟨0, fun _ _ => rfl⟩
  hilbertPoly E := Polynomial.C (Module.finrank k (Sections p E) : ℚ)
  hilbertPoly_eval E h n := by
    rw [Polynomial.eval_C, Int.cast_natCast, Nat.cast_inj]
    clear h
    induction n generalizing E with
    | zero => rfl
    | succ n ih => exact (finrank_of_iso p ((twistIso e).app E)).symm.trans (ih _)
  degree_hilbertPoly E hE := by
    rw [dimension_eq p E]
    split_ifs with h
    · simp [h]
    · rw [Polynomial.degree_C (Nat.cast_ne_zero.2 h)]
      rfl

section Stability

variable {L : Y.Modules} (e : L ≅ SheafOfModules.unit Y.ringCatSheaf)

/-- The rank of a coherent sheaf is the dimension of its space of sections. -/
theorem rank_data (E : Y.Modules) : (data p e).rank E = Module.finrank k (Sections p E) := by
  change (Polynomial.C _).leadingCoeff * _ = _
  rw [Polynomial.leadingCoeff_C]
  change _ * (((Polynomial.C _).natDegree.factorial : ℕ) : ℚ) = _
  rw [Polynomial.natDegree_C, Nat.factorial_zero, Nat.cast_one, mul_one]

/-- All slopes are zero. -/
theorem slope_data (E : Y.Modules) : (data p e).slope E = 0 := by
  have h : (data p e).secondCoeff E = 0 := if_pos (Polynomial.natDegree_C _)
  rw [HilbertPolynomialData.slope, h, zero_div]

/-- Every coherent sheaf is semistable. -/
theorem isSlopeSemistable (E : Y.Modules) [h : SheafOfModules.IsFinitePresentation.{u}
    (R := Y.ringCatSheaf) E] : (data p e).IsSlopeSemistable E :=
  ⟨h, fun F i _ hF => by
    have := isLocallyArtinian p
    rw [dimension_eq_zero hF, dimension_eq_zero fun hE => hF (IsZero.of_mono i hE)],
    fun F _ _ => by rw [slope_data, slope_data]⟩

/-- A coherent sheaf is stable exactly when it has no coherent subsheaves other than zero and
itself. -/
theorem isSlopeStable_iff (E : Y.Modules) [h : SheafOfModules.IsFinitePresentation.{u}
    (R := Y.ringCatSheaf) E] : (data p e).IsSlopeStable E ↔ ¬ IsZero E ∧ ∀ ⦃F : Y.Modules⦄
      (i : F ⟶ E) [Mono i], SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf) F →
        ¬ IsZero F → Module.finrank k (Sections p E) ≤ Module.finrank k (Sections p F) := by
  have := isLocallyArtinian p
  have hpure : E.IsPure := fun F i _ hF => by
    rw [dimension_eq_zero hF, dimension_eq_zero fun hE => hF (IsZero.of_mono i hE)]
  refine ⟨fun ⟨_, h₀, hs⟩ => ⟨h₀, fun F i _ hF hF' => ?_⟩, fun ⟨h₀, hs⟩ =>
    ⟨⟨h, hpure, fun F _ _ => ?_⟩, h₀, fun F hF hF' hr => ?_⟩⟩
  · by_contra! hlt
    let j := Subobject.underlyingIso i
    have := hs (Subobject.mk i)
      ((SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso j.symm hF)
      (fun h => hF' (h.of_iso j.symm)) (by
        rw [rank_data, rank_data, finrank_of_iso p j]
        exact_mod_cast hlt)
    rw [slope_data, slope_data] at this
    exact lt_irrefl _ this
  · rw [slope_data, slope_data]
  · rw [rank_data, rank_data] at hr
    exact absurd (hs F.arrow hF hF') (not_le.2 (by exact_mod_cast hr))

end Stability

section StructureSheaf

variable {E : Y.Modules} (φ : E ≅ SheafOfModules.unit Y.ringCatSheaf)

include φ in
/-- The structure sheaf is coherent. -/
theorem coherent_of_iso : coherent E := by
  have h : coherent (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) := by
    obtain ⟨q, hq, -⟩ := StatementNotions.isLocallyFreeOfRank_one (isInvertible_unit Y)
    have := q.isLocallyFree
    exact ⟨inferInstance, fun U _ => Module.Finite.self Γ(Y, U)⟩
  exact (coherent (X := Y)).prop_of_iso φ.symm h

/-- The global sections of the structure sheaf are the functions. -/
def functions : Γ(E, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) :=
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  LinearEquiv.ofLinearMap (show Γ(E, ⊤) →ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) from φ.hom.appLinearMap ⊤)
    (show Γ(Y, ⊤) →ₗ[Γ(Y, ⊤)] Γ(E, ⊤) from φ.inv.appLinearMap ⊤)
    (LinearMap.ext fun x => congrArg (fun ψ : O ⟶ O => Hom.app ψ ⊤ x) φ.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun ψ : E ⟶ E => Hom.app ψ ⊤ x) φ.hom_inv_id)

variable {L : Y.Modules} (e : L ≅ SheafOfModules.unit Y.ringCatSheaf)

include φ

/-- **The structure sheaf is stable if the functions form a field.** -/
theorem isSlopeStable_of_isField (h : IsField Γ(Y, ⊤)) : (data p e).IsSlopeStable E := by
  have := isLocallyArtinian p
  have := isFinitePresentation_of_coherent (coherent_of_iso φ)
  have := finite_sections p E
  refine (isSlopeStable_iff p e E).2 ⟨fun h₀ => ?_, fun F i _ _ hF => ?_⟩
  · obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
    exact hxy ((functions φ).symm.injective
      ((eq_zero_of_isZero h₀ _).trans (eq_zero_of_isZero h₀ _).symm))
  · have := finite_sections p F
    obtain ⟨x, hx⟩ : ∃ x : Γ(F, ⊤), x ≠ 0 := by
      by_contra! h'
      have : Subsingleton (Sections p F) := ⟨fun x y => (h' x).trans (h' y).symm⟩
      exact hF ((finrank_eq_zero_iff p F).1 Module.finrank_zero_of_subsingleton)
    let u := functions φ (i.app ⊤ x)
    have hu : u ≠ 0 := fun hu => hx (app_injective_of_mono i ⊤
      (((functions φ).map_eq_zero_iff.1 hu).trans (map_zero _).symm))
    obtain ⟨v, hv⟩ := h.mul_inv_cancel hu
    have hs : Function.Surjective (sectionsMap p i) := fun (y : Γ(E, ⊤)) => by
      refine ⟨(functions φ y * v) • x, (functions φ).injective ?_⟩
      refine (congrArg _ (Hom.app_smul i _ x)).trans (((functions φ).map_smul _ _).trans ?_)
      change functions φ y * v * u = functions φ y
      rw [mul_assoc, mul_comm v, hv, mul_one]
    rw [← finrank_top k (Sections p E), ← LinearMap.range_eq_top.2 hs]
    exact LinearMap.finrank_range_le _

/-- **The structure sheaf is not stable if there are zero divisors.** -/
theorem not_isSlopeStable_of_mul_eq_zero {a b : Γ(Y, ⊤)} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 0) : ¬ (data p e).IsSlopeStable E := fun h => by
  have := isLocallyArtinian p
  have hE := coherent_of_iso φ
  have := hE.1
  have := isFinitePresentation_of_coherent hE
  have := finite_sections p E
  let f := scale E a
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f)
  have hf (x : Γ(E, ⊤)) : functions φ (f.app ⊤ x) = a * functions φ x :=
    ((functions φ).map_smul _ x).trans
      (congrArg (fun r : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) => r a * functions φ x) (Y.presheaf.map_id _))
  have : Mono S.f := inferInstanceAs (Mono (kernel.ι f))
  obtain ⟨y, hy⟩ := exists_app_eq_of_exact hS ⊤ ((functions φ).symm b)
    ((functions φ).injective ((hf _).trans (by simp [hab])))
  have hle := ((isSlopeStable_iff p e E).1 h).2 (kernel.ι f)
    (isFinitePresentation_of_coherent (coherent_kernel f hE)) fun h₀ => hb <| by
      rw [eq_zero_of_isZero h₀ y] at hy
      exact (functions φ).symm.map_eq_zero_iff.1 (hy.symm.trans (map_zero _))
  have hi : Function.Injective (sectionsMap p (kernel.ι f)) := app_injective_of_mono _ ⊤
  have hr := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (hle.trans (LinearMap.finrank_range_of_inj hi).ge))
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 hr ((functions φ).symm 1)
  have h₁ : f.app ⊤ ((functions φ).symm 1) = 0 :=
    (congrArg _ hz.symm).trans (congrArg (fun ψ : kernel f ⟶ E => ψ.app ⊤ z) (kernel.condition f))
  refine ha ?_
  rw [← mul_one a, ← (functions φ).apply_symm_apply 1, ← hf, h₁, map_zero]

end StructureSheaf

end Sections

section Constants

variable {k K : Type u} [Field k] [Field K]

/-- Constants are pulled back to constants. -/
theorem appTop_constants {Z : Scheme.{u}} (δ : Z ⟶ Y) (p : Y ⟶ Spec (.of k)) (c : k) :
    δ.appTop (constants p c) = constants (δ ≫ p) c := by
  rw [constants, constants, Scheme.Hom.comp_appTop]
  rfl

/-- Constants of a smaller field. -/
theorem constants_comp_map (p : Y ⟶ Spec (.of K)) (ι : k →+* K) (c : k) :
    constants (p ≫ Spec.map (CommRingCat.ofHom ι)) c = constants p (ι c) := by
  have h := congrArg (fun φ => p.appTop (φ c))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ι))
  rw [constants, constants, Scheme.Hom.comp_appTop]
  exact h.symm

end Constants

section Relative

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]

/-- A finite morphism, polarised by the structure sheaf. -/
def polarisation : RelativePolarisation f where
  twistingSheaf := SheafOfModules.unit X.ringCatSheaf
  isLocallyFree := by
    obtain ⟨q, hq, -⟩ := StatementNotions.isLocallyFreeOfRank_one (isInvertible_unit X)
    exact q.isLocallyFree
  fibre K _ s := data (pullback.snd f s) (Modules.pullbackUnitIso (pullback.fst f s))
  baseField_fibre K _ s := ⟨RingEquiv.refl K,
    (congrArg _ (Spec.map_id _)).trans (Category.comp_id (pullback.snd f s))⟩
  twist_fibre _ _ _ := rfl

/-- **Over a rational point the structure sheaf is stable**, if the functions on `X` form a field
and `S` is a point. -/
theorem isSlopeStable_fibre {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) [IsIso s]
    (h : IsField Γ(X, ⊤)) {E : (pullback f s).Modules}
    (φ : E ≅ SheafOfModules.unit (pullback f s).ringCatSheaf) :
    ((polarisation f).fibre K s).IsSlopeStable E :=
  have : IsIso (pullback.fst f s).appTop := inferInstanceAs (IsIso ((pullback.fst f s).app ⊤))
  isSlopeStable_of_isField _ φ (Modules.pullbackUnitIso _)
    ((asIso (pullback.fst f s).appTop).symm.commRingCatIsoToRingEquiv.toMulEquiv.isField h)

end Relative

end ComplementaryLemmas.FinitePolarisation
