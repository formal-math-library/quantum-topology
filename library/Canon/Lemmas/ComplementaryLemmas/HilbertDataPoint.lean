import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Slope
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.FinitePresentation
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Free

/-!
# The Hilbert polynomial data of a point

On the spectrum of a field `k` a coherent sheaf is a finite-dimensional vector space. Its Euler
characteristic and its Hilbert polynomial are the dimension.

## Main results

* `ComplementaryLemmas.HilbertDataPoint.data`: the Hilbert polynomial data of `Spec k`, polarised by the
  structure sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Modules

noncomputable section

namespace ComplementaryLemmas.HilbertDataPoint

/-- Tensoring with the free module on one generator is the identity. -/
def twistIso (X : Scheme.{u}) :
    Modules.tensorRight (SheafOfModules.free (ULift.{u} (Fin 1)) : X.Modules) ≅ 𝟭 X.Modules :=
  let F := SheafOfModules.forget.{u} X.ringCatSheaf
  let C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)
  let _ : Unique (ULift.{u} (Fin 1)) := Equiv.ulift.unique
  let e : (SheafOfModules.free (ULift.{u} (Fin 1)) : X.Modules) ≅
    SheafOfModules.unit X.ringCatSheaf := coproductUniqueIso _
  Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
    ((MonoidalCategory.tensoringRight C).mapIso (F.mapIso e) ≪≫
      MonoidalCategory.rightUnitorNatIso C) _) ≪≫
    (asIso (@_root_.PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _
      (𝟙 X.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
      (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).counit
      :)

/-- Tensoring with the free module on one generator is additive. -/
theorem additive_twist (X : Scheme.{u}) : (Modules.tensorRight
    (SheafOfModules.free (ULift.{u} (Fin 1)) : X.Modules)).Additive :=
  Functor.additive_of_iso (twistIso X).symm

attribute [local instance] additive_twist

variable {k : Type u} [Field k]

/-- The vector space of global sections. -/
abbrev sections (E : (Spec (.of k)).Modules) : ModuleCat k :=
  (moduleSpecΓFunctor (R := .of k)).obj E

/-- Isomorphic sheaves have as many sections. -/
theorem finrank_of_iso {E F : (Spec (.of k)).Modules} (e : E ≅ F) :
    Module.finrank k (sections E) = Module.finrank k (sections F) :=
  ((moduleSpecΓFunctor (R := .of k)).mapIso e).toLinearEquiv.finrank_eq

/-- Coherent sheaves have finite-dimensional sections. -/
theorem finite_sections (E : (Spec (.of k)).Modules) [SheafOfModules.IsFinitePresentation.{u}
    (R := (Spec (.of k)).ringCatSheaf) E] : Module.Finite k (sections E) := by
  have h := hasFiniteSections_of_isFinitePresentation E ⊤ (isAffineOpen_top _)
  let e := ΓSpecIso (.of k)
  have : RingHomSurjective e.hom.hom := ⟨e.commRingCatIsoToRingEquiv.surjective⟩
  let f : Γ(E, ⊤) →ₛₗ[e.hom.hom] sections E :=
    { toFun := id
      map_add' _ _ := rfl
      map_smul' c x := congrArg (fun c : Γ(Spec (.of k), ⊤) => c • x)
        (e.commRingCatIsoToRingEquiv.symm_apply_apply c).symm }
  exact Module.Finite.of_surjective f Function.surjective_id

/-- The functor of sections has a left adjoint. -/
theorem isRightAdjoint : (moduleSpecΓFunctor (R := .of k)).IsRightAdjoint :=
  tilde.adjunction.isRightAdjoint

attribute [local instance] isRightAdjoint

/-- Sections are exact on coherent sheaves. -/
theorem shortExact_sections {S : ShortComplex (Spec (.of k)).Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (moduleSpecΓFunctor (R := .of k))).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono ((moduleSpecΓFunctor (R := .of k)).map S.f))
      epi_g := (ModuleCat.epi_iff_surjective _).2 (exists_app_top_eq_of_epi S.g) }

/-- The stalk at the point is the space of sections. -/
theorem mem_support_iff (E : (Spec (.of k)).Modules) (x : Spec (.of k)) :
    x ∈ E.support ↔ Nontrivial (sections E) := by
  have top {U : (Spec (.of k)).Opens} (hU : x ∈ U) : U = ⊤ :=
    top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hU
  refine ((not_congr AddCommGrpCat.isZero_iff_subsingleton).trans (not_congr ?_)).trans
    not_subsingleton_iff_nontrivial
  refine ⟨fun h => ⟨fun a b => ?_⟩, fun (h : Subsingleton Γ(E, ⊤)) => ⟨fun s t => ?_⟩⟩
  · obtain ⟨W, hW, i, j, h⟩ := TopCat.Presheaf.germ_eq E.presheaf x (U := ⊤) (V := ⊤) trivial
      trivial a b (Subsingleton.elim _ _)
    obtain rfl := top hW
    rwa [Subsingleton.elim i (𝟙 _), Subsingleton.elim j (𝟙 _), op_id, E.presheaf.map_id] at h
  · obtain ⟨U, hU, a, rfl⟩ := E.presheaf.exists_germ_eq s
    obtain ⟨V, hV, b, rfl⟩ := E.presheaf.exists_germ_eq t
    obtain rfl := top hU
    obtain rfl := top hV
    exact congrArg _ (h.elim a b)

/-- A sheaf on the point has dimension zero, unless it is zero. -/
theorem dimension_eq (E : (Spec (.of k)).Modules) [Module.Finite k (sections E)] :
    E.dimension = if Module.finrank k (sections E) = 0 then ⊥ else 0 := by
  split_ifs with h
  · have : IsEmpty E.support := ⟨fun x => not_nontrivial_iff_subsingleton.2
      (Module.finrank_zero_iff.1 h) ((mem_support_iff E x).1 x.2)⟩
    exact Order.krullDim_eq_bot_iff.2 ⟨fun s => isEmptyElim s.isIrreducible.nonempty.some⟩
  · have x : E.support := ⟨default, (mem_support_iff E _).2
      (Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h))⟩
    have : Subsingleton E.support := inferInstance
    exact (topologicalKrullDim_zero_of_discreteTopology _).antisymm (Order.krullDim_nonneg_iff.2
      ⟨⟨{x}, isIrreducible_singleton, isClosed_discrete _⟩⟩)

variable (k) in
/-- **The Hilbert polynomial data of a point**, polarised by the structure sheaf: the Euler
characteristic and the Hilbert polynomial are the dimension of the space of sections. -/
def data : (Spec (.of k)).HilbertPolynomialData where
  baseField := k
  structureMorphism := 𝟙 _
  lineBundle := SheafOfModules.free (ULift.{u} (Fin 1))
  isLocallyFreeOfRank_lineBundle :=
    ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin 1))).localGeneratorsData,
      inferInstance, fun _ => ⟨Equiv.ulift⟩⟩
  isFinitePresentation_twist E h :=
    (SheafOfModules.isFinitePresentation (Spec (.of k)).ringCatSheaf).prop_of_iso
      ((twistIso _).app E).symm h
  shortExact_twist S hS _ _ _ :=
    ShortComplex.shortExact_of_iso (S.mapNatIso (twistIso _).symm) hS
  eulerChar E := Module.finrank k (sections E)
  eulerChar_additive S hS h₁ h₂ h₃ := by
    have := isQuasicoherent_of_isFinitePresentation S.X₂
    have := isQuasicoherent_of_isFinitePresentation S.X₃
    have : Module.Finite (CommRingCat.of k) (S.map (moduleSpecΓFunctor (R := .of k))).X₁ :=
      finite_sections S.X₁
    have : Module.Finite (CommRingCat.of k) (S.map (moduleSpecΓFunctor (R := .of k))).X₃ :=
      finite_sections S.X₃
    exact_mod_cast ModuleCat.free_shortExact_finrank_add (shortExact_sections hS) rfl rfl
  eulerChar_eq_finrank_global _ _ := ⟨0, fun _ _ => rfl⟩
  hilbertPoly E := Polynomial.C (Module.finrank k (sections E) : ℚ)
  hilbertPoly_eval E h n := by
    rw [Polynomial.eval_C, Int.cast_natCast, Nat.cast_inj]
    clear h
    induction n generalizing E with
    | zero => rfl
    | succ n ih => exact (finrank_of_iso ((twistIso _).app E)).symm.trans (ih _)
  degree_hilbertPoly E hE := by
    have := finite_sections E
    rw [dimension_eq E]
    split_ifs with h
    · simp [h]
    · rw [Polynomial.degree_C (Nat.cast_ne_zero.2 h)]
      rfl

end ComplementaryLemmas.HilbertDataPoint
