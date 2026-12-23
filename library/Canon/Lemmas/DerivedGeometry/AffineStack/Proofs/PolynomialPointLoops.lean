import Canon.Bridge.Proofs.InfinityCat.CoherentSliceComparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.DG.FormDegree
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.GroundMapsAffineLine
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedMaps
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Loops of polynomial affine prestacks over split square-zero extensions

Over `T ⊕ N[m]`, `m ≥ 2`, a cycle of degree zero with forms on the interval is a constant: the
forms have no degree beyond one and the Poincaré lemma holds for `T`. So the space of maps out of
a polynomial algebra has constant edges, and the spaces of loops of the affine prestack of a
polynomial algebra at its points over `T ⊕ N[m]` are connected, when dg algebras model animated
algebras.

## Main results

* `DerivedGeometry.exists_invertible_ofAlgebra_polynomial`: the animated algebra of a semifree
  polynomial algebra is the discrete one of the polynomial algebra.
* `DerivedGeometry.exists_isWeakEquivalence_spec_polynomial`: its fibres are spaces of maps.
* `DerivedGeometry.subsingleton_π₀_loops_spec`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open SimplicialCategory InfinityCat

noncomputable section

namespace HigherCat

/-- Loops in a space whose edges are determined by their sources are connected. -/
theorem subsingleton_π₀_loops_of_injective_source {M : SSet.{u}}
    (hM : Function.Injective (M.δ (n := 0) 1)) (y : Δ[0] ⟶ M) :
    Subsingleton (SSet.π₀ (hoPullback y y)) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective z'
  suffices h : ∀ φ ψ : (Δ[0] : SSet.{u}) ⟶ hoPullback y y, φ = ψ by
    have e := congrArg SSet.yonedaEquiv (h (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm x'))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
    rw [e]
  intro φ ψ
  have hpt : ∀ a b : (Δ[0] : SSet.{u}) ⟶ Δ[0], a = b :=
    fun a b => SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  refine hoPullback.hom_ext (hpt _ _) (hpt _ _) (MonoidalClosed.uncurry_injective ?_)
  let a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have ha : fst _ _ ≫ a = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [a]
  have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ a = pathSpace.incl Δ[0] 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [a, pathSpace.incl, Category.assoc, lift_fst, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    rfl
  have key : ∀ χ : (Δ[0] : SSet.{u}) ⟶ hoPullback y y,
      SSet.stdSimplex.δ (1 : Fin 2) ≫ a ≫ MonoidalClosed.uncurry (χ ≫ hoPullback.path y y) = y :=
    fun χ => by
      rw [reassoc_of% hδ, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀,
        ← Category.assoc, hpt (χ ≫ _) (𝟙 _), Category.id_comp]
  rw [← Category.id_comp (MonoidalClosed.uncurry (φ ≫ _)),
    ← Category.id_comp (MonoidalClosed.uncurry (ψ ≫ _)), ← ha, Category.assoc, Category.assoc]
  refine congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective (hM ?_))
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp, key, key]

end HigherCat

namespace DerivedGeometry

open CommDGAlgCat (zeroCycles)

variable {k : Type u} [CommRing k]

section Cycles

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (j : ℤ)

/-- The inclusion `T → T ⊕ N[j]`. -/
private def shiftInclusion : CommDGAlgCat.ofAlgebra k T ⟶ squareZeroShift k T N j :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.inlAlgHom k T N
      map_mem := fun {m x} hx => by
        refine ⟨fun hm => ?_, fun _ => rfl⟩
        exact CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm hx
      map_d := fun _ => map_zero (TrivSqZeroExt.inlAlgHom k T N) }

/-- The projection `T ⊕ N[j] → T`. -/
private def shiftProjection : squareZeroShift k T N j ⟶ CommDGAlgCat.ofAlgebra k T :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom k T N
      map_mem := fun {m x} hx => by
        rcases eq_or_ne m 0 with rfl | hm
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · change TrivSqZeroExt.fst x ∈ CommDGAlgCat.degreeZeroDeg k T m
          rw [hx.1 hm]
          exact zero_mem _
      map_d := fun _ => map_zero (TrivSqZeroExt.fstHom k T N) }

/-- **The cycles of degree zero with forms on the interval are constants.** -/
theorem exists_constForms_eq [Algebra ℚ k] (hj : 2 ≤ j)
    (z : zeroCycles ((tensorForms (squareZeroShift k T N j)).obj (op ⦋1⦌))) :
    ∃ c, z.1 = constForms (squareZeroShift k T N j) (op ⦋1⦌) c := by
  let A := squareZeroShift k T N j
  let i := shiftInclusion (k := k) T N j
  let p := shiftProjection (k := k) T N j
  have hfix : ∀ {y : (formsAlg A (op ⦋1⦌)).carrier}, y ∈ (formsAlg A (op ⦋1⦌)).deg 0 →
      ((tensorFormsHom i).app _).hom.toAlgHom (((tensorFormsHom p).app _).hom.toAlgHom y) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, c, w, hab, hc, hw, rfl⟩ := hx
      refine (congrArg (CommDGAlgCat.tensorMapLinear i (𝟙 _))
        (CommDGAlgCat.tensorMapLinear_tm p (𝟙 _) c w)).trans
          ((CommDGAlgCat.tensorMapLinear_tm i (𝟙 _) _ _).trans ?_)
      by_cases ha : a = 0
      · refine congrArg (CommDGAlgCat.tm · w) (TrivSqZeroExt.ext rfl ?_)
        exact (hc.2 (by omega)).symm
      · suffices h : c = 0 ∨ w = 0 by
          rcases h with rfl | rfl
          · simp only [map_zero]
            exact (CommDGAlgCat.zero_tm _).trans (CommDGAlgCat.zero_tm _).symm
          · simp only [map_zero]
            exact (CommDGAlgCat.tm_zero _).trans (CommDGAlgCat.tm_zero _).symm
        by_cases haj : a = j
        · right
          have hw' : w ∈ PolynomialForm.deg k 1 b := hw
          rw [show b = -((a.toNat : ℕ) : ℤ) by omega, PolynomialForm.deg_neg,
            PolynomialForm.form_eq_bot (by omega)] at hw'
          exact (Submodule.mem_bot k).1 hw'
        · exact Or.inl (TrivSqZeroExt.ext (hc.1 ha) (hc.2 haj))
    | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
    | add x x' _ _ h h' =>
      exact (congrArg _ (map_add _ x x')).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) h h'))
    | smul r x _ h =>
      exact (congrArg _ (map_smul _ r x)).trans ((map_smul _ _ _).trans (congrArg (r • ·) h))
  obtain ⟨c, hc⟩ := (bijective_constCycle_ofAlgebra T (op ⦋1⦌)).2
    ((CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom p).app (op ⦋1⦌))).hom z)
  refine ⟨i.hom.toAlgHom c.1, (hfix z.2.1).symm.trans ?_⟩
  rw [← tensorFormsHom_constForms i (op ⦋1⦌) c.1]
  exact congrArg _ ((congrArg Subtype.val hc).symm.trans (val_constCycle _ _))

/-- **Edges of maps out of a polynomial algebra are determined by their sources.** -/
theorem injective_source_mapsUnderForms [Algebra ℚ k] (hj : 2 ≤ j) (n : ℕ) :
    Function.Injective ((mapsUnderForms (polynomialDGAlgebra k n).1 (squareZeroShift k T N j) :
      SSet.{u}).δ (n := 0) 1) := by
  intro φ ψ h
  let E := mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 (squareZeroShift k T N j)
  refine (E (op ⦋1⦌)).injective
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
  have h' : E (op ⦋1⦌) φ ≫ (tensorForms _).map (SimplexCategory.δ 1).op =
      E (op ⦋1⦌) ψ ≫ (tensorForms _).map (SimplexCategory.δ 1).op :=
    ((mapsUnderFormsEquiv_map _ φ).symm.trans (congrArg (E (op ⦋0⦌)) h)).trans
      (mapsUnderFormsEquiv_map _ ψ)
  obtain ⟨a, ha⟩ := exists_constForms_eq T N j hj
    ⟨_, CommDGAlgCat.mem_zeroCycles_of_hom (E (op ⦋1⦌) φ) x⟩
  obtain ⟨b, hb⟩ := exists_constForms_eq T N j hj
    ⟨_, CommDGAlgCat.mem_zeroCycles_of_hom (E (op ⦋1⦌) ψ) x⟩
  have e : constForms (squareZeroShift k T N j) (op ⦋0⦌) a =
      constForms (squareZeroShift k T N j) (op ⦋0⦌) b := by
    rw [← formsAlgMap_constForms _ (SimplexCategory.δ 1).op a,
      ← formsAlgMap_constForms _ (SimplexCategory.δ 1).op b, ← ha, ← hb]
    exact congrArg (fun f : _ ⟶ (tensorForms (squareZeroShift k T N j)).obj (op ⦋0⦌) =>
      f.hom.toAlgHom x) h'
  exact ha.trans ((congrArg _ (injective_constForms _ _ e)).trans hb.symm)

end Cycles

section Spec

variable {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}

/-- The constants, from the points of a polynomial algebra to the maps into its cycles with
forms. -/
private def pointsToPolynomialCycles (e : C ≃ₐ[k] MvPolynomial (Fin n) k) :
    pointsFunctor (k := k) C ⟶ cyclePoints (polynomialDGAlgebra k n).1 where
  app b := ObjectProperty.homMk
    { app d := ↾fun φ : b.unop.Ring →ₐ[k] C =>
        (tautologicalPoint (⟨n⟩ : PolynomialAlgebraCat k) d).comp (e.toAlgHom.comp φ)
      naturality d d' θ := by
        refine ConcreteCategory.hom_ext _ _ fun φ => ?_
        exact AlgHom.ext fun z => Subtype.ext
          (formsAlgMap_constForms (S := (polynomialDGAlgebra k n).1) θ _).symm }
  naturality b b' f := rfl

variable [Algebra ℚ k]

private theorem isIso_pointsToPolynomialCycles (e : C ≃ₐ[k] MvPolynomial (Fin n) k) :
    IsIso (pointsToPolynomialCycles e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  have : IsIso ((pointsToPolynomialCycles e).app b).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    let t := AlgEquiv.ofBijective (tautologicalPoint (⟨n⟩ : PolynomialAlgebraCat k) d)
      (bijective_tautologicalPoint (⟨n⟩ : PolynomialAlgebraCat k) d)
    exact ⟨fun φ φ' h => AlgHom.ext fun z => e.injective (t.injective (AlgHom.congr_fun h z)),
      fun ψ => ⟨(e.symm.toAlgHom.comp t.symm.toAlgHom).comp ψ, AlgHom.ext fun z =>
        (congrArg t (e.apply_symm_apply _)).trans (t.apply_symm_apply _)⟩⟩
  have : IsIso ((ObjectProperty.ι fun Y : SSet.{u} => SSet.KanComplex Y).map
      ((pointsToPolynomialCycles e).app b)) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι fun Y : SSet.{u} => SSet.KanComplex Y) _

/-- **The animated algebra of a semifree polynomial algebra is the discrete one of the algebra.** -/
theorem exists_invertible_ofAlgebra_polynomial (e : C ≃ₐ[k] MvPolynomial (Fin n) k) :
    ∃ f : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) C)
        ((toAnimated k).app _ (CoherentNerve.vertexOf ((polynomialInclusion k).obj ⟨n⟩))),
      Nonempty f.InvStruct := by
  have := isIso_pointsToPolynomialCycles e
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  let G := cyclePoints (polynomialDGAlgebra k n).1
  have h : AreNaturallyEquivalent (spacesOfFunctor (pointsFunctor (k := k) C))
      (spacesOfFunctor G) :=
    areNaturallyEquivalent_spacesOfFunctor (asIso (pointsToPolynomialCycles e))
  obtain ⟨a, ha⟩ := h.exists_invertible_edge
  exact exists_invertible_restrict rfl ((SSet.diagramVertex_homOfVertex_eq _).symm.trans
    (congrArg SSet.diagramVertex
      (toPresheaves_vertex (CoherentNerve.vertexOf ((polynomialInclusion k).obj ⟨n⟩))))) a ha

/-- **The fibre of a polynomial affine prestack at a connective dg algebra is the space of maps
out of the polynomial dg algebra.** -/
theorem exists_isWeakEquivalence_spec_polynomial (hT : InfinityCat.IsEquivalence (toAnimated k))
    (e : C ≃ₐ[k] MvPolynomial (Fin n) k) {A : CommDGAlgCat.{u} k}
    (hA : ∀ i, i < 0 → A.obj.deg i = ⊥) :
    SSet.KanComplex
        (SSet.uliftFunctor.{u + 1, u}.obj
          (mapsUnderForms (polynomialDGAlgebra k n).1 A : SSet.{u})) ∧
      ∃ h : algebraFibre (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).obj A ⟶
          SSet.uliftFunctor.{u + 1, u}.obj
            (mapsUnderForms (polynomialDGAlgebra k n).1 A : SSet.{u}),
        HigherCat.IsWeakEquivalence h := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ A B : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom A B) :=
    fun A B => kanComplex_mapsUnderForms B.1 A.2
  let W := Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)
  let P : (semifreeAlgebras k).Obj := (polynomialInclusion k).obj ⟨n⟩
  let R := resolvedAlgebra A
  obtain ⟨f, hf⟩ := exists_invertible_ofAlgebra_polynomial (k := k) e
  obtain ⟨i, -, hi, hi₀, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible W.2
    (x := Prestack.Spec.identityPoint _) (HomInitial.isStronglyInitial_identity _)
    (Prestack.Spec.proj_identityPoint _) f hf
  obtain ⟨θ, hθ, -, hw⟩ := CoherentNerve.exists_sliceComparison hT W.2 hi hi₀
  let s : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj :=
    SSet.const (CoherentNerve.vertexOf R)
  -- the fibre as that of the slice
  let sq := (IsPullback.of_hasPullback (pullback.snd W.obj.hom (toAnimated k)) s).paste_horiz
    (IsPullback.of_hasPullback W.obj.hom (toAnimated k))
  have hsq : IsPullback (pullback.fst (pullback.snd W.obj.hom (toAnimated k)) s ≫ pullback.fst _ _)
      (pullback.snd _ s) W.obj.hom
      (SSet.const (X := Δ[0]) (resolvedPoint A)) :=
    SSet.const_comp (X := Δ[0]) (CoherentNerve.vertexOf R) (toAnimated k) ▸ sq
  let φ := CoherentNerve.familyInFibre P R ≫
    SSet.leftFibrations.onFibre (pullback.lift θ _ hθ) (pullback.lift_snd _ _ hθ) s ≫
      hsq.isoPullback.hom
  have : IsIso hsq.isoPullback.hom := hsq.isoPullback.isIso_hom
  have hφ : HigherCat.IsWeakEquivalence φ :=
    (CoherentNerve.isWeakEquivalence_familyInFibre P R).comp
      ((hw s).comp (HigherCat.isWeakEquivalence_of_isIso hsq.isoPullback.hom))
  -- the maps into the resolution are those into the algebra
  let ψ : SSet.uliftFunctor.{u + 1, u}.obj (sHom P R) ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (mapsUnderForms P.1 A : SSet.{u}) :=
    SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp P.1 (resolutionProj A))
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
          (isWeakEquivalence_mapsPostcomp_resolutionProj P.2
            hA)))
  have : SSet.KanComplex (CoherentNerve.liftedHom P R) :=
    (SSet.Ulift.kanComplex_iff _).2 inferInstance
  have : SSet.KanComplex (SSet.uliftFunctor.{u + 1, u}.obj (mapsUnderForms P.1 A : SSet.{u})) :=
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms _ P.2)
  have := InfinityCat.kanComplex_fibre_of_leftFibration W.2 (resolvedPoint A)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  obtain ⟨g, hg, hg'⟩ := hφ.exists_homotopyInverse
  exact ⟨(SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms _ P.2), g ≫ ψ,
    (HigherCat.isWeakEquivalence_of_homotopyInverse g _ hg' hg).comp hψ⟩

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- **Loops of a polynomial affine prestack over `T ⊕ N[j]`, `j ≥ 2`, are connected.** -/
theorem subsingleton_π₀_loops_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (e : C ≃ₐ[k] MvPolynomial (Fin n) k) {j : ℤ} (hj : 2 ≤ j)
    (y : Δ[0] ⟶ algebraFibre (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).obj
      (squareZeroShift k T N j)) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨_, h, hh⟩ := exists_isWeakEquivalence_spec_polynomial hT e
    (squareZeroShift_connective k T N (j := j) (by omega))
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) C)).2
    (resolvedPoint (squareZeroShift k T N j))
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have := HigherCat.subsingleton_π₀_loops_of_injective_source
    (fun a b hab => ULift.ext _ _
      (injective_source_mapsUnderForms T N j hj n (congrArg ULift.down hab))) (y ≫ h)
  exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hh
    (Category.id_comp (y ≫ h)).symm
    (Category.id_comp (y ≫ h)).symm).bijective_mapπ₀.1.subsingleton

end Spec

end DerivedGeometry
