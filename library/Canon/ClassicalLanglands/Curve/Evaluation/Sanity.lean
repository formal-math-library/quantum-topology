import Canon.ClassicalLanglands.Curve.Evaluation

/-!
# Tests of the twisted evaluation

On products of sections the evaluation is `m ⊗ (φ ⊗ w) ↦ φ(m) w`; twisted by the structure sheaf
it gives back the evaluation of the dual; it is not zero on `Spec ℚ`.
-/

namespace AlgebraicGeometry.Scheme.Modules.EvaluationSanity

universe u

open CategoryTheory Opposite TensorProduct

noncomputable section

variable {X : Scheme.{u}}

theorem sheafifyLift_toSheafify {P : Presheaves X} {M : X.Modules} (φ : P ⟶ M.val)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) (x : P.obj U) :
    (sheafifyLift φ).app U.unop ((toSheafify P).app U x) = φ.app U x := by
  have h : toSheafify P ≫ (sheafifyLift φ).val = φ := by
    let e := PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (P := P) (F := M)
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    exact ((adj.homEquiv_naturality_right (𝟙 (sheafify P)) (sheafifyLift φ)).symm.trans
      (congrArg (adj.homEquiv P M) (Category.id_comp (sheafifyLift φ)))).trans (e.apply_symm_apply
          φ)
  exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app U) h) x

theorem tensorDesc_tmul {M N Q : X.Modules}
    (b : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(Q, U))
    (hb : ∀ (U V : X.Opens) (h : V ≤ U) m n, sectionRes Q h (b U m n) = b V (sectionRes M h m)
        (sectionRes N h n))
    {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorDesc b hb).app U (tmul m n) = b U m n :=
  sheafifyLift_toSheafify (P := MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val) _
    (op U) (m ⊗ₜ[Γ(X, U)] n)

theorem tensorMap_tmul {M M' N N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') {U : X.Opens}
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorMap φ ψ).app U (tmul m n) = tmul (φ.app U m) (ψ.app U n) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := adj.unit.naturality (MonoidalCategory.tensorHom (C := Presheaves X) φ.val ψ.val)
  exact (ConcreteCategory.congr_hom (congrArg (fun θ : MonoidalCategory.tensorObj
      (C := Presheaves X) M.val N.val ⟶ (tensorObj M' N').val => θ.app (op U)) h)
    (m ⊗ₜ[Γ(X, U)] n)).symm

theorem localHomEval_tmul (M N : X.Modules) {U : X.Opens} (m : Γ(M, U))
    (φ : localHoms M N U) :
    (localHomEval M N).app U (tmul m (show Γ(localHom M N, U) from φ)) = φ.1 ⟨U, le_rfl⟩ m :=
  tensorDesc_tmul _ _ m (show Γ(localHom M N, U) from φ)

theorem dualTensorToLocalHom_tmul (M N : X.Modules) {U : X.Opens} (φ : functionals M U)
    (w : Γ(N, U)) :
    (dualTensorToLocalHom M N).app U (tmul (show Γ(dual M, U) from φ) w) =
      (show Γ(localHom M N, U) from functionalSMul φ w) :=
  tensorDesc_tmul _ _ (show Γ(dual M, U) from φ) w

theorem dualEval_tmul (M : X.Modules) {U : X.Opens} (m : Γ(M, U)) (φ : functionals M U) :
    (dualEval M).app U (tmul m (show Γ(dual M, U) from φ)) =
      (show Γ(structureModule X, U) from φ.1 ⟨U, le_rfl⟩ m) :=
  tensorDesc_tmul _ _ m (show Γ(dual M, U) from φ)

/-- The value on a product of sections. -/
theorem dualEvalTwist_tmul (E W : X.Modules) {U : X.Opens} (m : Γ(E, U)) (φ : functionals E U)
    (w : Γ(W, U)) :
    (dualEvalTwist E W).app U (tmul m (tmul (φ : Γ(dual E, U)) w)) =
      φ.1 ⟨U, le_rfl⟩ m • sectionRes W le_rfl w := by
  change (localHomEval E W).app U ((tensorMap (𝟙 E) (dualTensorToLocalHom E W)).app U _) = _
  refine (congrArg ((localHomEval E W).app U) (tensorMap_tmul _ _ m _)).trans ?_
  refine (congrArg (fun x => (localHomEval E W).app U (tmul m x))
    (dualTensorToLocalHom_tmul E W φ w)).trans ?_
  exact localHomEval_tmul E W m (functionalSMul φ w)

/-- The functional `a ↦ r a` on the structure sheaf over the whole space. -/
def mulFunctional (r : Γ(X, ⊤)) : functionals (structureModule X) ⊤ :=
  ⟨fun V => LinearMap.toSpanSingleton Γ(X, V.1) Γ(X, V.1) (resRing V.2 r),
    fun V W hV h m => by
      change resRing h ((show Γ(X, V) from m) * resRing hV r) =
        resRing h (show Γ(X, V) from m) * resRing (h.trans hV) r
      rw [map_mul, resRing_resRing]⟩

/-- The maps out of the structure sheaf are the sections: each local map `O → W` over `U` is
`m ↦ m ⊗ (id ⊗ w)` followed by the evaluation, for exactly one section `w`. -/
theorem existsUnique_dualEvalTwist_eq_localHom (W : X.Modules) {U : X.Opens}
    (φ : localHoms (structureModule X) W U) :
    ∃! w : Γ(W, U), ∀ (V : X.Opens) (hV : V ≤ U) (m : Γ(structureModule X, V)),
      (dualEvalTwist (structureModule X) W).app V
          (tmul m (tmul (show Γ(dual (structureModule X), V) from
            restrictFunctionals le_top (mulFunctional 1)) (sectionRes W hV w))) =
        φ.1 ⟨V, hV⟩ m := by
  have key : ∀ (w : Γ(W, U)) (V : X.Opens) (hV : V ≤ U) (m : Γ(structureModule X, V)),
      (dualEvalTwist (structureModule X) W).app V
          (tmul m (tmul (show Γ(dual (structureModule X), V) from
            restrictFunctionals le_top (mulFunctional 1)) (sectionRes W hV w))) =
        (show Γ(X, V) from m) • sectionRes W hV w := by
    intro w V hV m
    refine (dualEvalTwist_tmul _ W m _ _).trans ?_
    rw [sectionRes_sectionRes]
    refine congrArg (· • sectionRes W hV w) ?_
    change (show Γ(X, V) from m) * resRing le_top (1 : Γ(X, ⊤)) = _
    rw [map_one, mul_one]
  refine ⟨φ.1 ⟨U, le_rfl⟩ (show Γ(structureModule X, U) from (1 : Γ(X, U))), fun V hV m => ?_,
    fun w hw => ?_⟩
  · rw [key, φ.2 U V le_rfl hV]
    refine ((φ.1 ⟨V, hV⟩).map_smul (show Γ(X, V) from m) _).symm.trans ?_
    refine congrArg (φ.1 ⟨V, hV⟩) ?_
    change (show Γ(X, V) from m) * resRing hV (1 : Γ(X, U)) = _
    rw [map_one, mul_one]
  · rw [← hw U le_rfl, key]
    refine (one_smul _ _).trans ?_ |>.symm
    exact ConcreteCategory.congr_hom (W.presheaf.map_id (op U)) w

/-- Twisted by the structure sheaf, at the section `1` it is the evaluation of the dual. -/
theorem dualEvalTwist_structureModule (E : X.Modules) {U : X.Opens} (m : Γ(E, U))
    (φ : functionals E U) :
    (dualEvalTwist E (structureModule X)).app U
        (tmul m (tmul (φ : Γ(dual E, U)) (show Γ(structureModule X, U) from (1 : Γ(X, U))))) =
      (dualEval E).app U (tmul m (φ : Γ(dual E, U))) := by
  refine (dualEvalTwist_tmul E _ m φ _).trans (Eq.trans ?_ (dualEval_tmul E m φ).symm)
  change φ.1 ⟨U, le_rfl⟩ m * resRing le_rfl (1 : Γ(X, U)) = φ.1 ⟨U, le_rfl⟩ m
  rw [map_one, mul_one]

/-- On `Spec ℚ`, for `E = W = O`, the value at `1 ⊗ (id ⊗ 1)` is not zero. -/
theorem dualEvalTwist_ne_zero :
    (dualEvalTwist (structureModule (Spec (CommRingCat.of ℚ)))
        (structureModule (Spec (CommRingCat.of ℚ)))).app ⊤
      (tmul (show Γ(structureModule _, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)))
        (tmul (show Γ(dual (structureModule _), ⊤) from mulFunctional 1)
          (show Γ(structureModule _, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))))) ≠ 0 := by
  rw [dualEvalTwist_structureModule, dualEval_tmul]
  change (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) * resRing le_rfl 1 ≠ 0
  rw [map_one, mul_one]
  intro h
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom 0 := congrArg _ h
  exact one_ne_zero (((map_one _).symm.trans h2).trans (map_zero _))

/-- On `Spec ℚ` the evaluation at `1 ⊗ (φ ⊗ 1)` is the value of `φ` at `1`. -/
theorem dualEvalTwist_tmul_spec_rat :
    ∀ φ : functionals (structureModule (Spec (CommRingCat.of ℚ))) ⊤,
      (dualEvalTwist (structureModule (Spec (CommRingCat.of ℚ)))
          (structureModule (Spec (CommRingCat.of ℚ)))).app ⊤
        (tmul (show Γ(structureModule _, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)))
          (tmul (show Γ(dual (structureModule _), ⊤) from φ)
            (show Γ(structureModule _, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))))) =
      φ.1 ⟨⊤, le_rfl⟩ (show Γ(structureModule _, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) :=
  fun φ => (dualEvalTwist_structureModule _ _ φ).trans (dualEval_tmul _ _ φ)

end

end AlgebraicGeometry.Scheme.Modules.EvaluationSanity
