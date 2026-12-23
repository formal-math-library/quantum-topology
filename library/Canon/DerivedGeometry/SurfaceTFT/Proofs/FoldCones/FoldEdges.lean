import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Comparison
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.FoldValues
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleValues
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct

/-!
# Edges over the fold with a model on the bar construction are coCartesian

An edge over the fold of modules in presentable infinity-categories is a transport followed by an
edge over `⟨1⟩`.  Their values give two cones on the bar construction with an edge between the
apices, the first a colimit cone; if the second has a model and every module has a stable
category that edge is invertible, and so the edge over the fold is coCartesian.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.isCoCartesianEdge_of_isBarModel`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.NerveCone InfinityCat.PrLTensor InfinityFoundations
open InfinityCat.SemiInertOver InfinityCat.MarkedPointed

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {A₀ M₀ N₀ T : SSet.{u}} {p : A₀ ⟶ NDelta.{u} 1} {r : M₀ ⟶ A₀} {l : N₀ ⟶ A₀}

/-- The bar construction of the fold forgets neither point. -/
theorem forgetsNoEnd_of_target {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
    (hC : C ≫ proj = nerveMap foldBarCone ≫ target foldChain) : ForgetsNoEnd C := by
  have hval := ConcreteCategory.congr_hom (congr_app hC _) (barEdge.{u + 1}).edge
  have key : ∀ {a b : ComposableArrows FinPtd.{u + 1} 1}, a = b →
      (∀ x, (ComposableArrows.hom b : _ ⟶ _) x ≠ none) →
        ∀ x, (ComposableArrows.hom a : _ ⟶ _) x ≠ none := by
    rintro _ _ rfl h
    exact h
  exact key hval fun x => Option.some_ne_none _

variable {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- **Of two cones of an edge over the fold and an identity the edge between the apices is
invertible** if the first is a colimit cone with stable apex and the second has a model. -/
theorem isInvertibleEdge_forget_of_isBarModel
    (t : (commutativeModules proj.{w, u}) _⦋2⦌)
    (ht : CommutativeModuleSimplex.chain t = SSet.yonedaEquiv.symm foldStep.{u + 1})
    (h₂ : CommutativeModuleSimplex.chain ((commutativeModules proj.{w, u}).δ 2 t) =
      SSet.yonedaEquiv.symm foldChain.{u + 1})
    (h₁ : CommutativeModuleSimplex.chain ((commutativeModules proj.{w, u}).δ 1 t) =
      SSet.yonedaEquiv.symm foldChain.{u + 1})
    (h₀ : CommutativeModuleSimplex.chain ((commutativeModules proj.{w, u}).δ 0 t) =
      SSet.yonedaEquiv.symm (pointChain.{u + 1} 1))
    [IsSymmetricMonoidal proj.{w, u}]
    (hc : IsColimitOver proj (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₂))
    (hst : SSet.IsStableCategory
      (apexCategory (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₂)))
    {Q : pullback r l ⟶ T}
    (hQ : IsBarModel (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₁) p r l Q) :
    PrLTensor.{w, u}.IsInvertibleEdge ((commutativeModules.forget proj.{w, u}).app _
      ((commutativeModules proj.{w, u}).δ 0 t)) := by
  obtain ⟨P, hP, e₂, e₁, hedge⟩ := exists_foldStepPrism t ht h₂ h₁ h₀
  have e₁' : nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₁ = endCone 1 ≫ P :=
    e₁.symm.trans (congrArg (fun F => nerveMap (mapVertices _ F) ≫ P)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
  rw [nerveMap_inclZero_eq_endCone] at e₂
  have hCp : (endCone 0 ≫ P) ≫ proj = nerveMap foldBarCone ≫ target foldChain := by
    rw [e₂, Category.assoc, (CommutativeModuleSimplex.isInertPreserving_toNerve _ h₂).1]
  rw [← e₂] at hc hst
  rw [e₁'] at hQ
  have hpe : (P ≫ proj).app _ (SSet.yonedaEquiv (rightSimplex _ 1)) =
      NFin.{u + 1}.σ 0 (NFin.pt 1) := by
    rw [hP]
    exact ComposableArrows.ext₁ rfl rfl rfl
  have he := isEquivalence_apexFunctor_of_isBarModel hc hpe (forgetsNoEnd_of_target hCp) hQ hst
  rw [← hedge, SSet.yonedaEquiv_comp]
  refine PrLTensor.isInvertibleEdge_of_isEquivalence_functor
    (Edge.mk' (P.app _ (SSet.yonedaEquiv (rightSimplex _ 1)))) ?_ ?_
  · exact (hpe.symm ▸ isInvertibleEdge_σ _ :)
  · refine CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq ?_
      (isInvertibleEdge_catInfty_of_isEquivalence _ he))
    exact congrArg (toCatInfty.app _) (congrArg (P.app _)
      (ComposableArrows.ext₁ rfl rfl (ULift.down_injective (Subsingleton.elim _ _))))

/-- An edge that is a coCartesian edge followed by an edge over `⟨1⟩` invertible under the
forgetful map is coCartesian. -/
theorem isCoCartesianEdge_of_triangle [IsSymmetricMonoidal proj.{w, u}]
    (t : (commutativeModulesOver proj.{w, u} A : SSet.{u + 1}) _⦋2⦌)
    (hf : IsCoCartesianEdge (commutativeModulesOver.proj proj.{w, u} A)
      ((commutativeModulesOver proj.{w, u} A : SSet.{u + 1}).δ 2 t))
    (hp : (commutativeModulesOver.proj proj.{w, u} A).app _
      ((commutativeModulesOver proj.{w, u} A : SSet.{u + 1}).δ 0 t) =
        NFin.{u + 1}.σ 0 (NFin.pt 1))
    (h : PrLTensor.{w, u}.IsInvertibleEdge ((commutativeModules.forget proj.{w, u}).app _
      ((commutativeModules proj.{w, u}).δ 0 t.1))) :
    IsCoCartesianEdge (commutativeModulesOver.proj proj.{w, u} A)
      ((commutativeModulesOver proj.{w, u} A : SSet.{u + 1}).δ 1 t) := by
  have : InnerFibration proj.{w, u} := PrLTensor.innerFibration_proj
  have hπ := commutativeModules.innerFibration_overProj (q := proj.{w, u}) A
  let z : (commutativeModulesOver proj.{w, u} A : SSet.{u + 1}) _⦋1⦌ :=
    (commutativeModulesOver proj.{w, u} A : SSet.{u + 1}).δ 0 t
  have hzi : (commutativeModules proj.{w, u}).IsInvertibleEdge z.1 := by
    rw [← SSet.yonedaEquiv.apply_symm_apply z.1]
    refine commutativeModules.isInvertibleEdge_of_forget (A := A) _ ?_ ?_ ?_
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2
      refine hθ.symm.trans ?_
      exact congrArg (fun η : ⦋1⦌ ⟶ ⦋0⦌ =>
        (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}).map η.op A)
        (Subsingleton.elim _ _)
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hp
    · rw [Equiv.apply_symm_apply]
      exact h
  have := commutativeModules.innerFibration_proj proj.{w, u}
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} :
      SSet.{u + 1}) := quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory ((InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} :
      SSet.{u + 1}) ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  exact IsCoCartesianEdge.comp_triangle hπ t hf
    (IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj proj A)
      (isCoCartesianEdge_of_invStruct (commutativeModules.proj proj.{w, u}) hzi))

/-- **An edge over the fold whose cone of values has a model is coCartesian**, when every module
has a stable category. -/
theorem isCoCartesianEdge_of_isBarModel [IsSymmetricMonoidal proj.{w, u}]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u + 1} 1) (𝟙 NFin.{u + 1}) proj.{w, u})
    (hst : ∀ m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsStableCategory (moduleCategory A m))
    (e : (commutativeModulesOver proj.{w, u} A : SSet.{u + 1}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u + 1})
    {Q : pullback r l ⟶ T}
    (hQ : IsBarModel (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he) p r l Q) :
    IsCoCartesianEdge (commutativeModulesOver.proj proj.{w, u} A) e := by
  let π := commutativeModulesOver.proj proj.{w, u} A
  let L : SSet.{u + 1} := commutativeModulesOver proj.{w, u} A
  have : InnerFibration proj.{w, u} := PrLTensor.innerFibration_proj
  have hπ : InnerFibration π := commutativeModules.innerFibration_overProj A
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory L := quasicategory_of_innerFibration π
  have hep : π.app _ e = (NFin.fold.{u + 1} 2).edge :=
    (congrArg SSet.yonedaEquiv he).trans (Equiv.apply_symm_apply _ _)
  let X : (fibre π (NFin.pt 2) : SSet.{u + 1}) _⦋0⦌ := ⟨L.δ 1 e, (vertex_mem_fibre_iff π _ _).2 (by
    rw [δ_naturality_apply, hep]
    exact (NFin.fold 2).src_eq)⟩
  let e' : Edge X.1 (L.δ 0 e) := Edge.mk e rfl rfl
  -- the transport from the start and the edge after it
  obtain ⟨Y, f, hfp, hf, hft, -⟩ := exists_foldEdge_isRelativeTensorProduct
    (commutativeModules.hasTransports hq) (hq.1 _ rfl) X
  have hY : π.app _ Y.1 = NFin.pt 1 := (vertex_mem_fibre_iff π _ _).1 Y.2
  have hY' : π.app _ (L.δ 0 e) = NFin.pt 1 := by
    rw [δ_naturality_apply, hep]
    exact (NFin.fold 2).tgt_eq
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (f.map π) (e'.map π) (hfp.trans hep.symm)
  obtain ⟨s, hs, ⟨c⟩⟩ := hf.exists_comp_eq e' _ hφ
  have hsp : π.app _ s.edge = NFin.{u + 1}.σ 0 (NFin.pt 1) := by
    have key : ∀ {a b : NFin.{u + 1} _⦋0⦌} (g : Edge a b) (hab : a = b),
        nerve.homEquiv g = eqToHom (congrArg nerveEquiv hab) → g.edge = NFin.{u + 1}.σ 0 a := by
      rintro a b g rfl hg
      rw [nerve.homEquiv.injective (hg.trans (nerve.homEquiv_id _).symm)]
      rfl
    exact (key (s.map π) (hY.trans hY'.symm) hs).trans (congrArg (NFin.{u + 1}.σ 0) hY)
  have hch : ∀ {n : ℕ} (z : L _⦋n⦌) (σ : ComposableArrows FinPtd.{u + 1} n), π.app _ z = σ →
      CommutativeModuleSimplex.chain z.1 = SSet.yonedaEquiv.symm σ := fun z σ hz =>
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hz)
  have htp : π.app _ c.simplex = foldStep.{u + 1} := by
    refine Eq.trans (b := NFin.{u + 1}.σ 1 (NFin.fold.{u + 1} 2).edge) (nerve_ext_two ?_ ?_)
      (ComposableArrows.ext₂ rfl rfl rfl rfl rfl)
    · refine (δ_naturality_apply π 2 c.simplex).symm.trans
        ((congrArg (π.app _) c.d₂).trans (hfp.trans ?_))
      exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · refine (δ_naturality_apply π 0 c.simplex).symm.trans
        ((congrArg (π.app _) c.d₀).trans (hsp.trans ?_))
      refine Eq.symm ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        (congrArg (NFin.{u + 1}.σ 0) (NFin.fold 2).tgt_eq))
  have h₂ := hch _ _ ((congrArg (π.app _) c.d₂).trans hfp)
  have h₁ := hch _ foldChain.{u + 1} ((congrArg (π.app _) c.d₁).trans hep)
  have h₀ := hch _ (pointChain.{u + 1} 1) ((congrArg (π.app _) c.d₀).trans
    (hsp.trans (ComposableArrows.ext₁ rfl rfl rfl)))
  have halg : CommutativeModuleSimplex.algebra (L.δ 2 c.simplex).1 = SSet.const A := by
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (L.δ 2 c.simplex).2
    refine SSet.yonedaEquiv.injective (hθ.symm.trans ?_)
    exact congrArg (fun η : ⦋1⦌ ⟶ ⦋0⦌ =>
      (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}).map η.op A)
      (Subsingleton.elim _ _)
  have hstable : SSet.IsStableCategory (apexCategory (nerveMap foldBarCone ≫
      CommutativeModuleSimplex.toNerve (L.δ 2 c.simplex).1 h₂)) := by
    have hv : apexCategory (nerveMap foldBarCone ≫
        CommutativeModuleSimplex.toNerve (L.δ 2 c.simplex).1 h₂) = moduleCategory A Y := by
      refine congrArg (fun v => (CatInfty.obj (toCatInfty.app _ v)).obj)
        (Eq.trans (congrArg ((nerveMap foldBarCone ≫
          CommutativeModuleSimplex.toNerve (L.δ 2 c.simplex).1 h₂).app _)
            (ComposableArrows.ext₀ rfl)) ((foldBarCone_toNerve_app_rightVertex _ h₂).trans ?_))
      exact congrArg ((commutativeModules.forget proj.{w, u}).app _)
        (congrArg Subtype.val ((congrArg (L.δ 0) c.d₂).trans f.tgt_eq))
    exact hv.symm ▸ hst Y
  have move : ∀ (z : L _⦋1⦌), z = e → ∀ hz,
      nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve z.1 hz =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he :=
    fun z hz => hz ▸ fun _ => rfl
  have hinv := isInvertibleEdge_forget_of_isBarModel c.simplex.1 (hch _ _ htp) h₂ h₁ h₀
    (isColimitOver_foldBarCone_of_isTransport _ h₂ halg (c.d₂.symm ▸ hft)) hstable
    ((move _ c.d₁ h₁).symm ▸ hQ)
  have := isCoCartesianEdge_of_triangle c.simplex (c.d₂.symm ▸ hf)
    ((congrArg (π.app _) c.d₀).trans hsp) hinv
  exact (congrArg (IsCoCartesianEdge π) c.d₁).mp this

end FieldTheoryResults.SurfaceTFT

end
