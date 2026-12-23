import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ExtensionLift
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Homotopies in the operad of presentable infinity-categories

A homotopy between a diagram in the operad of presentable infinity-categories and itself, given on
infinity-categories, lifts to the operad as soon as its components are operators over identities:
the diagonal edges are composites of an edge of the diagram and a component.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_extension_areNaturallyEquivalent`: extension, keeping the diagram
  of products up to natural equivalence.
* `FieldTheoryResults.SurfaceTFT.exists_homotopy_lift`: the lift of a homotopy.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {L : SSet.{u + 1}}

/-- A diagram extends from a simplicial subset with all vertices when its diagram of products
does by operators, and the extension has that diagram of products up to natural equivalence. -/
theorem exists_extension_areNaturallyEquivalent (A : L.Subcomplex)
    (hA : ∀ k : L _⦋0⦌, k ∈ A.obj (op ⦋0⦌))
    (f : (A : SSet.{u + 1}) ⟶ PrLTensor.{w, u}) (G : L ⟶ CatInfty.{u}) (ν : L ⟶ NFin.{u + 1})
    (hG : A.ι ≫ G = f ≫ toCatInfty) (hν : A.ι ≫ ν = f ≫ proj)
    (hedge : ∀ {k l : L _⦋0⦌} (e : Edge k l),
      ∃ (g : CatFamily.productObj (PresentableFamily.toCatFamily
            (vertexFamily (f.app _ ⟨k, hA k⟩))) ⟶
          CatFamily.productObj (PresentableFamily.toCatFamily
            (vertexFamily (f.app _ ⟨l, hA l⟩))))
        (o : PresentableFamily.toCatFamily (vertexFamily (f.app _ ⟨k, hA k⟩)) ⟶
          PresentableFamily.toCatFamily (vertexFamily (f.app _ ⟨l, hA l⟩))),
        PresentableFamily.IsMultilinear.{w} o ∧
          Straightening.arrowOfEdge (C := CatObj.{u}) (G.app (op ⦋1⦌) e.edge) = Arrow.mk g ∧
          ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
            (show FinPtd.of.{u + 1} (vertexFamily (f.app _ ⟨k, hA k⟩)).1 ⟶
              FinPtd.of (vertexFamily (f.app _ ⟨l, hA l⟩)).1 from CatFamily.index o) ∧
          AreNaturallyEquivalent g (CatFamily.productHom o)) :
    ∃ t : L ⟶ PrLTensor.{w, u}, A.ι ≫ t = f ∧ t ≫ proj = ν ∧
      AreNaturallyEquivalent (t ≫ toCatInfty) G := by
  let X : L _⦋0⦌ → PresentableFamily.{w, u} := fun k => vertexFamily (f.app _ ⟨k, hA k⟩)
  have hfk : ∀ k, f.app (op ⦋0⦌) ⟨k, hA k⟩ = object (X k).2 := fun k =>
    CoherentNerve.vertex_ext rfl
  obtain ⟨s, hs, hsν, hsv⟩ := ProductOperators.exists_lift G ν X
    (fun k => (congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
      ((congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) ⟨k, hA k⟩) hG).trans
        (congrArg (toCatInfty.app (op ⦋0⦌)) (hfk k)))).trans rfl)
    (fun k => (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) ⟨k, hA k⟩) hν).trans
      (ComposableArrows.ext₀ rfl)) hedge
  have hsA : A.ι ≫ s = f ≫ toOperators := by
    ext d z
    refine ProductOperators.eq_of_app_eq (fun a => ?_)
      ((congrArg (fun φ : L ⟶ _ => φ.app d z.1) hs).trans
        (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app d z) hG))
      ((congrArg (fun φ : L ⟶ _ => φ.app d z.1) hsν).trans
        ((congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app d z) hν).trans
          (congrArg (fun φ : PrLTensor.{w, u} ⟶ _ => φ.app d (f.app d z)) toOperators_proj).symm))
    let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop a.down).op
    have key : ∀ φ : (A : SSet.{u + 1}) ⟶ SimplicialNerve ProductOperators.{w, u},
        (show ProductOperators.{w, u} from EnrichedFunctor.obj (φ.app d z) ⟨a⟩) =
          (show ProductOperators.{w, u} from
            EnrichedFunctor.obj (φ.app (op ⦋0⦌) ((A : SSet.{u + 1}).map θ z)) ⟨⟨0⟩⟩) := fun φ => by
      rw [NatTrans.naturality_apply φ θ z]
      rfl
    refine (key (A.ι ≫ s)).trans (Eq.trans ?_ (key (f ≫ toOperators)).symm)
    exact congrArg (fun v => EnrichedFunctor.obj v ⟨⟨0⟩⟩) (hsv (L.map θ z.1))
  -- the diagram of paths
  let F := ProductOperators.ofFamilies.{w, u}
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) :=
    fun X Y => inferInstance
  have hsrc : trivialFibrations (mapOfEnriched (Paths.source F)) :=
    rlp_monomorphisms_mapOfEnriched (Paths.source F) (fun X => ⟨⟨X⟩, rfl⟩)
      Paths.rlp_monomorphisms_source
  have ht := rlp_monomorphisms_mapOfEnriched (Paths.target F) (fun X => ⟨⟨X⟩, rfl⟩)
    fun X Y => Paths.rlp_monomorphisms_target X Y
      (ProductOperators.exists_retraction_ofFamilies X.obj Y.obj)
  have := ht A.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (f ≫ mapOfEnriched (Paths.constant F)) A.ι (mapOfEnriched (Paths.target F)) s :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((mapOfEnriched_comp _ _).symm.trans
      (congrArg mapOfEnriched (Paths.constant_comp_target F)))).trans hsA.symm)⟩
  let z := sq.lift
  refine ⟨z ≫ mapOfEnriched (Paths.source F), ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapOfEnriched (Paths.source F))
      sq.fac_left).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (f ≫ ·) ((mapOfEnriched_comp _ _).symm.trans
      ((congrArg mapOfEnriched (Paths.constant_comp_source F)).trans mapOfEnriched_id))).trans
      (Category.comp_id f)
  · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) mapOfEnriched_target_proj.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ProductOperators.proj) sq.fac_right).trans
        hsν)))
  · have e := (areNaturallyEquivalent_of_comp_eq hsrc
      (f := (z ≫ mapOfEnriched (Paths.source F)) ≫ mapOfEnriched (Paths.constant F)) (g := z) (by
        rw [Category.assoc, ← mapOfEnriched_comp, Paths.constant_comp_source, mapOfEnriched_id,
          Category.comp_id])).comp_right (mapOfEnriched (Paths.target F))
    rw [Category.assoc, ← mapOfEnriched_comp, Paths.constant_comp_target, sq.fac_right] at e
    have e' := e.comp_right ProductOperators.forget
    rw [Category.assoc, hs] at e'
    exact e'

/-! ### Homotopies -/

variable (L) in
/-- The two ends of a cylinder. -/
abbrev cylinderEnds : (Δ[1] ⊗ L : SSet.{u + 1}).Subcomplex := (∂Δ[1]).preimage (fst Δ[1] L)

theorem vertex_mem_cylinderEnds (k : (Δ[1] ⊗ L : SSet.{u + 1}) _⦋0⦌) :
    k ∈ (cylinderEnds L).obj (op ⦋0⦌) := by
  change k.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).obj _
  rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.obj₀Equiv k.1, rfl⟩ with h | h
  · exact subsetCube.mem_boundary_one_iff.2 (Or.inl h)
  · exact subsetCube.mem_boundary_one_iff.2 (Or.inr h)

/-- The edge of the interval between its vertices. -/
abbrev intervalEdge : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- **A homotopy whose components are operators over identities lifts to the operad.** -/
theorem exists_homotopy_lift (C : L ⟶ PrLTensor.{w, u}) (G : Δ[1] ⊗ L ⟶ CatInfty.{u})
    (hends : (cylinderEnds L).ι ≫ G = (cylinderEnds L).ι ≫ snd _ _ ≫ C ≫ toCatInfty)
    (hcomp : ∀ v : L _⦋0⦌,
      ∃ (g : CatFamily.productObj (PresentableFamily.toCatFamily (vertexFamily (C.app _ v))) ⟶
          CatFamily.productObj (PresentableFamily.toCatFamily (vertexFamily (C.app _ v))))
        (o : PresentableFamily.toCatFamily (vertexFamily (C.app _ v)) ⟶
          PresentableFamily.toCatFamily (vertexFamily (C.app _ v))),
        PresentableFamily.IsMultilinear.{w} o ∧
          Straightening.arrowOfEdge (C := CatObj.{u})
            (G.app (op ⦋1⦌) (intervalEdge, L.σ 0 v)) = Arrow.mk g ∧
          (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} (vertexFamily (C.app _ v)).1 ⟶
              FinPtd.of (vertexFamily (C.app _ v)).1 from CatFamily.index o) :
            ComposableArrows FinPtd.{u + 1} 1) =
              NFin.{u + 1}.σ 0 (proj.app _ (C.app _ v)) ∧
          AreNaturallyEquivalent g (CatFamily.productHom o)) :
    ∃ H : Δ[1] ⊗ L ⟶ PrLTensor.{w, u},
      (cylinderEnds L).ι ≫ H = (cylinderEnds L).ι ≫ snd _ _ ≫ C ∧
        H ≫ proj = snd _ _ ≫ C ≫ proj ∧ AreNaturallyEquivalent (H ≫ toCatInfty) G := by
  refine exists_extension_areNaturallyEquivalent (cylinderEnds L) vertex_mem_cylinderEnds
    ((cylinderEnds L).ι ≫ snd _ _ ≫ C) G (snd _ _ ≫ C ≫ proj)
    (by simp only [Category.assoc]; exact hends)
    (by simp only [Category.assoc]) fun {k l} e => ?_
  obtain ⟨⟨a, σ⟩, hk, hl⟩ := e
  obtain ⟨o₁, ho₁, hg₁, hi₁⟩ := exists_operatorArrow_toCatInfty (C.app _ σ)
    (x := C.app _ k.2) (y := C.app _ l.2)
    ((SSet.δ_naturality_apply C 1 σ).symm.trans (congrArg (C.app _) (congrArg Prod.snd hk)))
    ((SSet.δ_naturality_apply C 0 σ).symm.trans (congrArg (C.app _) (congrArg Prod.snd hl)))
  by_cases ha : ((a, σ) : (Δ[1] ⊗ L : SSet.{u + 1}) _⦋1⦌) ∈ (cylinderEnds L).obj (op ⦋1⦌)
  · refine ⟨_, o₁, ho₁, ?_, hi₁, areNaturallyEquivalent_refl _⟩
    exact (congrArg (Straightening.arrowOfEdge (C := CatObj.{u}))
      (congrArg (fun φ : ((cylinderEnds L) : SSet.{u + 1}) ⟶ CatInfty.{u} =>
        φ.app (op ⦋1⦌) ⟨(a, σ), ha⟩) hends)).trans hg₁
  -- the diagonal
  have ha' : a = intervalEdge := by
    have hne : stdSimplex.asOrderHom a 1 = 1 ∧ stdSimplex.asOrderHom a 0 = 0 :=
      ⟨(Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h =>
          ha (subsetCube.mem_boundary_one_iff.2 (Or.inl h)),
        (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right fun h =>
          ha (subsetCube.mem_boundary_one_iff.2 (Or.inr h))⟩
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    · exact hne.2
    · exact hne.1
  subst ha'
  have hσ₀ : L.δ 0 σ = l.2 := congrArg Prod.snd hl
  let T : (Δ[1] ⊗ L : SSet.{u + 1}) _⦋2⦌ :=
    (stdSimplex.objEquiv.symm (SimplexCategory.σ 0), L.σ 1 σ)
  have hT₁ : (Δ[1] ⊗ L : SSet.{u + 1}).δ 1 T = (intervalEdge, σ) :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (δ_comp_σ_self_apply (n := 1) 1 σ)
  have hT₀ : (Δ[1] ⊗ L : SSet.{u + 1}).δ 0 T = (intervalEdge, L.σ 0 l.2) :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      ((δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl σ).trans
        (congrArg (L.σ 0) hσ₀))
  let b : (Δ[1] ⊗ L : SSet.{u + 1}) _⦋1⦌ := (stdSimplex.const 1 0 _, σ)
  have hT₂ : (Δ[1] ⊗ L : SSet.{u + 1}).δ 2 T = b :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (δ_comp_σ_succ_apply (n := 1) 1 σ)
  have hb : b ∈ (cylinderEnds L).obj (op ⦋1⦌) :=
    subsetCube.mem_boundary_one_iff.2 (Or.inl rfl)
  obtain ⟨g₀, o₀, ho₀, hg₀, hi₀, hgo₀⟩ := hcomp l.2
  obtain ⟨g, hg⟩ := exists_arrow (Edge.mk' (G.app (op ⦋1⦌) (intervalEdge, σ)))
    (A := CatFamily.productObj (PresentableFamily.toCatFamily (vertexFamily (C.app _ k.2))))
    (B := CatFamily.productObj (PresentableFamily.toCatFamily (vertexFamily (C.app _ l.2))))
    (congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
      ((SSet.δ_naturality_apply G 1 _).symm.trans
        ((congrArg (G.app _) hk).trans (congrArg (fun φ : ((cylinderEnds L) : SSet.{u + 1}) ⟶ _ =>
          φ.app (op ⦋0⦌) ⟨k, vertex_mem_cylinderEnds k⟩) hends))))
    (congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
      ((SSet.δ_naturality_apply G 0 _).symm.trans
        ((congrArg (G.app _) hl).trans (congrArg (fun φ : ((cylinderEnds L) : SSet.{u + 1}) ⟶ _ =>
          φ.app (op ⦋0⦌) ⟨l, vertex_mem_cylinderEnds l⟩) hends))))
  have htri : AreNaturallyEquivalent
      (X := (CatFamily.productObj (PresentableFamily.toCatFamily
        (vertexFamily (C.app _ k.2)))).carrier)
      (Y := (CatFamily.productObj (PresentableFamily.toCatFamily
        (vertexFamily (C.app _ l.2)))).carrier) g (CatFamily.productHom o₁ ≫ g₀) := by
    refine areNaturallyEquivalent_of_triangle (G.app _ T) ?_ ?_ ?_
    · rw [← SSet.δ_naturality_apply, hT₂]
      exact (congrArg (Straightening.arrowOfEdge (C := CatObj.{u}))
        (congrArg (fun φ : ((cylinderEnds L) : SSet.{u + 1}) ⟶ CatInfty.{u} =>
          φ.app (op ⦋1⦌) ⟨b, hb⟩) hends)).trans hg₁
    · rw [← SSet.δ_naturality_apply, hT₀]
      exact hg₀
    · rw [← SSet.δ_naturality_apply, hT₁]
      exact hg
  refine ⟨g, o₁ ≫ o₀, PresentableFamily.isMultilinear_comp ho₁ ho₀, hg, ?_, ?_⟩
  · refine hi₁.trans (mk₁_comp_of_degenerate _ _ _ hi₀).symm
  · refine htri.trans ?_
    refine (hgo₀.comp_left (CatFamily.productHom o₁)).trans ?_
    exact (congrArg (AreNaturallyEquivalent _) (CatFamily.productHom_comp o₁ o₀).symm).mp
      (areNaturallyEquivalent_refl _)

end FieldTheoryResults.SurfaceTFT

end
