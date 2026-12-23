import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ProductLift
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.TransformationOperators
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Lift
import Canon.Lemmas.InfinityCat.LeftStraighten.EndsFamily
import Canon.Lemmas.InfinityCat.RelativeHomotopy

/-!
# Transformations of the diagrams of algebras lift to the operad

A transformation between the diagrams of two algebras among presentable infinity-categories whose
component at `{*, 1}` preserves small colimits is a diagram of operators.  Its lift to the paths
along the functor of products may be prescribed at both ends, where the algebras themselves give
constant paths.  The starts of these paths are a transformation in the operad that restricts to
the two algebras.  It is the given one up to a natural equivalence, which may be taken constant at
both algebras.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7.

## Main results

* `InfinityCat.PrLTensor.exists_lift_homotopy`: the lift, and its natural equivalence to the given
  transformation.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open InfinityCat.CatTransfer (intervalEdge)

noncomputable section

namespace InfinityCat

/-- Diagrams of operators with the same vertices and the same images are equal. -/
theorem ProductOperators.hom_ext_of_vertices {L : SSet.{u + 1}}
    {s s' : L ⟶ SimplicialNerve ProductOperators.{w, u}}
    (h₀ : ∀ k, s.app (op ⦋0⦌) k = s'.app (op ⦋0⦌) k) (h₁ : s ≫ forget = s' ≫ forget)
    (h₂ : s ≫ proj = s' ≫ proj) : s = s' := by
  ext d σ
  refine eq_of_app_eq (fun a => ?_) (ConcreteCategory.congr_hom (congr_app h₁ d) σ)
    (ConcreteCategory.congr_hom (congr_app h₂ d) σ)
  have hv : ∀ t : L ⟶ SimplicialNerve ProductOperators.{w, u},
      (EnrichedFunctor.obj ((SimplicialNerve ProductOperators.{w, u}).map
          (SimplexCategory.const ⦋0⦌ d.unop a.down).op (t.app d σ)) ⟨⟨0⟩⟩) =
        EnrichedFunctor.obj (t.app (op ⦋0⦌) (vertexAt σ a)) ⟨⟨0⟩⟩ :=
    fun t => congrArg (fun v => EnrichedFunctor.obj v ⟨⟨0⟩⟩)
      (NatTrans.naturality_apply t (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ).symm
  exact (hv s).trans ((congrArg (fun v => EnrichedFunctor.obj v ⟨⟨0⟩⟩) (h₀ _)).trans (hv s').symm)

namespace PrLTensor

open ProductOperators CoherentNerve LeftStraighten

variable (H : shape.{u} ⊗ Δ[1] ⟶ CatInfty.{u}) {a a' : NFin.{u + 1} ⟶ PrLTensor.{w, u}}

/-- A morphism between equal ends is naturally equivalent to another with an equivalent arrow. -/
theorem areNaturallyEquivalent_of_arrow_eq {A B A' B' : CatObj.{u}} {f f' : A ⟶ B}
    {g g' : A' ⟶ B'} (h : Arrow.mk f = Arrow.mk g) (h' : Arrow.mk f' = Arrow.mk g')
    (e : AreNaturallyEquivalent (X := A'.carrier) (Y := B'.carrier) g g') :
    AreNaturallyEquivalent (X := A.carrier) (Y := B.carrier) f f' := by
  obtain rfl : A = A' := congrArg Comma.left h
  obtain rfl : B = B' := congrArg Comma.right h
  obtain rfl := Arrow.mk_injective _ _ h
  obtain rfl := Arrow.mk_injective _ _ h'
  exact e

section Lift

variable (h₀ : ι₀ ≫ H = diagram a) (h₁ : ι₁ ≫ H = diagram a')
    (ha : IsOperadMap (𝟙 NFin.{u + 1}) proj.{w, u} a)
    (ha' : IsOperadMap (𝟙 NFin.{u + 1}) proj.{w, u} a')
    (hc : ∀ f : CatFamily.productObj (PresentableFamily.toCatFamily
          (vertexFamily (a.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩)))) ⟶
        CatFamily.productObj (PresentableFamily.toCatFamily
          (vertexFamily (a'.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩)))),
      Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (verticalEdge ⟨NFin.pt.{u} 1⟩)) =
        Arrow.mk f → SSet.PreservesSmallColimits.{w} (X := (CatFamily.productObj _).carrier)
          (Y := (CatFamily.productObj _).carrier) f)

include h₀ h₁ ha ha' hc

/-- A transformation of the diagrams of two algebras that preserves small colimits at `{*, 1}` ends
a path that begins in the operad.  At the algebras the path is constant. -/
theorem exists_lift_paths :
    ∃ z : shape.{u} ⊗ Δ[1] ⟶ SimplicialNerve (Paths ofFamilies.{w, u}),
      z ≫ mapOfEnriched (Paths.target ofFamilies) ≫ ProductOperators.forget = H ∧
        (z ≫ mapOfEnriched (Paths.source ofFamilies)) ≫ proj = fst _ _ ≫ NFin.ofULift ∧
          ι₀ ≫ z = (NFin.ofULift ≫ a) ≫ mapOfEnriched (Paths.constant ofFamilies) ∧
            ι₁ ≫ z = (NFin.ofULift ≫ a') ≫ mapOfEnriched (Paths.constant ofFamilies) := by
  have haa : ∀ i, ![a, a'] i ≫ proj = 𝟙 NFin.{u + 1} := fun i => by
    fin_cases i
    · exact ha.1
    · exact ha'.1
  let X : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ → PresentableFamily.{w, u} := fun z =>
    vertexFamily ((![a, a'] (stdSimplex.asOrderHom z.2 0)).app _ (NFin.ofULift.app _ z.1))
  obtain ⟨s, hsH, hsν, hsv⟩ := ProductOperators.exists_lift H (fst _ _ ≫ NFin.ofULift) X
    (fun z => by
      obtain ⟨k, x⟩ := z
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i
      · exact obj_app_end H 0 h₀ k
      · exact obj_app_end H 1 h₁ k)
    (fun z => by
      refine (nerveEquiv.symm_apply_apply _).symm.trans (congrArg nerveEquiv.symm ?_)
      have h := ConcreteCategory.congr_hom (congr_app (haa (stdSimplex.asOrderHom z.2 0))
        (op ⦋0⦌)) (NFin.ofULift.app _ z.1)
      refine (congrArg nerveEquiv h).symm.trans ?_
      rfl)
    (fun {z z'} e => by
      obtain ⟨⟨σ, x⟩, rfl, rfl⟩ := e
      obtain ⟨i, j, hij, rfl⟩ : ∃ i j, ∃ hij : i ≤ j, x = intervalEdge i j hij :=
        ⟨_, _, (stdSimplex.asOrderHom x).monotone (Fin.zero_le 1),
          SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
      exact exists_operator_edge H h₀ h₁ ha ha' hc σ i j hij rfl rfl)
  -- the given lifts at the ends
  let a₀ : shape.{u} ⟶ PrLTensor.{w, u} := NFin.ofULift ≫ a
  let a₁ : shape.{u} ⟶ PrLTensor.{w, u} := NFin.ofULift ≫ a'
  have he₀ : ι₀ ≫ s = a₀ ≫ toOperators := by
    refine ProductOperators.hom_ext_of_vertices (fun k => ?_) ?_ ?_
    · exact (hsv (k, stdSimplex.obj₀Equiv.symm 0)).trans (CoherentNerve.vertex_ext rfl)
    · rw [Category.assoc, hsH, h₀]
      rfl
    · rw [Category.assoc, hsν, Category.assoc, toOperators_proj, reassoc_of% ι₀_fst,
        show a₀ ≫ proj = NFin.ofULift from by rw [Category.assoc, ha.1, Category.comp_id]]
  have he₁ : ι₁ ≫ s = a₁ ≫ toOperators := by
    refine ProductOperators.hom_ext_of_vertices (fun k => ?_) ?_ ?_
    · exact (hsv (k, stdSimplex.obj₀Equiv.symm 1)).trans (CoherentNerve.vertex_ext rfl)
    · rw [Category.assoc, hsH, h₁]
      rfl
    · rw [Category.assoc, hsν, Category.assoc, toOperators_proj, reassoc_of% ι₁_fst,
        show a₁ ≫ proj = NFin.ofULift from by rw [Category.assoc, ha'.1, Category.comp_id]]
  let c : PrLTensor.{w, u} ⟶ SimplicialNerve (Paths ofFamilies.{w, u}) :=
    mapOfEnriched (Paths.constant ofFamilies)
  have hcs : c ≫ mapOfEnriched (Paths.source ofFamilies) = 𝟙 _ :=
    (mapOfEnriched_comp _ _).symm.trans
      ((congrArg mapOfEnriched (Paths.constant_comp_source _)).trans mapOfEnriched_id)
  have hct : c ≫ mapOfEnriched (Paths.target ofFamilies) = toOperators :=
    (mapOfEnriched_comp _ _).symm.trans (congrArg mapOfEnriched (Paths.constant_comp_target _))
  have sq : CommSq (twoCopies.desc (a₀ ≫ c) (a₁ ≫ c)) (twoCopies.ends shape.{u})
      (mapOfEnriched (Paths.target ofFamilies)) s := ⟨by
    ext d x
    rcases x with x | x
    · exact ConcreteCategory.congr_hom (congr_app
        (((Category.assoc _ _ _).trans (congrArg (a₀ ≫ ·) hct)).trans he₀.symm) d) x
    · exact ConcreteCategory.congr_hom (congr_app
        (((Category.assoc _ _ _).trans (congrArg (a₁ ≫ ·) hct)).trans he₁.symm) d) x⟩
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) :=
    fun X Y => inferInstance
  have hT := rlp_monomorphisms_mapOfEnriched (Paths.target ofFamilies.{w, u})
    (fun X => ⟨⟨X⟩, rfl⟩)
    fun X Y => Paths.rlp_monomorphisms_target X Y (exists_retraction_ofFamilies X.obj Y.obj)
  have : HasLiftingProperty (twoCopies.ends shape.{u}) (mapOfEnriched (Paths.target ofFamilies)) :=
    hT _ ((MorphismProperty.monomorphisms.iff _).2 inferInstance)
  refine ⟨sq.lift, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ProductOperators.forget) sq.fac_right).trans hsH)
  · exact (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ ·)
      mapOfEnriched_target_proj.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ProductOperators.proj) sq.fac_right).trans hsν)))
  · exact congrArg (twoCopies.inl ≫ ·) sq.fac_left
  · exact congrArg (twoCopies.inr ≫ ·) sq.fac_left

/-- **A transformation of the diagrams of two algebras that preserves small colimits at `{*, 1}`
comes from one of the algebras**, up to a natural equivalence that is constant at both algebras. -/
theorem exists_lift_homotopy :
    ∃ t : shape.{u} ⊗ Δ[1] ⟶ PrLTensor.{w, u},
      t ≫ proj = fst _ _ ≫ NFin.ofULift ∧
        ι₀ ≫ t = NFin.ofULift ≫ a ∧ ι₁ ≫ t = NFin.ofULift ≫ a' ∧
          ∃ T : (shape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ CatInfty.{u}, ι₀ ≫ T = t ≫ toCatInfty ∧ ι₁ ≫ T = H ∧
            ι₀ ▷ Δ[1] ≫ T = fst _ _ ≫ diagram a ∧ ι₁ ▷ Δ[1] ≫ T = fst _ _ ≫ diagram a' ∧
              IsInvertibleTransformation T := by
  obtain ⟨z, hz, hzp, hz₀, hz₁⟩ := exists_lift_paths H h₀ h₁ ha ha' hc
  let σ := mapOfEnriched (Paths.source ofFamilies.{w, u})
  let c := mapOfEnriched (Paths.constant ofFamilies.{w, u})
  let τ := mapOfEnriched (Paths.target ofFamilies.{w, u})
  have hcs : c ≫ σ = 𝟙 _ := (mapOfEnriched_comp _ _).symm.trans
    ((congrArg mapOfEnriched (Paths.constant_comp_source _)).trans mapOfEnriched_id)
  have hct : c ≫ τ ≫ ProductOperators.forget = toCatInfty :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ProductOperators.forget)
      ((mapOfEnriched_comp _ _).symm.trans (congrArg mapOfEnriched
        (Paths.constant_comp_target _)))).trans toOperators_forget)
  have hend : ∀ {i : shape.{u} ⟶ shape.{u} ⊗ Δ[1]} {b : shape.{u} ⟶ PrLTensor.{w, u}},
      i ≫ z = b ≫ c → i ≫ z ≫ σ = b := fun {i b} h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) h).trans ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) hcs).trans (Category.comp_id b))))
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) :=
    fun X Y => inferInstance
  have hσ : trivialFibrations σ := rlp_monomorphisms_mapOfEnriched (Paths.source ofFamilies.{w, u})
    (fun X => ⟨⟨X⟩, rfl⟩) Paths.rlp_monomorphisms_source
  have hc' : ∀ {i : shape.{u} ⟶ shape.{u} ⊗ Δ[1]} {b : shape.{u} ⟶ PrLTensor.{w, u}},
      i ≫ z = b ≫ c → i ≫ (z ≫ σ) ≫ c = i ≫ z := fun {i b} h => by
    rw [← Category.assoc, hend h]
    exact h.symm
  obtain ⟨W, hW₀, hW₁, hWi, hW⟩ := exists_invertibleTransformation_rel hσ (f := (z ≫ σ) ≫ c)
    (g := z) (by rw [Category.assoc, hcs, Category.comp_id]) (twoCopies.ends shape.{u}) (by
      ext d x
      rcases x with x | x
      · exact ConcreteCategory.congr_hom (congr_app (hc' hz₀) d) x
      · exact ConcreteCategory.congr_hom (congr_app (hc' hz₁) d) x)
  have hT : ∀ {j : shape.{u} ⟶ twoCopies shape.{u}} {b : shape.{u} ⟶ PrLTensor.{w, u}},
      (j ≫ twoCopies.ends _) ≫ z = b ≫ c →
        (j ≫ twoCopies.ends _) ▷ Δ[1] ≫ W ≫ τ ≫ ProductOperators.forget =
          fst _ _ ≫ b ≫ toCatInfty := fun {j b} h => by
    rw [MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% hWi, whiskerRight_fst_assoc, hct]
    exact congrArg (fun b => fst _ _ ≫ b ≫ toCatInfty) ((Category.assoc _ _ _).symm.trans (hend h))
  refine ⟨z ≫ σ, hzp, hend hz₀, hend hz₁, W ≫ τ ≫ ProductOperators.forget, ?_, ?_,
    hT (j := twoCopies.inl) hz₀, hT (j := twoCopies.inr) hz₁, fun k => ?_⟩
  · rw [reassoc_of% hW₀, hct]
    exact (Category.assoc _ _ _).symm
  · rw [reassoc_of% hW₁, hz]
  · refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (τ ≫ ProductOperators.forget)) ?_
      ((hW k).map (τ ≫ ProductOperators.forget))
    exact (SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 _) ≫ W)
      (τ ≫ ProductOperators.forget)).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

end Lift

end PrLTensor

end InfinityCat
