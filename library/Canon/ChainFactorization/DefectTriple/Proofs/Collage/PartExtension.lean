/-
Extension from a part is left adjoint to restriction of symmetric monoidal functors.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PartFamily
import Canon.ChainFactorization.DefectTriple.Proofs.TransformationCurrying
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AdjunctionFromCounit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Extension from a part is left adjoint to restriction

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration with split slices and cofinal cylinders on a
property of vertices.  Then the extension of symmetric monoidal functors on these vertices by
colimits is left adjoint, with invertible unit, to restriction: at every functor on the part
there is an invertible universal arrow to restriction, at a functor extended by colimits.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main results

* `FieldTheoryResults.DefectTriple.exists_adjunction_part`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- The member of a family precomposed in the parameter. -/
theorem atVertex_comp_whiskerLeft {Y L M : SSet.{u}} (r : L ⟶ M) (G : Y ⊗ M ⟶ V) (l : L _⦋0⦌) :
    atVertex l ≫ Y ◁ r ≫ G = atVertex (r.app _ l) ≫ G := by
  rw [← Category.assoc]
  refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp [SSet.const_comp]

/-- A vertex of the part has the property. -/
theorem vertexProperty_of_mem {v : X _⦋0⦌} (hv : v ∈ (X.fullSubcomplex_o P).obj (op ⦋0⦌)) :
    P v :=
  (congrArg P ((congrArg (fun k ↦ X.map k v)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
      (X.map_id_apply _ v))).mp (hv 0)

/-- An edge whose ends have the property is in the part. -/
theorem edge_mem_fullSubcomplex_o {e : X _⦋1⦌} (h₁ : P (X.δ 1 e)) (h₀ : P (X.δ 0 e)) :
    e ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌) := fun i ↦ by
  fin_cases i
  · exact (congrArg (fun k ↦ P (X.map (Quiver.Hom.op k) e))
      SimplexCategory.δ_one_eq_const).mp h₁
  · exact (congrArg (fun k ↦ P (X.map (Quiver.Hom.op k) e))
      SimplexCategory.δ_zero_eq_const).mp h₀

/-- The inclusion of a part kept by coCartesian lifts keeps coCartesian edges. -/
theorem isSymMonFunctor_fullSubcomplex_o_ι (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e)) :
    IsSymMonFunctor ((X.fullSubcomplex_o P).ι ≫ π) π (X.fullSubcomplex_o P).ι := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have := SSet.quasicategory_fullSubcomplex (X := X) P
  refine ⟨rfl, fun e he ↦ isCoCartesianEdge_map_of_exists_lift
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) _) hπ.1 _ (fun v f hf ↦ ?_) he⟩
  obtain ⟨e', h₁, h₂, h₃, h₄⟩ := hP v.1 f hf (vertexProperty_of_mem v.2)
  refine ⟨⟨e', edge_mem_fullSubcomplex_o (h₁.symm ▸ vertexProperty_of_mem v.2) h₄⟩, Subtype.ext h₁,
    h₂, isCoCartesianEdge_fullSubcomplex_o_ι_comp h₃, h₃⟩

/-- **Extension from the part is left adjoint to restriction, with invertible unit.** -/
theorem exists_adjunction_part (hq : InfinityCat.IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e) :
    ∃ (_ : Quasicategory (FunTensor ((X.fullSubcomplex_o P).ι ≫ π) q : SSet.{u}))
      (_ : Quasicategory (FunTensor π q : SSet.{u}))
      (G : (FunTensor ((X.fullSubcomplex_o P).ι ≫ π) q : SSet.{u}) ⟶
        (FunTensor π q : SSet.{u}))
      (res : (FunTensor π q : SSet.{u}) ⟶
        (FunTensor ((X.fullSubcomplex_o P).ι ≫ π) q : SSet.{u})),
      res ≫ (FunTensor ((X.fullSubcomplex_o P).ι ≫ π) q).ι =
        (FunTensor π q).ι ≫ (MonoidalClosed.pre (X.fullSubcomplex_o P).ι).app V ∧
      AreNaturallyEquivalent (𝟙 _) (G ≫ res) ∧
      ∀ a, IsExtendedFrom π P q ((homVertexEquiv X V).symm (G.app _ a).1) ∧
        ∃ e : Edge a (res.app _ (G.app _ a)), IsInvertibleEdge e ∧ IsUniversalArrow res e := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let W := X.fullSubcomplex_o P
  let A : SSet.{u} := FunTensor (W.ι ≫ π) q
  let D : SSet.{u} := FunTensor π q
  have hA : Quasicategory A := inferInstance
  have hD : Quasicategory D := inferInstance
  let evA := MonoidalClosed.uncurry (FunTensor (W.ι ≫ π) q).ι
  let evD := MonoidalClosed.uncurry (FunTensor π q).ι
  have hevA : evA ≫ q = fst _ A ≫ W.ι ≫ π := uncurry_funTensor_ι_comp _ q
  have hevD : evD ≫ q = fst _ D ≫ π := uncurry_funTensor_ι_comp _ q
  have hmA : ∀ a, IsSymMonFunctor (W.ι ≫ π) q (atVertex a ≫ evA) := fun a ↦
    (congrArg (IsSymMonFunctor (W.ι ≫ π) q)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ a)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 a.2.2)
  obtain ⟨res, hres⟩ : ∃ res : D ⟶ A, res ≫ (FunTensor (W.ι ≫ π) q).ι =
      (FunTensor π q).ι ≫ (MonoidalClosed.pre W.ι).app V :=
    ⟨Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_fullSubcomplex_o_ι hπ hP) q),
      Subcomplex.lift_ι _ _⟩
  have hevres : _ ◁ res ≫ evA = W.ι ▷ D ≫ evD := by
    rw [← MonoidalClosed.uncurry_natural_left, hres, MonoidalClosed.uncurry_pre_app]
  -- the extension
  obtain ⟨GA, hGA, αA, memA, -⟩ := exists_partFamily hq hπ hP hQ hQc hsplit hcyl evA hevA hmA
  let G : A ⟶ D := Subcomplex.lift (MonoidalClosed.curry GA)
    (range_curry_le_funTensor GA hGA fun a ↦ (memA a).1)
  have hGι : MonoidalClosed.uncurry (G ≫ (FunTensor π q).ι) = GA := by
    rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  have hGval : ∀ a, (homVertexEquiv _ _).symm (G.app _ a).1 = atVertex a ≫ GA := fun a ↦
    (homVertexEquiv_symm_eq_atVertex_comp G a).trans (by rw [hGι])
  -- the unit is invertible
  have hGres : MonoidalClosed.uncurry ((G ≫ res) ≫ (FunTensor (W.ι ≫ π) q).ι) =
      W.ι ▷ A ≫ GA := by
    rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app, hGι]
  obtain ⟨Ha, Ha₀, Ha₁, Hab, Hai⟩ := αA.symm_of_nerve.exists_invertibleTransformation
  obtain ⟨a, a₀, a₁, ae⟩ := exists_transformation_of_family (f := 𝟙 A) (g := G ≫ res)
    (p := W.ι ≫ π) (q := q) Ha (by rw [Ha₀, Category.id_comp])
    (by rw [Ha₁, hGres]) (Hab.trans (congrArg (_ ≫ ·) hevA))
  have hai : IsInvertibleTransformation a := by
    refine isInvertibleTransformation_of_tracks a (ψ := 𝟙 _)
      (by rw [ae, id_whiskerRight, Category.id_comp]) fun z ↦ ?_
    exact (isInvertibleTransformation_iff_edges _).1 Hai z
  -- the counit
  let P' := X ◁ res ≫ GA
  have hP' : P' ≫ q = fst _ D ≫ π := by
    rw [Category.assoc, hGA, whiskerLeft_fst_assoc]
  have hjP : AreNaturallyEquivalentOver q (W.ι ▷ D ≫ P') (W.ι ▷ D ≫ evD) := by
    rw [← hevres, ← whisker_exchange_assoc]
    exact αA.precomp_of_quasicategory _
  obtain ⟨GD, hGD, -, -, univ⟩ := exists_partFamily hq hπ hP hQ hQc hsplit hcyl (W.ι ▷ D ≫ evD)
    (by rw [Category.assoc, hevD, whiskerRight_fst_assoc]) (fun d ↦ by
      rw [← hevres, atVertex_comp_whiskerLeft]
      exact hmA _)
  obtain ⟨L₁, L₁₀, L₁₁, L₁b, L₁i⟩ := univ P' hP' hjP
  obtain ⟨E, E₀, E₁, Eb, Ei⟩ :=
    univ evD hevD (AreNaturallyEquivalentOver.refl_of_quasicategory q _)
  have hL : AreNaturallyEquivalentOver q GD P' :=
    InfinityCat.areNaturallyEquivalentOver_of_transformation L₁ L₁₀ L₁₁
      (L₁b.trans (congrArg (_ ≫ ·) hGD.symm))
      ((isInvertibleTransformation_iff_edges _).2 fun z ↦ L₁i z.1 z.2 (Or.inr (by
        rw [atVertex_comp_whiskerLeft]
        exact (memA _).2)))
  obtain ⟨L₂, L₂₀, L₂₁, L₂b, L₂i⟩ := hL.symm_of_nerve.exists_invertibleTransformation
  obtain ⟨Hc, Hc₀, Hc₁, Hcb, Hci⟩ := exists_composite_transformation (π := q) L₂ E L₂₀
    (L₂₁.trans E₀.symm) L₂b (Eb.trans (congrArg (_ ≫ ·) hP'.symm))
  have hci : ∀ x d, (P x ∨ IsExtendedFrom π P q (atVertex d ≫ evD)) →
      IsEquivalenceEdge_o (Edge.mk' (track Hc ((x, d) : (X ⊗ D) _⦋0⦌))) := fun x d h ↦
    Hci _ ((isInvertibleTransformation_iff_edges _).1 L₂i _) (Ei x d h)
  obtain ⟨c, c₀, c₁, ce⟩ := exists_transformation_of_family (f := res ≫ G) (g := 𝟙 D)
    (p := π) (q := q) Hc
    (by rw [Hc₀, Category.assoc, MonoidalClosed.uncurry_natural_left, hGι])
    (by rw [Hc₁, E₁, Category.id_comp]) (Hcb.trans (congrArg (_ ≫ ·) hP'))
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_counit (C := ⟨A, hA⟩) (D := ⟨D, hD⟩)
    (ObjectProperty.homMk G) (ObjectProperty.homMk res) a₀ a₁ hai c₀ c₁
    (show IsInvertibleTransformation (G ▷ Δ[1] ≫ c) by
      refine isInvertibleTransformation_of_tracks _ (H := Hc) (ψ := X ◁ G) ?_ fun z ↦ ?_
      · rw [Category.assoc, MonoidalClosed.uncurry_natural_left,
          ← associator_naturality_middle_assoc, ce]
      · refine hci z.1 (G.app _ z.2) (Or.inr ?_)
        refine (congrArg (IsExtendedFrom π P q) ?_).mpr (memA z.2).2
        rw [← hGval]
        exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm)
    (show IsInvertibleTransformation (c ≫ res) by
      refine isInvertibleTransformation_of_tracks _ (H := Hc) (ψ := W.ι ▷ D) ?_ fun z ↦ ?_
      · rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
          ← associator_naturality_left_assoc, ce]
      · refine hci z.1.1 z.2 (Or.inl ?_)
        exact vertexProperty_of_mem z.1.2)
  refine ⟨hA, hD, G, res, hres, ⟨a, a₀, a₁, hai⟩, fun x ↦ ⟨(hGval x).symm ▸ (memA x).2, ?_⟩⟩
  obtain ⟨-, -, hu⟩ := adj.isUnitTransformation
  obtain ⟨e, he, huniv⟩ := hu x
  exact ⟨e, isInvertibleEdge_of_edge_eq (f := Edge.mk' _) he.symm (hadj x), huniv⟩

end FieldTheoryResults.DefectTriple

end
