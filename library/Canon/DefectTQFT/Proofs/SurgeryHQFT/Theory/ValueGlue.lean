/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.AmalgamEdges
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingReorder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GluingFilling
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapPaste
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueMap

/-!
# Linear maps of glued fillings

Over a gluing of X-cobordisms with the weight corrected by the Maslov index, some filling of the
composite has the composite of the linear maps of the fillings of the pieces, through the
transports of the identifications of the marks.

## Main results

* `DefectTQFT.SurgeryHQFT.IsFillingValue.exists_glue`: gluing.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex
open scoped Manifold ContDiff

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}

/-- The incoming Lagrangian subspace carried through the bordism under a weighted
X-cobordism. -/
theorem pushLagrangian_cobordismBordism (W : WeightedXCobordism X x) :
    (cobordismBordism W.toXCobordism).pushLagrangian W.lagrangian₀ = W.pushLagrangian := by
  refine congrArg₂ (fun (p : C(W.toXCobordism.xBase₀.M, W.toXCobordism.W))
      (q : C(W.toXCobordism.xBase₁.M, W.toXCobordism.W)) =>
    (W.lagrangian₀.comap (singularCohomologyB.map ℝ ℝ 1 p)).map (singularCohomologyB.map ℝ ℝ 1 q))
    ?_ ?_
  exacts [ContinuousMap.ext (cobordismBordism_inCollar W.toXCobordism),
    ContinuousMap.ext (cobordismBordism_outCollar W.toXCobordism)]

/-- The outgoing Lagrangian subspace carried back through the bordism under a weighted
X-cobordism. -/
theorem pullLagrangian_cobordismBordism (W : WeightedXCobordism X x) :
    (cobordismBordism W.toXCobordism).pullLagrangian W.lagrangian₁ = W.pullLagrangian := by
  refine congrArg₂ (fun (p : C(W.toXCobordism.xBase₀.M, W.toXCobordism.W))
      (q : C(W.toXCobordism.xBase₁.M, W.toXCobordism.W)) =>
    (W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 q)).map (singularCohomologyB.map ℝ ℝ 1 p))
    ?_ ?_
  exacts [ContinuousMap.ext (cobordismBordism_inCollar W.toXCobordism),
    ContinuousMap.ext (cobordismBordism_outCollar W.toXCobordism)]

variable {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory}
  {N : NeutralBraiding A} {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η) {W₀ W₁ W : WeightedXCobordism X x}
  {f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀}
  {a : Mark x W₀.base₀.toXManifold} {b : Mark x W₀.base₁.toXManifold}
  {b' : Mark x W₁.base₀.toXManifold} {d : Mark x W₁.base₁.toXManifold}
  {a' : Mark x W.base₀.toXManifold} {d' : Mark x W.base₁.toXManifold}

/-- **Gluing.**  If all fillings of the first cobordism have the same linear map, some filling of
the composite has the composite of the linear maps. -/
theorem IsFillingValue.exists_glue
    (D : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W₀.base₀ W.base₀ D.base₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W₁.base₁ W.base₁ D.base₁)
    (hf : IgnoresWeights map ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f)
    (hw : IgnoresWeights map ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ D)
    (i : Mark.Iso D.base₀ a a') (l : Mark.Iso f b b') (j : Mark.Iso D.base₁ d d')
    (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    {v₀ : obj (markSurface φ c W₀.base₀ a) →ₗ[k] obj (markSurface φ c W₀.base₁ b)}
    (hv₀ : ∀ F₀ : Filling W₀.toXCobordism a b, IsFillingValue φ c N hN map F₀ v₀)
    (F₀ : Filling W₀.toXCobordism a b) {F₁ : Filling W₁.toXCobordism b' d}
    {v₁ : obj (markSurface φ c W₁.base₀ b') →ₗ[k] obj (markSurface φ c W₁.base₁ d)}
    (hv₁ : IsFillingValue φ c N hN map F₁ v₁) :
    ∃ (F : Filling W.toXCobordism a' d')
      (v : obj (markSurface φ c W.base₀ a') →ₗ[k] obj (markSurface φ c W.base₁ d')),
      IsFillingValue φ c N hN map F v ∧
      v ∘ₗ (markTransport φ c hZ (M := W₀.base₀) (N := W.base₀) i h₀).toLinearMap =
        (markTransport φ c hZ (M := W₁.base₁) (N := W.base₁) j h₁).toLinearMap ∘ₗ
          (v₁ ∘ₗ ((markTransport φ c hZ (M := W₀.base₁) (N := W₁.base₀) l hf).toLinearMap ∘ₗ
            v₀)) := by
  classical
  -- the fillings with the same order on the middle mark
  have hpair : ∀ {u v : Fin b.T.numVertices}, {u, v} ∈ b.T.faces →
      {l.e u, l.e v} ∈ b'.T.faces := fun {u v} huv => by
    simpa [Finset.image_insert] using (l.mem_iff {u, v}).2 huv
  obtain ⟨F₀', hord, hfull⟩ := F₀.exists_filling_order₁ (fun u => (F₁.ι₀ (l.e u) : ℕ))
    (fun u v e => l.e.injective (F₁.injective₀ (Fin.ext e)))
    fun u v huv hm => F₁.lt₀ _ _ (l.lt u v huv hm) (hpair hm)
  obtain ⟨g₀, hg₀, rfl⟩ := hv₀ F₀'
  obtain ⟨g₁, hg₁, rfl⟩ := hv₁
  obtain ⟨F, hP, hL, σ, hσ, hdeg, e₀, e₁, hA, hd₀, hd₁⟩ :=
    exists_filling_paste_of_gluing D φ l i j F₀' F₁ hord fun s hs _ => hfull s hs
  obtain ⟨v, hv⟩ := exists_isFillingValue φ c N hN map F
  refine ⟨F, v, hv, ?_⟩
  obtain ⟨g, hg, rfl⟩ := hv
  -- the maps of the systems
  have key := map_paste hZ (S₀ := markSurface φ c W₀.base₀ a)
    (S₁ := markSurface φ c W₀.base₁ b) (S₁' := markSurface φ c W₁.base₀ b')
    (S₂ := markSurface φ c W₁.base₁ d) (S := markSurface φ c W.base₀ a')
    (S' := markSurface φ c W.base₁ d') (V₁ := cobordismBordism W₀.toXCobordism)
    (V₂ := cobordismBordism W₁.toXCobordism) (V := cobordismBordism W.toXCobordism)
    (isOriented_filling F₀') (fun e he => exists_germ_filling F₀' he)
    (marksMatch_fillingData φ c N hN W₀ F₀') (isOriented_filling F₁)
    (fun e he => exists_germ_filling F₁ he) (marksMatch_fillingData φ c N hN W₁ F₁)
    f.toDiffeomorph (preserves_markSurface φ c f b b') (image_markPoints_of_iso φ c l)
    (hf.imp_right fun h => keepsLagrangian_markSurface φ c h b b')
    D.base₀.toDiffeomorph (preserves_markSurface φ c D.base₀ a a')
    (image_markPoints_of_iso φ c i)
    (h₀.imp_right fun h => keepsLagrangian_markSurface φ c h a a')
    D.base₁.toDiffeomorph (preserves_markSurface φ c D.base₁ d d')
    (image_markPoints_of_iso φ c j)
    (h₁.imp_right fun h => keepsLagrangian_markSurface φ c h d d') hP
    (fun p q => by
      constructor
      · intro e
        obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
        refine ⟨m, (D.isClosedEmbedding₀.injective hm).symm.trans
          (cobordismBordism_outCollar _ m).symm, ?_⟩
        exact (D.isClosedEmbedding₁.injective ((D.glue m).symm.trans (hm.trans e))).symm.trans
          (cobordismBordism_inCollar W₁.toXCobordism _).symm
      · rintro ⟨m, rfl, rfl⟩
        exact (congrArg D.j₀ (cobordismBordism_outCollar _ m)).trans ((D.glue m).trans
          (congrArg D.j₁ (cobordismBordism_inCollar W₁.toXCobordism _).symm)))
    (fun m => (congrArg D.j₀ (cobordismBordism_inCollar _ m)).trans
      ((D.incl₀_comp m).trans (cobordismBordism_inCollar W.toXCobordism _).symm))
    (fun m => (congrArg D.j₁ (cobordismBordism_outCollar _ m)).trans
      ((D.incl₁_comp m).trans (cobordismBordism_outCollar W.toXCobordism _).symm))
    hσ (hL.obj_eq c N hN)
    (fun e => (Labelling.obj_data_eq c N hN hdeg e).trans
      (congrArg (fun d' => TetraSystem.DualData.obj d' e) (Labelling.data_paste c N hN hP _ _ hL)))
    (fun t => (Labelling.coupon_data_eq c N hN hσ hdeg t).trans
      (congrArg (fun d' => Arrow.mk (TetraSystem.DualData.coupon d' t))
        (Labelling.data_paste c N hN hP _ _ hL)))
    (n₁ := W₀.weight) (n₂ := W₁.weight) (n := W.weight)
    (hw.imp_right fun ⟨_, _, _, β, hβ, e⟩ => ⟨β, hβ, e.trans (congrArg
      (W₀.weight + W₁.weight - ·) (congrArg₂ (fun L L' => β.maslovIndexB L W₀.lagrangian₁ L')
        (pushLagrangian_cobordismBordism W₀).symm (congrArg (Submodule.map _)
          (pullLagrangian_cobordismBordism W₁).symm)))⟩)
    hg₀ hg₁ hg
  -- the factors
  have hscalar : valueScalar (k := k) φ c W a' F.T (F.deg φ) =
      valueScalar (k := k) φ c W₁ b' F₁.T (F₁.deg φ) *
        valueScalar (k := k) φ c W₀ a F₀'.T (F₀'.deg φ) := by
    have hb : edgeProduct (colourDim (k := k) c) b.T (b.deg φ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun _ _ => hdim _
    have hPF := edgeProduct_amalgam (colourDim (k := k) c) hA F₀'.injective₁
      (F₁.injective₀.comp l.e.injective) F₀'.lt₁ F₀'.mem₁
      (fun s hs => by
        rw [← Finset.image_image]
        exact F₁.mem₀ _ ((l.mem_iff s).2 hs))
      (fun s hs _ => hfull s hs) hd₀ hd₁ fun u v huv => F₀'.deg_ι₁ φ huv
    have hia : edgeProduct (colourDim (k := k) c) a'.T (a'.deg φ) =
        edgeProduct (colourDim (k := k) c) a.T (a.deg φ) := edgeProduct_mark_iso φ _ i
    have hlb : edgeProduct (colourDim (k := k) c) b'.T (b'.deg φ) =
        edgeProduct (colourDim (k := k) c) b.T (b.deg φ) := edgeProduct_mark_iso φ _ l
    unfold valueScalar
    erw [hia, hlb, eq_div_of_mul_eq hb hPF]
    field_simp
  refine LinearMap.ext fun z => ?_
  have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) z
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, hscalar]
  rw [mul_comm]
  exact congrArg _ hk

end DefectTQFT.SurgeryHQFT

end
