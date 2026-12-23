/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Union
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.HQFT.StateSum.Existence.UnionIso

/-!
# Laws of the spaces of unions of marks

The tensor decomposition of the space of a union of marks is natural, symmetric, associative and
unital.

## Main definitions

* `DefectTQFT.SurgeryHQFT.markUnit`: the space of a mark of an empty surface is the line.

## Main results

* `DefectTQFT.SurgeryHQFT.markTransport_union`, `markTransport_unionSwap`,
  `markTransport_unionAssoc`, `markTransport_unionEmpty`.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR BordismB
open scoped ContDiff TensorProduct

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {A : Type u}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (φ : FundamentalGroup.Concat X x ≃* G) (c : ∀ g, (γ.component g).FullSubcategory)
  {k : Type w} [Field k]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

/-- The union equivalence, read backwards, as a morphism. -/
theorem markUnionEquiv_symm {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : IgnoresWeights map ∨ IsDirectSum M N L D) (a : Mark x M.toXManifold)
    (b : Mark x N.toXManifold) :
    (markUnionEquiv D φ c a b hZ hD).symm.toLinearMap =
      ((μ (markSurface φ c M a) (markSurface φ c N b)).hom ≫
        (unionTransport D φ c a b hZ hD).hom).hom :=
  rfl

/-- The decomposition is natural in isomorphisms of marks. -/
theorem markTransport_union {M N L M' N' L' : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : IgnoresWeights map ∨ IsDirectSum M N L D)
    (D' : M'.toXManifold.DisjointUnion N'.toXManifold L'.toXManifold)
    (hD' : IgnoresWeights map ∨ IsDirectSum M' N' L' D')
    {f : M.toXManifold.XHomeomorph M'.toXManifold} {g : N.toXManifold.XHomeomorph N'.toXManifold}
    (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ p, h.toDiffeomorph (D.i p) = D'.i (f.toDiffeomorph p))
    (hj : ∀ p, h.toDiffeomorph (D.j p) = D'.j (g.toDiffeomorph p))
    {a : Mark x M.toXManifold} {b : Mark x N.toXManifold} {a' : Mark x M'.toXManifold}
    {b' : Mark x N'.toXManifold} (i : Mark.Iso f a a') (j : Mark.Iso g b b')
    (hf : IgnoresWeights map ∨ RespectsLagrangian M M' f)
    (hg : IgnoresWeights map ∨ RespectsLagrangian N N' g)
    (hh : IgnoresWeights map ∨ RespectsLagrangian L L' h) :
    (markUnionEquiv D' φ c a' b' hZ hD').toLinearMap ∘ₗ
        (markTransport φ c hZ (Mark.Iso.union h hi hj i j) hh).toLinearMap =
      TensorProduct.map (markTransport φ c hZ i hf).toLinearMap
          (markTransport φ c hZ j hg).toLinearMap ∘ₗ
        (markUnionEquiv D φ c a b hZ hD).toLinearMap := by
  have hF := hf.imp_right fun h => keepsLagrangian_markSurface φ c (f := f) h a a'
  have hG := hg.imp_right fun h => keepsLagrangian_markSurface φ c (f := g) h b b'
  have hH := hh.imp_right fun e => keepsLagrangian_markSurface φ c (f := h) e (a.union D b)
    (a'.union D' b')
  let F := diffeoTransport hZ (S := markSurface φ c M a) (T := markSurface φ c M' a')
    f.toDiffeomorph (preserves_markSurface φ c f a a') (image_markPoints_of_iso φ c i) hF
  let G' := diffeoTransport hZ (S := markSurface φ c N b) (T := markSurface φ c N' b')
    g.toDiffeomorph (preserves_markSurface φ c g b b') (image_markPoints_of_iso φ c j) hG
  let H := diffeoTransport hZ (S := markSurface φ c L (a.union D b))
    (T := markSurface φ c L' (a'.union D' b')) h.toDiffeomorph
    (preserves_markSurface φ c h _ _)
    (image_markPoints_of_iso φ c (Mark.Iso.union h hi hj i j)) hH
  have hp := MappingCylinder.preserves_image_marks_sum (S := markSurface φ c M a)
    (T := markSurface φ c M' a') (S' := markSurface φ c N b) (T' := markSurface φ c N' b')
    (preserves_markSurface φ c f a a') (image_markPoints_of_iso φ c i)
    (preserves_markSurface φ c g b b') (image_markPoints_of_iso φ c j)
  have hFG := keepsLagrangian_or_sum (S := markSurface φ c M a) (T := markSurface φ c M' a')
    (S' := markSurface φ c N b) (T' := markSurface φ c N' b')
    (preserves_markSurface φ c f a a') (image_markPoints_of_iso φ c i)
    (preserves_markSurface φ c g b b') (image_markPoints_of_iso φ c j) hF hG
  have key : (F.hom ⊗ₘ G'.hom) ≫
      ((μ _ _).hom ≫ (unionTransport D' φ c a' b' hZ hD').hom) =
        ((μ _ _).hom ≫ (unionTransport D φ c a b hZ hD).hom) ≫ H.hom := by
    have hs : (F.hom ⊗ₘ G'.hom) ≫ (μ (markSurface φ c M' a') (markSurface φ c N' b')).hom = _ :=
      diffeoTransport_sum hZ _ _ _ _ hp.1 hp.2 hF hG hFG
    rw [reassoc_of% hs, Category.assoc]
    refine congrArg (_ ≫ ·) (diffeoTransport_square hZ ?_ _ _ _ _ _ _ _ _ _ _ _ _)
    rintro (p | p)
    · exact (unionDiffeo_inl D' _).trans
        ((hi p).symm.trans (congrArg h.toDiffeomorph (unionDiffeo_inl D p).symm))
    · exact (unionDiffeo_inr D' _).trans
        ((hj p).symm.trans (congrArg h.toDiffeomorph (unionDiffeo_inr D p).symm))
  have key' : H.hom ≫ ((μ _ _) ≪≫ unionTransport D' φ c a' b' hZ hD').inv =
      ((μ _ _) ≪≫ unionTransport D φ c a b hZ hD).inv ≫ (F.hom ⊗ₘ G'.hom) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.trans_hom, key, ← Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact congrArg ModuleCat.Hom.hom key'

/-- The decomposition is symmetric. -/
theorem markTransport_unionSwap {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : IgnoresWeights map ∨ IsDirectSum M N L D)
    (D' : N.toXManifold.DisjointUnion M.toXManifold L.toXManifold)
    (hD' : IgnoresWeights map ∨ IsDirectSum N M L D') (hi : ∀ q, D'.i q = D.j q)
    (hj : ∀ p, D'.j p = D.i p) (a : Mark x M.toXManifold) (b : Mark x N.toXManifold)
    (hL : IgnoresWeights map ∨
      RespectsLagrangian L L (XManifold.XHomeomorph.refl L.toXManifold))
    (y : obj (markSurface φ c L (a.union D b))) :
    markUnionEquiv D' φ c b a hZ hD'
        (markTransport φ c hZ (Mark.unionSwap D D' a b hi hj) hL y) =
      TensorProduct.comm k (obj (markSurface φ c M a)) (obj (markSurface φ c N b))
        (markUnionEquiv D φ c a b hZ hD y) := by
  let H := diffeoTransport hZ (S := markSurface φ c L (a.union D b))
    (T := markSurface φ c L (b.union D' a)) (XManifold.XHomeomorph.refl L.toXManifold).toDiffeomorph
    (preserves_markSurface φ c _ _ _)
    (image_markPoints_of_iso φ c (Mark.unionSwap D D' a b hi hj))
    (hL.imp_right fun h => keepsLagrangian_markSurface φ c h _ _)
  have key : ((μ _ _).hom ≫ (unionTransport D φ c a b hZ hD).hom) ≫ H.hom =
      (β_ (obj (markSurface φ c M a)) (obj (markSurface φ c N b))).hom ≫
        ((μ _ _).hom ≫ (unionTransport D' φ c b a hZ hD').hom) := by
    rw [← Category.assoc (β_ _ _).hom, ← diffeoTransport_sumComm hZ]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (diffeoTransport_square hZ ?_ _ _ _ _ _ _ _ _ _ _ _ _)
    rintro (p | p)
    · exact ((unionDiffeo_inl D p).trans (hj p).symm).trans
        (unionDiffeo_inr D' p).symm
    · exact ((unionDiffeo_inr D p).trans (hi p).symm).trans
        (unionDiffeo_inl D' p).symm
  have key' : H.hom ≫ ((μ _ _) ≪≫ unionTransport D' φ c b a hZ hD').inv =
      ((μ _ _) ≪≫ unionTransport D φ c a b hZ hD).inv ≫ (β_ _ _).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.trans_hom, ← key, ← Iso.trans_hom,
      Iso.inv_hom_id_assoc]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key') y

/-- The decomposition is associative. -/
theorem markTransport_unionAssoc {M N P MN NP L : ExtendedXSurface X x}
    (D₁ : M.toXManifold.DisjointUnion N.toXManifold MN.toXManifold)
    (hD₁ : IgnoresWeights map ∨ IsDirectSum M N MN D₁)
    (D₂ : MN.toXManifold.DisjointUnion P.toXManifold L.toXManifold)
    (hD₂ : IgnoresWeights map ∨ IsDirectSum MN P L D₂)
    (E₁ : N.toXManifold.DisjointUnion P.toXManifold NP.toXManifold)
    (hE₁ : IgnoresWeights map ∨ IsDirectSum N P NP E₁)
    (E₂ : M.toXManifold.DisjointUnion NP.toXManifold L.toXManifold)
    (hE₂ : IgnoresWeights map ∨ IsDirectSum M NP L E₂)
    (h₁ : ∀ a, D₂.i (D₁.i a) = E₂.i a) (h₂ : ∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b))
    (h₃ : ∀ q, D₂.j q = E₂.j (E₁.j q)) (a : Mark x M.toXManifold) (b : Mark x N.toXManifold)
    (d : Mark x P.toXManifold)
    (hL : IgnoresWeights map ∨
      RespectsLagrangian L L (XManifold.XHomeomorph.refl L.toXManifold))
    (y : obj (markSurface φ c L ((a.union D₁ b).union D₂ d))) :
    TensorProduct.map LinearMap.id (markUnionEquiv E₁ φ c b d hZ hE₁).toLinearMap
        (markUnionEquiv E₂ φ c a (b.union E₁ d) hZ hE₂
          (markTransport φ c hZ (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b d) hL y)) =
      TensorProduct.assoc k (obj (markSurface φ c M a)) (obj (markSurface φ c N b))
          (obj (markSurface φ c P d))
        (TensorProduct.map (markUnionEquiv D₁ φ c a b hZ hD₁).toLinearMap LinearMap.id
          (markUnionEquiv D₂ φ c (a.union D₁ b) d hZ hD₂ y)) := by
  let S := markSurface φ c M a
  let T := markSurface φ c N b
  let U := markSurface φ c P d
  let u₁ := μ S T ≪≫ unionTransport D₁ φ c a b hZ hD₁
  let u₂ := μ (markSurface φ c MN (a.union D₁ b)) U ≪≫
    unionTransport D₂ φ c (a.union D₁ b) d hZ hD₂
  let e₁ := μ T U ≪≫ unionTransport E₁ φ c b d hZ hE₁
  let e₂ := μ S (markSurface φ c NP (b.union E₁ d)) ≪≫
    unionTransport E₂ φ c a (b.union E₁ d) hZ hE₂
  let H := diffeoTransport hZ (S := markSurface φ c L ((a.union D₁ b).union D₂ d))
    (T := markSurface φ c L (a.union E₂ (b.union E₁ d)))
    (XManifold.XHomeomorph.refl L.toXManifold).toDiffeomorph (preserves_markSurface φ c _ _ _)
    (image_markPoints_of_iso φ c (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b d))
    (hL.imp_right fun h => keepsLagrangian_markSurface φ c h _ _)
  have hid : ∀ V : DecoratedSurface (γ.component 1).FullSubcategory,
      (diffeoTransport hZ (SurfaceIso.refl V).toDiffeomorph (SurfaceIso.refl V).preserves
        (SurfaceIso.refl V).image_marks (Or.inr (SurfaceIso.refl V).comap_lagrangian)).hom = 𝟙 _ :=
    fun V => congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _)
  have hp := MappingCylinder.preserves_image_marks_sum (S := S.sum T)
    (T := markSurface φ c MN (a.union D₁ b)) (S' := U) (T' := U) (preserves_unionDiffeo D₁)
    (image_marks_unionDiffeo D₁ φ c a b) (SurfaceIso.refl U).preserves
    (SurfaceIso.refl U).image_marks
  have hq := MappingCylinder.preserves_image_marks_sum (S := S) (T := S) (S' := T.sum U)
    (T' := markSurface φ c NP (b.union E₁ d)) (SurfaceIso.refl S).preserves
    (SurfaceIso.refl S).image_marks (preserves_unionDiffeo E₁)
    (image_marks_unionDiffeo E₁ φ c b d)
  have hKp := keepsLagrangian_or_sum (S := S.sum T) (T := markSurface φ c MN (a.union D₁ b))
    (preserves_unionDiffeo D₁) (image_marks_unionDiffeo D₁ φ c a b)
    (SurfaceIso.refl U).preserves (SurfaceIso.refl U).image_marks
    (hD₁.imp_right (keepsLagrangian_unionDiffeo D₁ φ c a b))
    (Or.inr (SurfaceIso.refl U).comap_lagrangian)
  have hKq := keepsLagrangian_or_sum (S' := T.sum U) (T' := markSurface φ c NP (b.union E₁ d))
    (SurfaceIso.refl S).preserves (SurfaceIso.refl S).image_marks (preserves_unionDiffeo E₁)
    (image_marks_unionDiffeo E₁ φ c b d) (Or.inr (SurfaceIso.refl S).comap_lagrangian)
    (hE₁.imp_right (keepsLagrangian_unionDiffeo E₁ φ c b d))
  have hl := diffeoTransport_sum hZ (preserves_unionDiffeo D₁)
    (image_marks_unionDiffeo D₁ φ c a b) (SurfaceIso.refl U).preserves
    (SurfaceIso.refl U).image_marks hp.1 hp.2
    (hD₁.imp_right (keepsLagrangian_unionDiffeo D₁ φ c a b))
    (Or.inr (SurfaceIso.refl U).comap_lagrangian) hKp
  have hr := diffeoTransport_sum hZ (SurfaceIso.refl S).preserves (SurfaceIso.refl S).image_marks
    (preserves_unionDiffeo E₁) (image_marks_unionDiffeo E₁ φ c b d) hq.1 hq.2
    (Or.inr (SurfaceIso.refl S).comap_lagrangian)
    (hE₁.imp_right (keepsLagrangian_unionDiffeo E₁ φ c b d)) hKq
  rw [hid, tensorHom_id] at hl
  rw [hid, id_tensorHom] at hr
  have key : (u₁.hom ▷ obj U ≫ u₂.hom) ≫ H.hom =
      (α_ (obj S) (obj T) (obj U)).hom ≫ obj S ◁ e₁.hom ≫ e₂.hom := by
    simp only [u₁, u₂, e₁, e₂, Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc]
    erw [reassoc_of% hl, reassoc_of% hr, ← reassoc_of% (diffeoTransport_sumAssoc hZ S T U)]
    refine congrArg (fun e => _ ≫ _ ≫ e) ?_
    erw [diffeoTransport_comp hZ, diffeoTransport_comp hZ, diffeoTransport_comp hZ,
      diffeoTransport_comp hZ]
    refine congrArg Iso.hom (diffeoTransport_congr hZ ?_ _ _ _ _ _ _)
    rintro ((p | p) | p)
    all_goals simp only [Diffeomorph.coe_trans]
    · exact (congrArg (unionDiffeo D₂) (congrArg Sum.inl (unionDiffeo_inl D₁ p))).trans
        (((unionDiffeo_inl D₂ _).trans (h₁ p)).trans (unionDiffeo_inl E₂ p).symm)
    · exact (congrArg (unionDiffeo D₂) (congrArg Sum.inl (unionDiffeo_inr D₁ p))).trans
        (((unionDiffeo_inl D₂ _).trans (h₂ p)).trans
          ((congrArg (unionDiffeo E₂) (congrArg Sum.inr (unionDiffeo_inl E₁ p))).trans
            (unionDiffeo_inr E₂ _)).symm)
    · exact ((unionDiffeo_inr D₂ p).trans (h₃ p)).trans
        ((congrArg (unionDiffeo E₂) (congrArg Sum.inr (unionDiffeo_inr E₁ p))).trans
          (unionDiffeo_inr E₂ _)).symm
  have key' : H.hom ≫ e₂.inv ≫ obj S ◁ e₁.inv =
      u₂.inv ≫ u₁.inv ▷ obj U ≫ (α_ (obj S) (obj T) (obj U)).hom := by
    rw [Iso.eq_inv_comp, ← cancel_epi (u₁.hom ▷ obj U), hom_inv_whiskerRight_assoc]
    simp only [← Category.assoc]
    rw [key]
    simp
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key') y

section Empty

variable {M N : ExtendedXSurface X x}

open scoped Manifold in
/-- The empty surface and an empty X-surface. -/
def emptyDiffeo (hM : IsEmpty M.toXManifold.M) :
    (DecoratedSurface.empty (C := (γ.component 1).FullSubcategory)).surface.carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (toClosedSurface M.toXManifold).carrier where
  toEquiv := @Equiv.equivOfIsEmpty _ _ _ hM
  contMDiff_toFun p := isEmptyElim p
  contMDiff_invFun p := (hM.false p).elim

/-- The empty surface is the surface of a mark of an empty surface. -/
def emptyMarkIso (hM : IsEmpty M.toXManifold.M) (m : Mark x M.toXManifold) :
    SurfaceIso DecoratedSurface.empty (markSurface φ c M m) where
  toDiffeomorph := emptyDiffeo hM
  preserves p := isEmptyElim p
  image_marks := (Set.image_empty _).trans (Set.ext fun q => ⟨False.elim, fun _ => hM.false q.pt⟩)
  comap_lagrangian := by
    have : IsEmpty (toClosedSurface M.toXManifold).carrier := hM
    have h0 : ∀ z : singularCohomologyB ℝ (markSurface φ c M m).surface.carrier ℝ 1, z = 0 :=
      fun z => @Subsingleton.elim _ (singularCohomologyB.subsingleton_of_isEmpty
        (X := (toClosedSurface M.toXManifold).carrier) ℝ ℝ 1) z 0
    exact Submodule.ext fun z => by simp [h0 z]

/-- The space of a mark of an empty surface is the line. -/
def markUnit (hM : IsEmpty M.toXManifold.M) (m : Mark x M.toXManifold) :
    obj (markSurface φ c M m) ≃ₗ[k] k :=
  (ε ≪≫ diffeoTransport hZ (emptyMarkIso φ c hM m).toDiffeomorph (emptyMarkIso φ c hM m).preserves
    (emptyMarkIso φ c hM m).image_marks
    (Or.inr (emptyMarkIso φ c hM m).comap_lagrangian)).symm.toLinearEquiv

/-- Transports keep the unit. -/
theorem markUnit_transport (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M)
    {f : M.toXManifold.XHomeomorph N.toXManifold} {m : Mark x M.toXManifold}
    {m' : Mark x N.toXManifold} (i : Mark.Iso f m m')
    (h : IgnoresWeights map ∨ RespectsLagrangian M N f) (y : obj (markSurface φ c M m)) :
    markUnit φ c hZ hN m' (markTransport φ c hZ i h y) = markUnit φ c hZ hM m y := by
  let H := diffeoTransport hZ (S := markSurface φ c M m) (T := markSurface φ c N m')
    f.toDiffeomorph (preserves_markSurface φ c f m m') (image_markPoints_of_iso φ c i)
    (h.imp_right fun h => keepsLagrangian_markSurface φ c h m m')
  let tM := diffeoTransport hZ (emptyMarkIso φ c hM m).toDiffeomorph
    (emptyMarkIso φ c hM m).preserves (emptyMarkIso φ c hM m).image_marks
    (Or.inr (emptyMarkIso φ c hM m).comap_lagrangian)
  let tN := diffeoTransport hZ (emptyMarkIso φ c hN m').toDiffeomorph
    (emptyMarkIso φ c hN m').preserves (emptyMarkIso φ c hN m').image_marks
    (Or.inr (emptyMarkIso φ c hN m').comap_lagrangian)
  have key : tM.hom ≫ H.hom = tN.hom :=
    (diffeoTransport_comp hZ _ _ _ _ _ _).trans
      (congrArg Iso.hom (diffeoTransport_congr hZ (fun p => isEmptyElim p) _ _ _ _ _ _))
  have key' : H.hom ≫ (ε ≪≫ tN).inv = (ε ≪≫ tM).inv := by
    rw [Iso.comp_inv_eq, Iso.trans_hom, ← key]
    simp
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key') y

/-- Adding a mark of an empty surface tensors with the unit. -/
theorem markTransport_unionEmpty {L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : IgnoresWeights map ∨ IsDirectSum M N L D) [hN : IsEmpty N.toXManifold.M]
    (e : M.toXManifold.XHomeomorph L.toXManifold) (he : ∀ a, e.toDiffeomorph a = D.i a)
    (h : IgnoresWeights map ∨ RespectsLagrangian M L e) (a : Mark x M.toXManifold)
    (b : Mark x N.toXManifold) (y : obj (markSurface φ c M a)) :
    markUnionEquiv D φ c a b hZ hD (markTransport φ c hZ (Mark.unionEmpty D e he a b) h y) =
      y ⊗ₜ (markUnit φ c hZ hN b).symm 1 := by
  let S := markSurface φ c M a
  let H := diffeoTransport hZ (S := S) (T := markSurface φ c L (a.union D b)) e.toDiffeomorph
    (preserves_markSurface φ c e a _) (image_markPoints_of_iso φ c (Mark.unionEmpty D e he a b))
    (h.imp_right fun h => keepsLagrangian_markSurface φ c h a _)
  let tN := diffeoTransport hZ (emptyMarkIso φ c hN b).toDiffeomorph
    (emptyMarkIso φ c hN b).preserves (emptyMarkIso φ c hN b).image_marks
    (Or.inr (emptyMarkIso φ c hN b).comap_lagrangian)
  let g := (SurfaceIso.refl S).sumCongr (emptyMarkIso φ c hN b)
  have hs := diffeoTransport_sum hZ (SurfaceIso.refl S).preserves (SurfaceIso.refl S).image_marks
    (emptyMarkIso φ c hN b).preserves (emptyMarkIso φ c hN b).image_marks g.preserves
    g.image_marks (Or.inr (SurfaceIso.refl S).comap_lagrangian)
    (Or.inr (emptyMarkIso φ c hN b).comap_lagrangian) (Or.inr g.comap_lagrangian)
  rw [show (diffeoTransport hZ (SurfaceIso.refl S).toDiffeomorph (SurfaceIso.refl S).preserves
    (SurfaceIso.refl S).image_marks (Or.inr (SurfaceIso.refl S).comap_lagrangian)).hom = 𝟙 _ from
      congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _), id_tensorHom] at hs
  have key : obj S ◁ (ε.hom ≫ tN.hom) ≫ (μ S (markSurface φ c N b)).hom ≫
      (unionTransport D φ c a b hZ hD).hom = (ρ_ (obj S)).hom ≫ H.hom := by
    rw [whiskerLeft_comp, Category.assoc, reassoc_of% hs, ← diffeoTransport_sumEmpty hZ S,
      Category.assoc, Category.assoc]
    refine congrArg (fun e => _ ≫ _ ≫ e) (diffeoTransport_square hZ ?_ _ _ _ _ _ _ _ _ _ _ _ _)
    rintro (p | p)
    · exact (unionDiffeo_inl D p).trans (he p).symm
    · exact isEmptyElim p
  have key' : H.hom ≫ (μ S (markSurface φ c N b) ≪≫ unionTransport D φ c a b hZ hD).inv =
      (ρ_ (obj S)).inv ≫ obj S ◁ (ε.hom ≫ tN.hom) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.trans_hom, key, Iso.inv_hom_id_assoc]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key') y

end Empty

end DefectTQFT.SurgeryHQFT

end
