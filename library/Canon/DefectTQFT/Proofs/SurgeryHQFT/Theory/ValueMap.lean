/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Transport
import Canon.Lemmas.HQFT.StateSum.Transfer
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValueExists
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Naturality

/-!
# Maps of fillings along X-homeomorphisms and changes of map

The linear map of a filling follows X-homeomorphisms and changes of the map of the cobordism with
the same holonomy: the transports of the isomorphisms of marks intertwine the maps of a filling
and of the filling carried along.

## Main results

* `DefectTQFT.SurgeryHQFT.IsFillingValue.map_xHomeomorph`: X-homeomorphisms.
* `DefectTQFT.SurgeryHQFT.IsFillingValue.transfer`: changes of map.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex
open scoped Manifold ContDiff

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Data

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory)

/-- Equal labels give equal colours. -/
theorem faceColour_eq_of_eq {g g' : Fin 4 → Fin 4 → G} (h : g' = g)
    (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
    (hg' : ∀ a b d, a < b → b < d → g' a d = g' a b * g' b d) (j : Fin 4) :
    faceColour c g' hg' j = faceColour c g hg j := by
  subst h
  rfl

variable [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

/-- Equal labels and orientations give equal coupons. -/
theorem tetraCoupon_eq_of_eq {g g' : Fin 4 → Fin 4 → G} (h : g' = g) {p p' : Bool} (hp : p' = p)
    (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
    (hg' : ∀ a b d, a < b → b < d → g' a d = g' a b * g' b d) :
    Arrow.mk (tetraCoupon c N hN g' hg' p') = Arrow.mk (tetraCoupon c N hN g hg p) := by
  subst h hp
  rfl

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {B : Set W} {B' : Set W'}
  {T : TetraSystem W B} {T' : TetraSystem W' B'} {L : Labelling G T} {L' : Labelling G T'}

/-- Systems labelled alike are coloured alike. -/
theorem Labelling.data_congr {σ : Fin T.card → Fin T'.card}
    (hd : ∀ t, L'.deg (σ t) = L.deg t) (hp : ∀ t, T'.positive (σ t) = T.positive t) :
    (∀ a, (L'.data c N hN).obj (σ a.1, a.2) = (L.data c N hN).obj a) ∧
      ∀ t, Arrow.mk ((L'.data c N hN).coupon (σ t)) = Arrow.mk ((L.data c N hN).coupon t) :=
  ⟨fun a => faceColour_eq_of_eq c (hd a.1) (L.trans a.1) (L'.trans (σ a.1)) a.2,
    fun t => tetraCoupon_eq_of_eq c N hN (hd t) (hp t) (L.trans t) (L'.trans (σ t))⟩

end Data

section Edge

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- Isomorphic marks have the same products over their edges. -/
theorem edgeProduct_mark_iso {k : Type w} [CommMonoid k] (d : G → k)
    {M N : XManifold.{0} X x 2} {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') : edgeProduct d m'.T (m'.deg φ) = edgeProduct d m.T (m.deg φ) := by
  classical
  let img : m.T.Simplex 1 → m'.T.Simplex 1 := fun t =>
    ⟨t.1.image i.e, (i.mem_iff _).2 t.2.1,
      by rw [Finset.card_image_of_injective _ i.e.injective, t.2.2]⟩
  have hpair : ∀ (t : m.T.Simplex 1) a b, {t.vertex a, t.vertex b} ∈ m.T.faces := fun t a b =>
    (m.T.complex.isRelLowerSet_faces t.2.1).2
      (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex,
        Finset.orderEmbOfFin_mem]) (Finset.insert_nonempty _ _)
  have hv : ∀ t a, i.e (t.vertex a) = (img t).vertex a := fun t => congrFun
    (Finset.orderEmbOfFin_unique (img t).2.2
      (fun a => Finset.mem_image_of_mem i.e (Finset.orderEmbOfFin_mem _ _ a))
      fun a b hab => i.lt _ _ (t.vertex.strictMono hab) (hpair t a b))
  have hbij : Function.Bijective img := by
    refine ⟨fun t t' h => Subtype.ext (Finset.image_injective i.e.injective
      (congrArg Subtype.val h :)), fun t' => ⟨⟨t'.1.image i.e.symm, (i.mem_iff _).1 ?_,
      by rw [Finset.card_image_of_injective _ i.e.symm.injective, t'.2.2]⟩, Subtype.ext ?_⟩⟩ <;>
      simp [img, Finset.image_image, t'.2.1]
  refine (Fintype.prod_bijective img hbij _ _ fun t => ?_).symm
  rw [← hv t 1, ← hv t 0, i.deg_eq φ (hpair t 1 0)]

end Edge

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory}
  {N : NeutralBraiding A} {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η) {W W' : WeightedXCobordism X x}
  {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
  {a' : Mark x W'.base₀.toXManifold} {b' : Mark x W'.base₁.toXManifold}

/-- **Fillings with the same triangulation, signs and degrees.**  If a homeomorphism carries the
one triangulation to the other and is, on the ends, the maps of isomorphisms of marks, then the
transports intertwine the linear maps. -/
theorem IsFillingValue.intertwine {F₁ : Filling W.toXCobordism a b}
    {F₂ : Filling W'.toXCobordism a' b'} {e₀ : W.base₀.toXManifold.XHomeomorph W'.base₀.toXManifold}
    {e₁ : W.base₁.toXManifold.XHomeomorph W'.base₁.toXManifold}
    (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b')
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W.base₀ W'.base₀ e₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W.base₁ W'.base₁ e₁)
    (hw : IgnoresWeights map ∨ W.weight = W'.weight)
    (Ψ : W.toXCobordism.W ≃ₜ W'.toXCobordism.W)
    (hΨ : Ψ '' (𝓡∂ 3).boundary W.toXCobordism.W = (𝓡∂ 3).boundary W'.toXCobordism.W)
    (hin : ∀ y, Ψ (W.toXCobordism.incl₀ y) = W'.toXCobordism.incl₀ (e₀.toDiffeomorph y))
    (hout : ∀ y, Ψ (W.toXCobordism.incl₁ y) = W'.toXCobordism.incl₁ (e₁.toDiffeomorph y))
    {σ : Fin (fillingSystem F₁).card ≃ Fin (fillingSystem F₂).card}
    (hσ : TetraSystem.IsReindex ((fillingSystem F₁).map Ψ hΨ) (fillingSystem F₂) σ)
    (hd : ∀ t, (fillingLabelling φ F₂).deg (σ t) = (fillingLabelling φ F₁).deg t)
    (he : valueScalar (k := k) φ c W' a' F₂.T (F₂.deg φ) =
      valueScalar (k := k) φ c W a F₁.T (F₁.deg φ))
    {f₁ : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    {f₂ : obj (markSurface φ c W'.base₀ a') →ₗ[k] obj (markSurface φ c W'.base₁ b')}
    (hf₁ : IsFillingValue φ c N hN map F₁ f₁) (hf₂ : IsFillingValue φ c N hN map F₂ f₂) :
    f₂ ∘ₗ (markTransport φ c hZ i h₀).toLinearMap =
      (markTransport φ c hZ j h₁).toLinearMap ∘ₗ f₁ := by
  obtain ⟨g₁, hg₁, rfl⟩ := hf₁
  obtain ⟨g₂, ⟨e, hB, q, q', hT, hm, G', hq, hq', hin', hout', hG, rfl⟩, rfl⟩ := hf₂
  have hΦ : (Ψ.trans e) '' (𝓡∂ 3).boundary W.toXCobordism.W =
      (𝓡∂ 3).boundary W'.toXCobordism.W := by
    exact (Set.image_comp e Ψ _).trans ((congrArg (Set.image e) hΨ).trans hB)
  have hσ' : TetraSystem.IsReindex ((fillingSystem F₁).map (Ψ.trans e) hΦ)
      ((fillingSystem F₂).map e hB) σ := fun t =>
    ⟨ContinuousMap.ext fun y => congrArg e (DFunLike.congr_fun (hσ t).1 y), (hσ t).2⟩
  obtain ⟨ho, hc⟩ := Labelling.data_congr (L := fillingLabelling φ F₁)
    (L' := fillingLabelling φ F₂) c N hN (σ := σ) hd fun t => (hσ t).2
  have key := transport_comp_map hZ (S := markSurface φ c W.base₀ a)
    (S' := markSurface φ c W.base₁ b) (R := markSurface φ c W'.base₀ a')
    (R' := markSurface φ c W'.base₁ b') (V' := cobordismBordism W.toXCobordism)
    (V := cobordismBordism W'.toXCobordism) (d' := (fillingLabelling φ F₁).data c N hN)
    (d := ((fillingLabelling φ F₂).data c N hN).map e hB) hT hm G' hG e₀.toDiffeomorph
    (preserves_markSurface φ c e₀ a a') (image_markPoints_of_iso φ c i)
    (h₀.imp_right fun h => keepsLagrangian_markSurface φ c h a a') e₁.toDiffeomorph
    (preserves_markSurface φ c e₁ b b') (image_markPoints_of_iso φ c j)
    (h₁.imp_right fun h => keepsLagrangian_markSurface φ c h b b') (Ψ.trans e) hΦ hq hq'
    (fun y => (congrArg e (((congrArg Ψ (cobordismBordism_inCollar W.toXCobordism y)).trans
      (hin y)).trans (cobordismBordism_inCollar W'.toXCobordism _).symm)).trans (hin' _))
    (fun y => (congrArg e (((congrArg Ψ (cobordismBordism_outCollar W.toXCobordism y)).trans
      (hout y)).trans (cobordismBordism_outCollar W'.toXCobordism _).symm)).trans (hout' _))
    hσ' ho hc (n := W'.weight) hw hg₁
  refine LinearMap.ext fun v => ?_
  have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, he]
  exact congrArg (valueScalar (k := k) φ c W a F₁.T (F₁.deg φ) • ·) hk.symm

/-- **X-homeomorphisms.**  The transports intertwine the map of a filling and that of the filling
carried along. -/
theorem IsFillingValue.map_xHomeomorph (E : W.toXCobordism.XHomeomorph W'.toXCobordism)
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W.base₀ W'.base₀ E.base₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W.base₁ W'.base₁ E.base₁)
    (hw : IgnoresWeights map ∨ W.weight = W'.weight)
    (i : Mark.Iso E.base₀ a a') (j : Mark.Iso E.base₁ b b') {F : Filling W.toXCobordism a b}
    {f₁ : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    {f₂ : obj (markSurface φ c W'.base₀ a') →ₗ[k] obj (markSurface φ c W'.base₁ b')}
    (hf₁ : IsFillingValue φ c N hN map F f₁)
    (hf₂ : IsFillingValue φ c N hN map (F.map E i j) f₂) :
    f₂ ∘ₗ (markTransport φ c hZ (M := W.base₀) (N := W'.base₀) i h₀).toLinearMap =
      (markTransport φ c hZ (M := W.base₁) (N := W'.base₁) j h₁).toLinearMap ∘ₗ f₁ := by
  have hdeg : (F.map E i j).deg φ = F.deg φ := funext₂ (F.deg_map φ E i j)
  refine IsFillingValue.intertwine hZ (e₀ := E.base₀) (e₁ := E.base₁) i j h₀ h₁ hw
    E.toDiffeomorph.toHomeomorph
    (Diffeomorph.image_boundary (by simp) E.toDiffeomorph) E.incl₀_comp E.incl₁_comp
    (σ := Equiv.refl _) (fun t => ⟨rfl, rfl⟩) (fun t => ?_) ?_ hf₁ hf₂
  · funext p q
    exact congrFun₂ hdeg ((fillingTet F t).vertex q) ((fillingTet F t).vertex p)
  · refine congrArg₂ (fun P Q => P⁻¹ * Q) ?_ (edgeProduct_mark_iso φ _ i)
    exact congrArg (edgeProduct (colourDim (k := k) c) F.T) hdeg

/-- **Changes of map.**  The transports intertwine the map of a filling and that of the filling
for a map with the same holonomy. -/
theorem IsFillingValue.transfer {g : C(W.toXCobordism.W, X)}
    {g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x}
    {g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x}
    (δ : ∀ p, Path (g p) (W.toXCobordism.charMap p))
    (hA : ∀ p ∈ Set.range W.toXCobordism.incl₀ ∪ Set.range W.toXCobordism.incl₁,
      ∃ h : W.toXCobordism.charMap p = g p, ((δ p).cast rfl h.symm).Homotopic (Path.refl (g p)))
    (hδ : ∀ (p q : W.toXCobordism.W) (c : Path p q), ((c.map g.continuous).trans (δ q)).Homotopic
      ((δ p).trans (c.map W.toXCobordism.charMap.continuous)))
    {e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold}
    {e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold}
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁)
    {a' : Mark x (withCharMap W g g₀ g₁).base₀.toXManifold}
    {b' : Mark x (withCharMap W g g₀ g₁).base₁.toXManifold}
    (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b') {F : Filling W.toXCobordism a b}
    {f₁ : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    {f₂ : obj (markSurface φ c (withCharMap W g g₀ g₁).base₀ a') →ₗ[k]
      obj (markSurface φ c (withCharMap W g g₀ g₁).base₁ b')}
    (hf₁ : IsFillingValue φ c N hN map F f₁)
    (hf₂ : IsFillingValue (W := withCharMap W g g₀ g₁) φ c N hN map
      (F.transfer δ hA he₀ he₁ i j) f₂) :
    f₂ ∘ₗ (markTransport φ c hZ i h₀).toLinearMap =
      (markTransport φ c hZ j h₁).toLinearMap ∘ₗ f₁ := by
  have hdeg := F.deg_transfer φ δ hA hδ he₀ he₁ i j
  refine IsFillingValue.intertwine hZ (W' := withCharMap W g g₀ g₁) i j h₀ h₁ (Or.inr rfl)
    (Homeomorph.refl _) (Set.image_id _)
    (fun y => congrArg W.toXCobordism.incl₀ (he₀ y).symm)
    (fun y => congrArg W.toXCobordism.incl₁ (he₁ y).symm)
    (σ := Equiv.refl _) (fun t => ⟨rfl, rfl⟩) (fun t => ?_) ?_ hf₁ hf₂
  · funext p q
    exact congrFun₂ hdeg ((fillingTet F t).vertex q) ((fillingTet F t).vertex p)
  · refine congrArg₂ (fun P Q => P⁻¹ * Q) ?_ (edgeProduct_mark_iso φ _ i)
    exact congrArg (edgeProduct (colourDim (k := k) c) F.T) hdeg

end DefectTQFT.SurgeryHQFT

end
