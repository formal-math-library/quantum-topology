/-
The cones of two diagrams of preimages over a manifold with structures are equivalent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.Preimages
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# The cones of two diagrams of preimages are equivalent

If families of `B`-manifolds are given by preimages under a function on one manifold then the cones
of their inclusions are equivalent.  So a symmetric monoidal functor takes all of them to relative
tensor products, or none.

## Main results

* `Checks.CollarAlgebra.IsPreimages.areNaturallyEquivalent_cocone`
* `Checks.CollarAlgebra.IsPreimages.isRelativeTensorProduct`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

/-- An edge of chains of an ordered set whose ends lie below one another is invertible. -/
theorem isInvertibleEdge_of_le {X : Type 1} [Preorder X] (s : (nerve X) _⦋1⦌)
    (h : s.obj 1 ≤ s.obj 0) : IsInvertibleEdge (Edge.mk' s) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  have : IsIso f := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

/-- The edges of the square of two diagrams with equivalent members are invertible. -/
theorem isInvertibleEdge_coneChainSquare {D : Type 1} [Category.{1} D] {X : Type 1} [Preorder X]
    (F G : D ⥤ X) {x : X} (hF : ∀ t, F.obj t ≤ x) (hG : ∀ t, G.obj t ≤ x)
    (hFG : ∀ t, F.obj t ≤ G.obj t) (hGF : ∀ t, G.obj t ≤ F.obj t)
    (b : (nerve D ⊗ Δ[1] : SSet.{1}) _⦋0⦌) :
    IsInvertibleEdge (Edge.mk' ((SSet.coneChainSquare F G hF hG hFG le_rfl).app (op ⦋1⦌)
      ((nerve D ⊗ Δ[1] : SSet.{1}).σ 0 b, stdSimplex.objMk₁ 1))) := by
  refine isInvertibleEdge_of_le _ ?_
  show (if (stdSimplex.objEquiv b.2).toOrderHom 0 = 0 then G.obj (b.1.obj 0) else x) ≤
    if (stdSimplex.objEquiv b.2).toOrderHom 0 = 0 then F.obj (b.1.obj 0) else x
  split_ifs
  · exact hGF _
  · exact le_rfl

/-- A transformation over one with invertible edges is invertible, for a right fibration. -/
theorem isInvertibleTransformation_of_rightFibration {K L U S N : SSet.{1}} [Quasicategory U]
    [Quasicategory S] {π : U ⟶ S} (hπ : IsRightFibration_o π) {h : K ⊗ Δ[1] ⟶ U} {g : K ⟶ L}
    {k : L ⊗ Δ[1] ⟶ N} {φ : N ⟶ S} (e : h ≫ π = g ▷ Δ[1] ≫ k ≫ φ)
    (hk : ∀ b : L _⦋0⦌, IsInvertibleEdge (Edge.mk' (k.app (op ⦋1⦌)
      ((L.σ 0 b, stdSimplex.objMk₁ 1) : (L ⊗ Δ[1] : SSet.{1}) _⦋1⦌)))) :
    IsInvertibleTransformation h := by
  refine (isInvertibleTransformation_iff_edges h).2 fun b => ?_
  let z : (K ⊗ Δ[1] : SSet.{1}) _⦋1⦌ := (K.σ 0 b, stdSimplex.objMk₁ 1)
  refine hπ.isEquivalenceEdge_of_map (Edge.mk' (h.app _ z)) ?_
  have e₁ : (g ▷ Δ[1]).app (op ⦋1⦌) z = (L.σ 0 (g.app _ b), stdSimplex.objMk₁ 1) :=
    Prod.ext (SSet.σ_naturality_apply g 0 b) rfl
  have e₂ : π.app _ (h.app _ z) = φ.app _ (k.app _ ((g ▷ Δ[1]).app (op ⦋1⦌) z)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) z
  rw [e₁] at e₂
  exact isEquivalenceEdge_of_edge_eq (e := (Edge.mk' _).map φ) e₂.symm
    ((isInvertibleEdge_iff_isEquivalenceEdge _).1 ((hk (g.app _ b)).map φ))

open LocalizationExistence CobordismGeneral.Localisation in
/-- Equivalences of maps to a quasicategory, after a map and before one, compose. -/
theorem areNaturallyEquivalent_comp_trans {A K U X : SSet.{1}} [Quasicategory U] [Quasicategory X]
    {f g : K ⟶ U} (h : AreNaturallyEquivalent f g) (k : A ⟶ K) (G : U ⟶ X) {l : A ⟶ X}
    (hl : AreNaturallyEquivalent (k ≫ g ≫ G) l) : AreNaturallyEquivalent (k ≫ f ≫ G) l := by
  rw [areNaturallyEquivalent_iff_natEquiv] at h hl ⊢
  exact natEquiv_trans (natEquiv_comp_left k (natEquiv_comp_right h G)) hl

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {M₀ : SnglrInfty}
  {g : M₀.space.carrier → ℝ}

namespace IsPreimages

/-- **The cones of two diagrams of preimages are equivalent.** -/
theorem areNaturallyEquivalent_cocone {J : Set ℝ} {T T' : nerve (Fam.{0} J) ⟶ mfldTensor B P}
    {d d' : nerve (Disc.{0} J) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}
    [IsManifoldProperty P] [Quasicategory (underlying (mfldTensor.proj B P) : SSet.{1})]
    (h : IsPreimages g T d) (h' : IsPreimages g T' d') :
    AreNaturallyEquivalent ((d ▷ Δ[1]) ≫ altSliceOver.cocone M)
      ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) := by
  obtain ⟨-, -, W, hW, hcone⟩ := h
  obtain ⟨-, -, W', hW', hcone'⟩ := h'
  obtain ⟨S, hS, hS₀, hS₁⟩ := exists_square hcone hcone' fun U x hx =>
    (hW' U x).2 ((hW U x).1 hx)
  exact ⟨S, hS₀, hS₁, isInvertibleTransformation_of_rightFibration
    (underlyingMember_isRightFibration B P) hS
    (isInvertibleEdge_coneChainSquare W W' _ _ _ fun U x hx => (hW U x).2 ((hW' U x).1 hx))⟩

variable {T T' : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d d' : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}

/-- If one diagram of preimages goes to a relative tensor product then so does every other that
goes to a pair of modules. -/
theorem isRelativeTensorProduct [IsManifoldProperty P]
    (hF : IsSymMonFunctor (mfldTensor.proj B P) q F) (h : IsPreimages g T d)
    (h' : IsPreimages g T' d') {E E' : (FactorizationHomology.IntervalOp.{0} Set.univ).1 ⟶ V}
    (hE : FactorizationHomology.IsRelativeTensorProduct q E (T ≫ F)
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F))
    (hE' : FactorizationHomology.IsModulePair q E' (T' ≫ F)) :
    FactorizationHomology.IsRelativeTensorProduct q E' (T' ≫ F)
      ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F) := by
  have : InnerFibration (mfldTensor.proj B P) := innerFibration_mfldTensor_proj B P
  have : Quasicategory (underlying (mfldTensor.proj B P) : SSet.{1}) := quasicategory_fibre _ _
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  obtain ⟨-, -, k, x, hk, hx, bar, y, hbar, heq⟩ := hE
  let G := underlyingMap F hF.1
  have hG : ∀ d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G) ≫ (underlying q).ι =
        (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F := fun d => by
    simp only [G, Category.assoc, underlyingMap_ι]
  obtain rfl : k = (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G :=
    (cancel_mono (underlying q).ι).1 (hk.trans (hG d).symm)
  refine ⟨hE', ?_, (d' ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G, G.app _ M, hG d', ?_, bar, y, hbar, ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone M)]
    exact congrArg (· ≫ F) h'.comp_forget
  · rw [ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone M), SSet.const_comp, SSet.comp_const]
  · exact areNaturallyEquivalent_comp_trans (h'.areNaturallyEquivalent_cocone h) _ G heq

end IsPreimages

end Checks.CollarAlgebra
