/-
Diagrams of preimages over a manifold with structures, and homotopies of their cones.
-/
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.EmbeddedDiagram
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringMaps
import Canon.Lemmas.Checks.CollarAlgebra.Members
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.SquareLift
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Diagrams of preimages over a manifold with structures

The algebra of a collar-gluing consists of the preimages of subsets of an interval under a function
on a manifold.  The diagrams of two such algebras over the manifold are joined by a homotopy of
their cones, which lies over that of the preimages.

## Main definitions and results

* `Checks.CollarAlgebra.IsPreimages`: families and objects over a manifold given by preimages.
* `Checks.CollarAlgebra.exists_square`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

/-- The disc-like subsets with their inclusions in a larger universe. -/
abbrev UpDisc (J : Set ℝ) : Type 1 :=
  ULiftHom.{1} (Disc.{0} J)

/-- Chains of subsets in the larger universe. -/
def upDiscs (J : Set ℝ) : nerve (Disc.{0} J) ⟶ nerve (UpDisc J) where
  app _ := ↾fun x => x ⋙ ULiftHom.up

/-- Chains of subsets in the smaller universe. -/
def downDiscs (J : Set ℝ) : nerve (UpDisc J) ⟶ nerve (Disc.{0} J) where
  app _ := ↾fun x => x ⋙ ULiftHom.down

section Square

variable {D : Type 1} [Category.{1} D] {X : Type 1} [Preorder X] (F G : D ⥤ X) {x : X}
  (hF : ∀ t, F.obj t ≤ x) (hG : ∀ t, G.obj t ≤ x) (hFG : ∀ t, F.obj t ≤ G.obj t)

/-- The start of the square of two diagrams below `x`. -/
theorem ι₀_coneChainSquare :
    ι₀ ≫ SSet.coneChainSquare F G hF hG hFG le_rfl = SSet.coneChain F x hF :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => SSet.chain_ext fun _ => rfl

/-- The end of the square of two diagrams below `x`. -/
theorem ι₁_coneChainSquare :
    ι₁ ≫ SSet.coneChainSquare F G hF hG hFG le_rfl = SSet.coneChain G x hG :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => SSet.chain_ext fun _ => rfl

/-- The square of two diagrams below `x` is constant at the vertex of the cones. -/
theorem ι₁_whiskerRight_coneChainSquare :
    ι₁ ▷ Δ[1] ≫ SSet.coneChainSquare F G hF hG hFG le_rfl = SSet.const (SSet.elementVertex x) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun p => SSet.chain_ext fun i => by
    show (if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then x else x) = x
    exact ite_self x

end Square

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {M₀ : SnglrInfty}
  (g : M₀.space.carrier → ℝ) {J : Set ℝ} (T : nerve (Fam.{0} J) ⟶ mfldTensor B P)
  (d d' : nerve (Disc.{0} J) ⟶ altSliceOver (SSet.yonedaEquiv.symm M))

/-- The cone to `M` of the objects `d` is that of the diagram `W` of open parts of `M₀`. -/
def IsModelled (W : UpDisc J ⥤ Model M₀) : Prop :=
  (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ underlyingMember B P =
    upDiscs J ▷ Δ[1] ≫ SSet.coneChain W (Model.self M₀) (fun t => Model.le_self (W.obj t)) ≫
      Model.chainsMap M₀

/-- The families `T` and the objects `d` over `M` are given by the preimages of subsets of `J`
under the function `g` on the singular manifold `M₀`. -/
structure IsPreimages : Prop where
  exists_isMembers : ∃ (a : MemberDiagram (Fam.index.{0} J))
    (v : nerve (Element (Fam.index.{0} J)) ⟶ mfldOn B P), a.IsMembers T v
  comp_forget : d ≫ altSliceOver.forget _ ≫ (underlying (mfldTensor.proj B P)).ι =
    nerveMap (Disc.single J) ≫ T
  exists_models : ∃ W : UpDisc J ⥤ Model M₀,
    (∀ U x, x ∈ (W.obj U).image ↔ g x ∈ (ULiftHom.objDown U).down.1) ∧ IsModelled d W

variable {d d'}

/-- The homotopy of the cones of two diagrams of open parts, the ones below the others. -/
def modelSquare {W W' : UpDisc J ⥤ Model M₀} (h : ∀ U, W.obj U ≤ W'.obj U) :
    (nerve (Disc.{0} J) ⊗ Δ[1]) ⊗ Δ[1] ⟶ snglrNerve :=
  (upDiscs J ▷ Δ[1]) ▷ Δ[1] ≫ SSet.coneChainSquare W W' (fun t => Model.le_self (W.obj t))
    (fun t => Model.le_self (W'.obj t)) h le_rfl ≫ Model.chainsMap M₀

/-- Two diagrams over `M` by open parts of `M₀`, the ones below the others, are joined by a homotopy
of their cones over that of the parts. -/
theorem exists_square [IsManifoldProperty P] {W W' : UpDisc J ⥤ Model M₀} (hW : IsModelled d W)
    (hW' : IsModelled d' W') (h : ∀ U, W.obj U ≤ W'.obj U) :
    ∃ S : (nerve (Disc.{0} J) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}),
      S ≫ underlyingMember B P = modelSquare h ∧ ι₀ ≫ S = (d ▷ Δ[1]) ≫ altSliceOver.cocone M ∧
        ι₁ ≫ S = (d' ▷ Δ[1]) ≫ altSliceOver.cocone M := by
  have hM : ∀ d : nerve (Disc.{0} J) ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M = SSet.const M := fun d => by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, SSet.comp_const]
  have h₀ : ι₀ ≫ modelSquare h = ((d ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ underlyingMember B P := by
    rw [modelSquare, ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_coneChainSquare]
    exact hW.symm.trans (Category.assoc _ _ _).symm
  have h₁ : ι₁ ≫ modelSquare h = ((d' ▷ Δ[1]) ≫ altSliceOver.cocone M) ≫ underlyingMember B P := by
    rw [modelSquare, ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_coneChainSquare]
    exact hW'.symm.trans (Category.assoc _ _ _).symm
  have h₂ : ι₁ ▷ Δ[1] ≫ modelSquare h = SSet.const ((underlyingMember B P).app _ M) := by
    have e : (ι₁ : nerve (Disc.{0} J) ⟶ _) ≫ ι₁ ▷ Δ[1] ≫ modelSquare h =
        SSet.const ((underlyingMember B P).app _ M) := by
      rw [ι₁_comp_assoc, h₁, ← Category.assoc, hM d', SSet.const_comp]
    rw [modelSquare, ← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc,
      ← Category.assoc (ι₁ ▷ Δ[1]), ι₁_whiskerRight_coneChainSquare, SSet.const_comp,
      SSet.comp_const] at e ⊢
    exact (SSet.comp_const (fst _ _) _).symm.trans ((congrArg (fst _ Δ[1] ≫ ·) e).trans
      (SSet.comp_const _ _))
  obtain ⟨S, hS, hS₀, hS₁, -⟩ := exists_cone_homotopy ((Export.isRightFibration_iff_o _).2
    (underlyingMember_isRightFibration B P)) _ h₀ h₁ (hM d) (hM d') h₂
  exact ⟨S, hS, hS₀, hS₁⟩

end Checks.CollarAlgebra
