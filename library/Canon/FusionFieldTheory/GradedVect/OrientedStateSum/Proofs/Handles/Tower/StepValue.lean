/-
The morphism of a step of a tower as a whiskered transformation of its slab.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepLongSide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepWhiskered

/-!
# The value of a step

In a step of a tower the height has no critical point outside one slab. So, after any natural map
of the bordisms, its morphism in the chain is, between empty legs, a transformation of the middle
part whiskered by the two outer parts, which lie at bimodule categories on the slices.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_stepValue`: **the value of a step.**
-/

open Bundle Module Set CategoryTheory CategoryTheory.Bicategory Opposite Simplicial HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace Surface.StandardModel TensorCat MonoidalCategory
  CartesianMonoidalCategory
open scoped ContDiff Topology Gradient CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The long face of a step has unit faces in the first direction when the first triangle has. -/
theorem hasUnitFaces_stepFace {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace (SimplexCategory.δ 2)).op).app (op ⦋0⦌) s)) :
    closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s) := by
  let ψ : (consFunctor 1).obj (⦋1⦌, bandIndex) ⟶ (consFunctor 1).obj (⦋2⦌, bandIndex) :=
    (consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 bandIndex) :
      ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋2⦌, bandIndex))
  have e : (F.obj (1 : ℕ)).map (triangleFace (SimplexCategory.δ 2)).op ≫
      (F.obj (1 : ℕ)).map (loopIndexMap 1 ψ).op = (F.obj (1 : ℕ)).map stepFace.op :=
    ((F.obj (1 : ℕ)).map_comp _ _).symm.trans (congrArg (fun φ => (F.obj (1 : ℕ)).map φ)
      ((op_comp (f := loopIndexMap 1 ψ) (g := triangleFace (SimplexCategory.δ 2))).symm.trans
        (congrArg Quiver.Hom.op
          ((loopIndexMap_comp_triangleFace_side _ _).trans partFace_eq_stepFace))))
  refine Eq.mp (congrArg _ ?_) (ht.map_loopIndexMap ψ)
  exact congrArg (fun f => f.app (op ⦋0⦌) s) e

/-- The closed cell on one interval of the last direction is the looped cell of the interval. -/
theorem ofCell_eq_loopedCell {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 bandIndex))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F bandIndex q) :
    closedCells.ofCell 2 (n := 1) F bandIndex q h = loopedCell F ⦋1⦌ q h := by
  rw [loopedCell]

/-- The leg of the empty slices of a family of spaces determines its points. -/
theorem injective_ofZero_leg {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (L : Fin 1 → SimplexCategory) :
    Function.Injective ((((curryMap (closedCells.ofZero 1 (n := 2) A)).app (op ⦋0⦌)).app
      (op L)).app (op ⦋0⦌)) :=
  injective_emptyLeg L

/-- The image of the looped cell of a step is the long side of its first cut cell. -/
theorem heq_loopedCell_longSide {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')
    {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace (SimplexCategory.δ 2)).op).app (op ⦋0⦌) s))
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F bandIndex
      (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s))
    (v z : (((onesCells 1 (n := 2) (F'.obj (0 : ℕ))).curry _⦋0⦌).obj (op bandIndex)) _⦋0⦌)
    (hy : ((closedCells 1 (n := 2) F').ends.app (op bandIndex)).app (op ⦋0⦌)
        ((((closedCells 1 (n := 2) F').curry.δ 1).app (op bandIndex)).app (op ⦋0⦌)
          (triangleCell α ht)) =
      (((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌) ⊗ₘ
        (curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op bandIndex)).app
          (op ⦋0⦌) (v, z)) :
    HEq (((closedCellsMap 2 (n := 1) α).app (op bandIndex)).app (op ⦋0⦌)
        (loopedCell F ⦋1⦌ (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s) h₂))
      (hoPullback.vertex (f := (closedCells 1 (n := 2) F').ends.app (op bandIndex))
        (g := ((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌) ⊗ₘ
          (curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op bandIndex))
        ((((closedCells 1 (n := 2) F').curry.δ 1).app (op bandIndex)).app (op ⦋0⦌)
          (triangleCell α ht)) (v, z) hy) :=
  (heq_of_eq (congrArg (fun o => ((closedCellsMap 2 (n := 1) α).app (op bandIndex)).app
    (op ⦋0⦌) o) (ofCell_eq_loopedCell _ h₂).symm)).trans
      (heq_longSide α ht h₂ (hasUnitFaces_stepFace ht) (v, z) hy)

section Abstract

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k} {W : NUpleSimplicialSpace.{0} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W) {M : FinBimodCat k C D}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {f : F ⟶ W.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F}
  (hc : c ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) (kW : ∀ K, SSet.KanComplex (W.obj K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))

include hc hΦ kW kF cF in
/-- **A cut morphism as a whiskered middle part.** For triangles cut at both ends of a slab with
outer sides joined to degenerate edges, a morphism carried to the long side of the first is read as
a middle transformation whiskered by two outer bimodule functors. -/
theorem exists_whiskered_of_cut (hf : Function.Injective ((f.app (op intervalIndex)).app (op ⦋0⦌)))
    (T₁ T₂ : ((W.curry _⦋2⦌).obj (op intervalIndex)) _⦋0⦌)
    (hT : ((W.curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌) T₁ =
      ((W.curry.δ 1).app (op intervalIndex)).app (op ⦋0⦌) T₂)
    (Γ₁ Γ₃ : Δ[1] ⟶ (W.curry _⦋1⦌).obj (op intervalIndex))
    (hΓ₁ : intervalVertex 0 ≫ Γ₁ =
      SSet.const (((W.curry.δ 2).app (op intervalIndex)).app (op ⦋0⦌) T₁))
    (hΓ₃ : intervalVertex 0 ≫ Γ₃ =
      SSet.const (((W.curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌) T₂))
    (c₁ c₃ : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (hc₁ : intervalVertex 1 ≫ Γ₁ =
      SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₁))
    (hc₃ : intervalVertex 1 ≫ Γ₃ =
      SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₃))
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op intervalIndex))
    (hρ₀ : ρ₀ ≫ f.app (op intervalIndex) =
      Γ₁ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op intervalIndex))
    (hρ₃ : ρ₃ ≫ f.app (op intervalIndex) =
      Γ₃ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op intervalIndex))
    {Z V : NUpleSimplicialSpace.{0} 1} (S : Z ⟶ V) (p : V = legsHom f f)
    (o : (Z.zeroSlice _⦋1⦌) _⦋0⦌) {x x' : Z.Obj}
    (hx : edgeSource Z.zeroSlice o = Z.objZero x) (hx' : edgeTarget Z.zeroSlice o = Z.objZero x')
    (ho : ∀ (v z : (F.obj (op bandIndex)) _⦋0⦌)
      (hy : (W.ends.app (op bandIndex)).app (op ⦋0⦌)
          (((W.curry.δ 1).app (op bandIndex)).app (op ⦋0⦌) T₁) =
        ((f ⊗ₘ f).app (op bandIndex)).app (op ⦋0⦌) (v, z)),
      HEq ((S.app (op bandIndex)).app (op ⦋0⦌) o)
        (hoPullback.vertex (f := W.ends.app (op bandIndex)) (g := (f ⊗ₘ f).app (op bandIndex))
          (((W.curry.δ 1).app (op bandIndex)).app (op ⦋0⦌) T₁) (v, z) hy)) :
    ∃ (Q₁ Q₂ : FinBimodCat k C D) (f₁ : M ⟶ Q₁) (d d' : Q₁ ⟶ Q₂) (f₂ : Q₂ ⟶ M) (θ : d ⟶ d')
      (i : (legsLabel P Φ hc hc).obj (f₁ ≫ d ≫ f₂) ≅ (hoCat.map (S ≫ eqToHom p)).obj (hoCat.mk x))
      (i' : (legsLabel P Φ hc hc).obj (f₁ ≫ d' ≫ f₂) ≅
        (hoCat.map (S ≫ eqToHom p)).obj (hoCat.mk x')),
      (legsLabel P Φ hc hc).map (f₁ ◁ θ ▷ f₂) ≫ i'.hom =
        i.hom ≫ (hoCat.map (S ≫ eqToHom p)).map (hoCat.homOfEdge o hx hx') := by
  obtain ⟨Q₁, Q₂, v, z, w₁, w₂, hX, hY, hm, hfirst, hsecond⟩ := exists_cutParts P Φ hΦ kW hf
    T₁ T₂ hT Γ₁ Γ₃ hΓ₁ hΓ₃ c₁ c₃ hc₁ hc₃ ρ₀ ρ₃ hρ₀ hρ₃
  obtain ⟨u, u', y, y', hu, hu', hy, hy', f₁, d, d', f₂, j, j', θ, i, i', -, hθ⟩ :=
    exists_stepWhiskered P Φ hc
      ((pointLegBase_proj _ _).trans (objPoint_comp_curryMap Φ (P.one Q₁)).symm)
      ((pointLegBase_proj _ _).trans (objPoint_comp_curryMap Φ (P.one Q₂)).symm) hc kW hΦ kF cF
      (fun K => kanComplex_pointLeg _ _ kW K) (fun K => isWeakEquivalence_toUnit_pointLeg _ _ kW K)
      (fun K => kanComplex_pointLeg _ _ kW K) (fun K => isWeakEquivalence_toUnit_pointLeg _ _ kW K)
      kF cF _ _ hm hfirst hsecond
  have hy : (W.ends.app (op bandIndex)).app (op ⦋0⦌)
        (((W.curry.δ 1).app (op bandIndex)).app (op ⦋0⦌) T₁) =
      ((f ⊗ₘ f).app (op bandIndex)).app (op ⦋0⦌) (v, z) := Prod.ext
    ((vertex_face (θ := SimplexCategory.δ 1) (α := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) T₁
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide)).symm.trans (congrArg Prod.fst hX :))
    ((vertex_face (θ := SimplexCategory.δ 1) (α := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) T₁
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (by decide)).symm.trans
        (congrArg (fun q => q.2.2) hX :))
  obtain ⟨ι, ι', hι⟩ := exists_iso_map_homOfEdge (S ≫ eqToHom p) (legsComposite f _ f) o hx hx' _
    hu hu' ((comp_eqToHom_app_of_heq S p (ho v z hy)).trans
      (legsComposite_vertex f _ f bandIndex T₁ v w₁ z hX hy).symm)
  refine ⟨Q₁, Q₂, f₁, d, d', f₂, θ, i ≪≫ ι.symm, i' ≪≫ ι'.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, reassoc_of% hθ, Category.assoc]
  refine congrArg (i.hom ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact hι.symm

end Abstract

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ} {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ closedCells 1 (n := 2) A')
  {M : FinBimodCat k C D}
  {c : (Functor.const _).obj Δ[0] ⟶ (onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌}
  (hc : c ≫ (curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌) =
    (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
      (curryMap Φ).app (op ⦋0⦌))
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kW : ∀ K, SSet.KanComplex ((closedCells 1 (n := 2) A').obj K))
  (kF : ∀ K, SSet.KanComplex (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj K))
  (cF : ∀ K, IsWeakEquivalence
    (toUnit (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj K)))
  (p : closedCells 2 (n := 1) A' =
    legsHom ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌))
      ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)))

include hc hΦ kW kF cF in
/-- **The value of a step.** The morphism of a step in the chain, between empty legs, is a middle
transformation whiskered by bimodule functors of its two outer parts. -/
theorem exists_stepValue (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A')
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    (hxs : Monotone ![-4, a, b, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      bandIndex ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        stepFace.op).app (op ⦋0⦌) s))
    {x x' : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x)
    (hx' : edgeTarget (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x') :
    ∃ (Q₁ Q₂ : FinBimodCat k C D) (f₁ : M ⟶ Q₁) (d d' : Q₁ ⟶ Q₂) (f₂ : Q₂ ⟶ M) (θ : d ⟶ d')
      (i : (legsLabel P Φ hc hc).obj (f₁ ≫ d ≫ f₂) ≅
        (hoCat.map (closedCellsMap 2 (n := 1) α ≫ eqToHom p)).obj (hoCat.mk x))
      (i' : (legsLabel P Φ hc hc).obj (f₁ ≫ d' ≫ f₂) ≅
        (hoCat.map (closedCellsMap 2 (n := 1) α ≫ eqToHom p)).obj (hoCat.mk x')),
      (legsLabel P Φ hc hc).map (f₁ ◁ θ ▷ f₂) ≫ i'.hom =
        i.hom ≫
          (hoCat.map (closedCellsMap 2 (n := 1) α ≫ eqToHom p)).map (loopedHom _ h₂ hx hx') := by
  obtain ⟨ht, c₁, c₃, Γ₁, Γ₃, ρ₀, ρ₃, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇⟩ :=
    exists_stepCut α hT hr hr1 hks hK hregion hends hout hxs e hsI hsG
  refine exists_whiskered_of_cut P Φ hc hΦ kW kF cF (injective_ofZero_leg bandIndex) _ _ hs₁ Γ₁
    Γ₃ hs₂ hs₃ c₁ c₃ hs₄ hs₅ ρ₀ ρ₃ hs₆ hs₇ (closedCellsMap 2 (n := 1) α) p
    (loopedCell _ ⦋1⦌ _ h₂) hx hx' ?_
  exact fun v z hy => heq_loopedCell_longSide α (ht _) h₂ v z hy

end FusionFieldTheory.Handles.Tower
