/-
A step of the chain of the height cut along a slab, from surfaces moved to the two rows of the step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SnocRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CentralSlide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LoopedVectors

/-!
# A step from moved parts

Let the surfaces of the colours be cut into three parts, the middle ones loops of the middle edge
followed by one part, and be moved to the two rows of a step.  When the outer moved parts of the
two rows differ by endomorphisms of the identities at their vertices, the same for all colours,
and the vectors at the levels are one first vector moved by the long sides in the loops, only the
cells of the slab are left to cut the step along the slab.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.isSnocCut_of_movedParts`: **the step.**
-/

open CategoryTheory Simplicial Opposite Bundle BordismB HigherBord HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open CobordismLow.DimensionTwo.DualPart
open Surface.StandardModel (radius)
open FusionFieldTheory.Dualizable (pt isMarked_cells objMark)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo SimplexFamily Stabilise

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {M : SlabMargins (Equiv.refl (Fin g)) lam c η}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] [Fintype G] {B : Type}
  [TopologicalSpace B] {k : Type} [Field k]

set_option maxHeartbeats 800000 in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **A step from moved parts of surfaces.** See the module's doc. -/
theorem isSnocCut_of_movedParts (T : LevelChains φ φ' hΦ M)
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (v₀ : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (e₀ : W₀.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ u, W₀.holonomy e₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ u))) = u)
    {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g) {j : ℕ} (hj : j < g)
    -- the pins of the row in the model
    {X₁ : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X₁}
    {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X₁.curry _⦋0⦌}
    {cl : (Functor.const _).obj Δ[0] ⟶ F} {u : X₁.Obj}
    {hu : cl ≫ l = X₁.objPoint u ≫ (curryMap (𝟙 X₁)).app (op ⦋0⦌)}
    {S : closedCells 2 (n := 1) (oriented E') ⟶ legsHom l l}
    {R₀ : ((X₁.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌}
    (hk : (⟨j, hj⟩ : Fin g).castSucc.succ ≤ (⟨j, hj⟩ : Fin g).succ.succ)
    (r : StepRows hX hu R₀ ((hoCat.map S).map (T.a _ _ hk)))
    {o : MarkedBicat (isMarked_cells hX)} {Q₂ : FinBimodCat k (vect k) (vect k)}
    (R : HomReading (r.pts o) (slabCats (regular (vect k)) Q₂))
    (Λ' : hoCat (legsHom l l) ⥤ (regular (vect k) ⟶ regular (vect k)))
    (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
    (εZ : hoCat.map S ⋙ Λ' ≅ hoCat.map Z ⋙ Λ)
    {c₃ : r.pts o (some 3) ⟶ r.pts o none}
    (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
    -- the marks of the surfaces, carried to the rows
    {W : SimplicialObject (SimplicialObject SSet.{0})} {W' : Type}
    {σW : W _⦋0⦌ ⟶ HigherCat.Bridge.discreteSpace W'} {hW : IsMarked σW}
    (Φ' : MarkMap hW (isMarked_cells hX)) {a₁ a₂ a₃ a₄ e : MarkedBicat hW}
    (q₀ : Φ'.pseudofunctor.obj a₁ = r.pts o (some 0))
    (q₁ : Φ'.pseudofunctor.obj a₂ = r.pts o (some 1))
    (q₂ : Φ'.pseudofunctor.obj a₃ = r.pts o (some 2))
    (q₃ : Φ'.pseudofunctor.obj a₄ = r.pts o (some 3)) (qe : Φ'.pseudofunctor.obj e = r.pts o none)
    {x : a₁ ⟶ e} {y₁ : a₂ ⟶ e} {y₂ : a₃ ⟶ e} {y₃ : a₄ ⟶ e}
    {x' : r.pts o (some 0) ⟶ r.pts o none} {b₁ : r.pts o (some 1) ⟶ r.pts o none}
    {b₂ : r.pts o (some 2) ⟶ r.pts o none} (hx : x'.edge = (Φ'.arr x).edge)
    (hb₁ : b₁.edge = (Φ'.arr y₁).edge) (hb₂ : b₂.edge = (Φ'.arr y₂).edge)
    (hc₃ : c₃.edge = (Φ'.arr y₃).edge)
    -- one first vector
    {t₀ : a₁ ⟶ a₄} (i : x ≅ t₀ ≫ y₃)
    (w : 𝟙 (regular (vect k)) ⟶ Λ'.obj ((legsLoops hX hu).obj ((homMap Φ' q₀ q₃).obj t₀)))
    -- the rows of the surfaces and the cells to the rows of the step
    {G₁ G₂ : SimplexFamily W (Fin 4)}
    (m₁ : CellFamily (isMarked_cells hX) (G₁.image Φ'.space)
      (ofPoint (edgeSource (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q))))
    (m₂ : CellFamily (isMarked_cells hX) (G₂.image Φ'.space)
      (ofPoint (edgeTarget (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q))))
    {T₁ T₂ : a₁ ⟶ a₄} {f₁ f₂ : a₁ ⟶ a₂} {d₁ d₂ : a₂ ⟶ a₃} {k₁ k₂ : a₃ ⟶ a₄}
    (θ₁ : (⟨G₁.edge (Fin.le_last (0 : Fin 4))⟩ : HoPoint (hW.isPinned.segal 1)) ≅ T₁.point)
    (α₁ : (⟨G₁.edge (Fin.zero_le (1 : Fin 4))⟩ : HoPoint _) ≅ f₁.point)
    (β₁ : (⟨G₁.edge (by decide : (1 : Fin 4) ≤ 2)⟩ : HoPoint _) ≅ d₁.point)
    (γ₁ : (⟨G₁.edge (Fin.le_last (2 : Fin 4))⟩ : HoPoint _) ≅ k₁.point)
    (θ₂ : (⟨G₂.edge (Fin.le_last (0 : Fin 4))⟩ : HoPoint (hW.isPinned.segal 1)) ≅ T₂.point)
    (α₂ : (⟨G₂.edge (Fin.zero_le (1 : Fin 4))⟩ : HoPoint _) ≅ f₂.point)
    (β₂ : (⟨G₂.edge (by decide : (1 : Fin 4) ≤ 2)⟩ : HoPoint _) ≅ d₂.point)
    (γ₂ : (⟨G₂.edge (Fin.le_last (2 : Fin 4))⟩ : HoPoint _) ≅ k₂.point)
    -- the parts of the colours and their loops
    (η₁ : (Fin j → G) → (t₀ ⟶ T₁)) (η₂ : (Fin j → G) → G → G → (t₀ ⟶ T₂))
    (p₁ : (Fin j → G) → (x ⟶ f₁ ≫ y₁)) (p₂ : (Fin j → G) → (x ⟶ f₂ ≫ y₁))
    (ls : G → G → (y₁ ⟶ y₁)) (mid₁ : y₁ ⟶ d₁ ≫ y₂) (mid₂ : y₁ ⟶ d₂ ≫ y₂)
    (g₁ : (Fin j → G) → (y₂ ⟶ k₁ ≫ y₃)) (g₂ : (Fin j → G) → (y₂ ⟶ k₂ ≫ y₃))
    (hz₁ : ∀ z, (i.hom ≫ η₁ z ▷ y₃) ≫
        (G₁.cutEndIso y₃ (Fin.zero_le (1 : Fin 4)) (by decide : (1 : Fin 4) ≤ 2)
          (Fin.le_last (2 : Fin 4)) θ₁ α₁ β₁ γ₁).hom =
      p₁ z ≫ f₁ ◁ ((ls 1 1 ≫ mid₁) ≫ d₁ ◁ g₁ z))
    (hz₂ : ∀ z s h, (i.hom ≫ η₂ z s h ▷ y₃) ≫
        (G₂.cutEndIso y₃ (Fin.zero_le (1 : Fin 4)) (by decide : (1 : Fin 4) ≤ 2)
          (Fin.le_last (2 : Fin 4)) θ₂ α₂ β₂ γ₂).hom =
      p₂ z ≫ f₂ ◁ ((ls s h ≫ mid₂) ≫ d₂ ◁ g₂ z))
    (hp : ∃ la om, ∀ z,
      haveI := r.isIso_first
      G₁.movedPart Φ' m₁ q₀ q₁ qe hx hb₁ (Fin.zero_le (1 : Fin 4)) α₁
          (Iso.refl (r.first o).point) (p₁ z) =
        G₂.movedPart Φ' m₂ q₀ q₁ qe hx hb₁ (f' := r.first o) _ α₂
            ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.first o).point) (p₂ z) ≫
          (slideLeft la (r.first o) ≫ slideRight (r.first o) om) ▷ b₁)
    (hg : ∃ la' mu, ∀ z,
      haveI := r.isIso_last
      G₁.movedPart Φ' m₁ q₂ q₃ qe hb₂ hc₃ (Fin.le_last (2 : Fin 4)) γ₁
          (Iso.refl (r.last o).point) (g₁ z) =
        G₂.movedPart Φ' m₂ q₂ q₃ qe hb₂ hc₃ (f' := r.last o) _ γ₂
            ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.last o).point) (g₂ z) ≫
          (slideLeft la' (r.last o) ≫ slideRight (r.last o) mu) ▷ c₃)
    (hcells :
      let loop : G → G → (b₁ ⟶ b₁) := fun s h =>
        eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge Φ' q₁ qe y₁).symm)) ≫
          (homMap Φ' q₁ qe).map (ls s h) ≫
          eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge Φ' q₁ qe y₁).symm)).symm
      let C₂ : b₁ ⟶ r.middle o 1 ≫ b₂ :=
        G₂.movedPart Φ' m₂ q₁ q₂ qe hb₁ hb₂ (by decide : (1 : Fin 4) ≤ 2) β₂
          (Iso.refl (r.middle o 1).point) mid₂
      (R.hom (some 1) (some 2)).map (r.middleCell o) ≠ 0 →
      (∀ s h s' h', (R.hom (some 1) none).map (loop s h) ≫
          (R.hom (some 1) none).map (loop s' h') =
        (R.hom (some 1) none).map (loop (s' * s) (h' * h))) ∧
      (∀ ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 1 ≫ b₂),
        ∃ a : G → G → k, ψ = ∑ s, ∑ h, a s h •
          ((R.hom (some 1) none).map (loop s h) ≫ (R.hom (some 1) none).map C₂)) ∧
      ∀ s (ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 0 ≫ b₂)),
        (R.hom (some 1) none).map (loop s 1) ≫ ψ = ψ)
    -- the vectors at the two levels
    (hvec₁ : ∀ (e₁ : (⟨j, hj⟩ : Fin g).castSucc.succ = levelIndex g j) z,
      T.vec Z Λ v₀ W₀ hW₀ (levelPlace g j) (classPullback
          ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (Path.refl b₀) (ℓ 1)).comp
            (T.inHandlebody _)) ⟦W₀⟧) =
      w ≫ Λ'.map ((legsLoops hX hu).map ((homMap Φ' q₀ q₃).map (η₁ z) ≫
          movedLong Φ' q₀ q₃ G₁ m₁ (Fin.le_last (0 : Fin 4)) θ₁ r.θ₁) ≫ r.κ₁.hom) ≫
        (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x x))) e₁)).hom)
    (hvec₂ : ∀ (e₂ : (⟨j, hj⟩ : Fin g).succ.succ = levelIndex g (j + 1)) z s h,
      T.vec Z Λ v₀ W₀ hW₀ (levelPlace g (j + 1)) (classPullback
          ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ s) (ℓ h)).comp
            (T.inHandlebody _)) ⟦W₀⟧) =
      w ≫ Λ'.map ((legsLoops hX hu).map ((homMap Φ' q₀ q₃).map (η₂ z s h) ≫
          movedLong Φ' q₀ q₃ G₂ m₂ (Fin.le_last (0 : Fin 4)) θ₂ r.θ₂) ≫ r.κ₂.hom) ≫
        (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x x))) e₂)).hom) :
    T.IsSnocCut Z Λ v₀ W₀ hW₀ ℓ ha har j := by
  have hi := r.isIso_first
  have hl := r.isIso_last
  obtain ⟨u₀, hu₀⟩ := r.exists_unitVector R Λ' ω Φ' q₀ q₃ qe hc₃ u₃ hx i w
  obtain ⟨la, om, hp⟩ := hp
  obtain ⟨la', mu, hg⟩ := hg
  obtain ⟨mid, hmid⟩ := exists_slide_paste om la'
    (G₁.movedPart Φ' m₁ q₁ q₂ qe hb₁ hb₂ (by decide : (1 : Fin 4) ≤ 2) β₁
      (Iso.refl (r.middle o 0).point) mid₁)
  obtain ⟨μ, hμ⟩ := exists_reading_slide_eq_smul R la mu
  refine T.isSnocCut_of_stepRows Z Λ v₀ W₀ hW₀ e₀ ℓ hℓ ha har hj hk r R Λ' ω εZ u₃ u₀
    (fun z => G₂.movedPart Φ' m₂ q₀ q₁ qe hx hb₁ (f' := r.first o) (Fin.zero_le (1 : Fin 4)) α₂
      ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.first o).point) (p₂ z))
    (fun z => G₂.movedPart Φ' m₂ q₂ q₃ qe hb₂ hc₃ (f' := r.last o) (Fin.le_last (2 : Fin 4)) γ₂
      ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.last o).point) (g₂ z))
    (fun s h => eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge Φ' q₁ qe y₁).symm)) ≫
      (homMap Φ' q₁ qe).map (ls s h) ≫
      eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge Φ' q₁ qe y₁).symm)).symm)
    (G₂.movedPart Φ' m₂ q₁ q₂ qe hb₁ hb₂ (by decide : (1 : Fin 4) ≤ 2) β₂
      (Iso.refl (r.middle o 1).point) mid₂)
    mid hcells μ fun e₁ e₂ => ⟨fun z => ?_, fun z s h => ?_⟩
  · obtain ⟨v, hv, hvec⟩ := r.exists_loopedVector R Λ' ω Φ' q₀ q₁ q₂ q₃ qe G₁ m₁ _ _ _ θ₁ α₁ β₁
      γ₁ r.θ₁
      (Iso.refl (r.first o).point) (Iso.refl (r.middle o 0).point) (Iso.refl (r.last o).point)
      hc₃ hx hb₁ hb₂ i w u₃ u₀ hu₀ (η₁ z) (p₁ z)
      (ls 1 1) mid₁ (g₁ z) (hz₁ z) r.κ₁ _ _ (hvec₁ e₁ z)
    rw [hp z, hg z] at hv
    obtain ⟨v₁, hv₁, hv₂⟩ := hmid _ la mu _ _ _ v hv
    refine ⟨v₁, hv₁, hvec.trans ?_⟩
    rw [hv₂]
    exact (congrArg (· ≫ _) (hμ u₃ u₀ v₁)).trans (Linear.smul_comp _ _ _ _ _ _)
  · obtain ⟨v, hv, hvec⟩ := r.exists_loopedVector R Λ' ω Φ' q₀ q₁ q₂ q₃ qe G₂ m₂ _ _ _ θ₂ α₂ β₂
      γ₂ r.θ₂ ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.first o).point)
      (Iso.refl (r.middle o 1).point)
      ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl (r.last o).point) hc₃ hx hb₁ hb₂ i w
      u₃ u₀ hu₀ (η₂ z s h) (p₂ z) (ls s h) mid₂ (g₂ z) (hz₂ z s h) r.κ₂
      _ _ (hvec₂ e₂ z s h)
    exact ⟨v, hv, hvec⟩

end FusionFieldTheory.Handles.Tower.LevelChains
