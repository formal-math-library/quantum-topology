/-
A step of the reversed chain cut along a slab, from the pins of its row in a model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.RowReading

/-!
# A reversed step from the pins of its row

Let the row of a step of the reversed chain be pinned in a model, and let its long side in the
loops go to the step of the chain.  Then a reading at the objects of the rows which factors on
the loops at the object through the reading in the loops needs only the vectors of the colours
and the cells of the slab to cut the step along the slab.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.isInitCut_of_stepRows`: **the reversed step.**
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

set_option maxHeartbeats 400000 in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **A reversed step from the pins of its row.** See the module's doc. -/
theorem isInitCut_of_stepRows (T : LevelChains φ φ' hΦ M)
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
    (hk : (⟨j, hj⟩ : Fin g).succ.succ.rev ≤ (⟨j, hj⟩ : Fin g).castSucc.succ.rev)
    (r : StepRows hX hu R₀ ((hoCat.map S).map (T.a' _ _ hk)))
    {o : MarkedBicat (isMarked_cells hX)} {Q₂ : FinBimodCat k (vect k) (vect k)}
    (R : HomReading (r.pts o) (slabCats (regular (vect k)) Q₂))
    (Λ' : hoCat (legsHom l l) ⥤ (regular (vect k) ⟶ regular (vect k)))
    (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
    (εZ : hoCat.map S ⋙ Λ' ≅ hoCat.map Z ⋙ Λ)
    {c₃ : r.pts o (some 3) ⟶ r.pts o none}
    (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
    -- the parts of the colours and their loops
    {c₀ : r.pts o (some 0) ⟶ r.pts o none} {b₁ : r.pts o (some 1) ⟶ r.pts o none}
    {b₂ : r.pts o (some 2) ⟶ r.pts o none}
    (u₀ : 𝟙 (regular (vect k)) ⟶ (R.hom (some 0) none).obj c₀)
    (gp : (Fin j → G) → (c₀ ⟶ r.first o ≫ b₁)) (g₃ : (Fin j → G) → (b₂ ⟶ r.last o ≫ c₃))
    (loop : G → G → (b₁ ⟶ b₁)) (C₂ : b₁ ⟶ r.middle o 0 ≫ b₂) (γ₀ : b₁ ⟶ r.middle o 1 ≫ b₂)
    (hcells : (R.hom (some 1) (some 2)).map (r.middleCell o) ≠ 0 →
      (∀ s h s' h', (R.hom (some 1) none).map (loop s h) ≫
          (R.hom (some 1) none).map (loop s' h') =
        (R.hom (some 1) none).map (loop (s' * s) (h' * h))) ∧
      (∃ Γ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 1 ≫ b₂),
        ∀ ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 1 ≫ b₂),
          ∃ a : G → k, ψ = ∑ h, a h • ((R.hom (some 1) none).map (loop 1 h) ≫ Γ)) ∧
      ∀ s (ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 1 ≫ b₂)),
        (R.hom (some 1) none).map (loop s 1) ≫ ψ = ψ)
    -- the vectors at the two rows, at the cut one up to one scalar
    (μ : k)
    (hv : ∀ (e₁ : (⟨j, hj⟩ : Fin g).succ.succ.rev = (levelIndex g (j + 1)).rev)
      (e₂ : (⟨j, hj⟩ : Fin g).castSucc.succ.rev = (levelIndex g j).rev),
      let κ₁ : (R.hom (some 0) (some 3)).obj r.t₁ ≅
          (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g (j + 1)).rev)) :=
        ω.app r.t₁ ≪≫ Λ'.mapIso r.κ₁ ≪≫ εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) e₁)
      let κ₂ : (R.hom (some 0) (some 3)).obj r.t₂ ≅
          (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g j).rev)) :=
        ω.app r.t₂ ≪≫ Λ'.mapIso r.κ₂ ≪≫ εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) e₂)
      haveI := r.isIso_first
      haveI := r.isIso_last
      (∀ z s h, ∃ v : c₀ ⟶ r.t₁ ≫ c₃,
        v ≫ ((ofPoint (edgeSource (pinned (X₁.cells 1) _⦋3⦌)
              (HigherCat.Bridge.pinPoint r.Q))).cutEndIso c₃ (by decide : (0 : Fin 4) ≤ 1)
              (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) r.θ₁ (f := r.first o)
              (g := r.middle o 0) (k := r.last o) (Iso.refl _) (Iso.refl _) (Iso.refl _)).hom =
            gp z ≫ r.first o ◁ ((loop s h ≫ C₂) ≫ r.middle o 0 ◁ g₃ z) ∧
          T.vec Z Λ v₀ W₀ hW₀ (levelPlace g (j + 1)) (classPullback
              ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ s) (ℓ h)).comp
                (T.inHandlebody _)) ⟦W₀⟧) ≫
            (hoCat.map Z ⋙ Λ).map
              ((T.sh' (levelPlace g (j + 1))).symm ≪≫ T.sh (levelPlace g (j + 1))).inv =
            ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso (y := some 0) u₃ r.t₁).hom) ≫
              (ρ_ _).hom) ≫
              κ₁.hom) ∧
      ∀ z h, ∃ v : c₀ ⟶ r.t₂ ≫ c₃,
        v ≫ ((ofPoint (edgeTarget (pinned (X₁.cells 1) _⦋3⦌)
              (HigherCat.Bridge.pinPoint r.Q))).cutEndIso c₃ _ (by decide : (1 : Fin 4) ≤ 2) _ r.θ₂
              (f := r.first o)
              (g := r.middle o 1) (k := r.last o)
              ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl _)
              (Iso.refl _)
              ((asIso ((rowCells hX r.Q).at_ _)).symm ≪≫ Iso.refl _)).hom =
            gp z ≫ r.first o ◁ ((loop 1 h ≫ γ₀) ≫ r.middle o 1 ◁ g₃ z) ∧
          T.vec Z Λ v₀ W₀ hW₀ (levelPlace g j) (classPullback
              ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (Path.refl b₀) (ℓ h)).comp
                (T.inHandlebody _)) ⟦W₀⟧) ≫
            (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g j)).symm ≪≫ T.sh (levelPlace g j)).inv =
            μ • (((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso (y := some 0) u₃ r.t₂).hom) ≫
              (ρ_ _).hom) ≫ κ₂.hom)) :
    T.IsInitCut Z Λ v₀ W₀ hW₀ ℓ ha har j := by
  have hi := r.isIso_first
  have hl := r.isIso_last
  have e₁ : (⟨j, hj⟩ : Fin g).succ.succ.rev = (levelIndex g (j + 1)).rev :=
    congrArg Fin.rev (Fin.ext (by simp [levelIndex, min_eq_left (Nat.succ_le_of_lt hj)]))
  have e₂ : (⟨j, hj⟩ : Fin g).castSucc.succ.rev = (levelIndex g j).rev :=
    congrArg Fin.rev (Fin.ext (by simp [levelIndex, min_eq_left hj.le]))
  have key : ∀ {x x' : Fin (g + 2)} (h₁ : x = (levelIndex g (j + 1)).rev)
      (h₂ : x' = (levelIndex g j).rev) (hxx : x ≤ x'),
      (hoCat.map S ⋙ Λ').map (T.a' _ _ hxx) ≫ (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) h₂)).hom =
        (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) h₁)).hom ≫
          (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g j.le_succ)) := by
    rintro _ _ rfl rfl hxx
    simp only [Iso.trans_hom, Iso.app_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    exact εZ.hom.naturality _
  have hstep := r.comp_reading Λ' ω _ _ (key e₁ e₂ hk)
  obtain ⟨hv₁, hv₂⟩ := hv e₁ e₂
  exact T.isInitCut_of_rows (P := Fin 4) Z Λ v₀ W₀ hW₀ e₀ ℓ hℓ ha har hj R u₃
    (ofPoint (edgeSource (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q)))
    (ofPoint (edgeTarget (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q)))
    _ _ _ r.θ₁ (p := r.first o) (d₁ := r.middle o 0) (q := r.last o) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) r.θ₂ (d₂ := r.middle o 1) (Iso.refl _) (rowCells hX r.Q) _ _ r.σt
    (r.middleCell o) r.square ((Category.id_comp _).trans (Category.comp_id _).symm) hstep u₀ gp
    g₃ loop C₂ γ₀ hcells μ hv₁ hv₂

end FusionFieldTheory.Handles.Tower.LevelChains
