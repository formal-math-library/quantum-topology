/-
The step that cuts a meridian, from the rows of its two levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleSlabs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabReading

/-!
# A meridian cut from its rows

Let the long sides of the rows of the top level and of the level under it be read as the objects
of the reversed chain there, and a cell between the rows as its first step.  Let the vector of a
colour be that of a pasting in the top row, such that no cell goes from the end of its middle part
to the middle of the row under it followed by the same far end.  If this holds of each colour with
holonomies other than one round the meridian, the meridian is cut along the slab.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.isKillCut_of_rows`: **the cut at a meridian.**
-/

open CategoryTheory Simplicial Opposite Bundle BordismB HigherBord HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open CobordismLow.DimensionTwo.DualPart
open Surface.StandardModel (carrier radius)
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
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] {B : Type} [TopologicalSpace B]
  {k : Type} [Field k]

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **A meridian cut from its rows.** See the module's doc. -/
theorem isKillCut_of_rows (T : LevelChains φ φ' hΦ M)
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (v₀ : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {Q₂ : FinBimodCat k (vect k) (vect k)}
    -- the meridian
    (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g) (i₀ : Fin g)
    (hi : |-halfWidth g| ≤ radius g)
    -- the reading and the two rows
    {Y : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {μ : Y _⦋0⦌ ⟶ discreteSpace S} {hM : IsMarked μ} {P : Type} [Preorder P]
    {pts : Option (Fin 4) → MarkedBicat hM}
    (R : HomReading pts (slabCats (regular (vect k)) Q₂)) {c₃ : pts (some 3) ⟶ pts none}
    (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
    (F₁ F₂ : SimplexFamily Y P) {j₀ j₁ j₂ j₃ : P} (h₀₁ : j₀ ≤ j₁) (h₁₂ : j₁ ≤ j₂)
    (h₂₃ : j₂ ≤ j₃) {t₁ t₂ : pts (some 0) ⟶ pts (some 3)} {p : pts (some 0) ⟶ pts (some 1)}
    {d₁ d₂ : pts (some 1) ⟶ pts (some 2)} {q : pts (some 2) ⟶ pts (some 3)}
    (θ₁ : (⟨F₁.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t₁.point)
    (α : (⟨F₁.edge h₀₁⟩ : HoPoint _) ≅ p.point) (β₁ : (⟨F₁.edge h₁₂⟩ : HoPoint _) ≅ d₁.point)
    (γ : (⟨F₁.edge h₂₃⟩ : HoPoint _) ≅ q.point)
    (θ₂ : (⟨F₂.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t₂.point)
    (β₂ : (⟨F₂.edge h₁₂⟩ : HoPoint _) ≅ d₂.point) (m : CellFamily hM F₁ F₂)
    [IsIso (m.at_ h₀₁)] [IsIso (m.at_ h₂₃)]
    (κ₁ : (R.hom (some 0) (some 3)).obj t₁ ≅
      (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelPlace g g).succ.rev)))
    (κ₂ : (R.hom (some 0) (some 3)).obj t₂ ≅
      (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g (g - 1)).rev)))
    (σt : t₁ ⟶ t₂) (δ : d₁ ⟶ d₂)
    (hσ : θ₁.hom ≫ σt = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ₂.hom)
    (hδ : β₁.hom ≫ δ = m.at_ h₁₂ ≫ β₂.hom)
    (hstep : (R.hom (some 0) (some 3)).map σt ≫ κ₂.hom =
      κ₁.hom ≫ (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))))
    -- the colours that do not contract the meridian
    (hcolour : ∀ f : C(carrier g, B), (∀ e, W₀.holonomy e (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Handles.meridian i₀ hi).map f.continuous))) ≠ 1) →
      ∃ (c₀ : pts (some 0) ⟶ pts none)
        (b₁ : pts (some 1) ⟶ pts none) (b₂ : pts (some 2) ⟶ pts none)
        (u₀ : 𝟙 (regular (vect k)) ⟶ (R.hom (some 0) none).obj c₀) (gp : c₀ ⟶ p ≫ b₁)
        (C : b₁ ⟶ d₁ ≫ b₂) (g₃ : b₂ ⟶ q ≫ c₃) (v : c₀ ⟶ t₁ ≫ c₃),
        (∀ ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d₂ ≫ b₂), ψ = 0) ∧
        v ≫ (F₁.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ).hom = gp ≫ p ◁ (C ≫ d₁ ◁ g₃) ∧
        T.vec Z Λ v₀ W₀ hW₀ (levelPlace g g) (classPullback
            (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
          (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv =
          ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso u₃ t₁).hom) ≫ (ρ_ _).hom) ≫ κ₁.hom) :
    T.IsKillCut Z Λ v₀ W₀ hW₀ σ₀ i₀ hi := by
  refine ⟨Q₂, (R.hom (some 0) (some 1)).obj p, (R.hom (some 1) (some 2)).obj d₁,
    (R.hom (some 1) (some 2)).obj d₂, (R.hom (some 2) (some 3)).obj q,
    (R.hom (some 1) (some 2)).map δ,
    rowSlabIso R u₃ F₁ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ κ₁,
    rowSlabIso R u₃ F₂ h₀₁ h₁₂ h₂₃ θ₂ ((asIso (m.at_ h₀₁)).symm ≪≫ α) β₂
      ((asIso (m.at_ h₂₃)).symm ≪≫ γ) κ₂,
    comp_rowSlabIso_eq_whiskered R u₃ F₁ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ κ₁ m θ₂ β₂ κ₂ σt δ hσ hδ _ hstep,
    fun f hf => ?_⟩
  obtain ⟨c₀, b₁, b₂, u₀, gp, C, g₃, v, hzero, hv, hw⟩ := hcolour f hf
  refine ⟨(R.hom (some 1) none).obj b₁, (R.hom (some 2) none).obj b₂,
    u₀ ≫ (R.hom (some 0) none).map gp ≫ (R.compIso p b₁).inv,
    ((R.hom (some 2) none).map g₃ ≫ (R.legIso u₃ q).hom) ≫ (ρ_ _).hom,
    (R.hom (some 1) none).map C ≫ (R.compIso d₁ b₂).inv,
    fun ψ => (cancel_mono (R.compIso d₂ b₂).hom).1
      ((hzero (ψ ≫ (R.compIso d₂ b₂).hom)).trans Limits.zero_comp.symm), ?_⟩
  exact (congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc κ₁ _)).trans
      (comp_eq_slabVector_of_reading R u₀ u₃ (F₁.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ) gp C g₃ v hv)))

end FusionFieldTheory.Handles.Tower.LevelChains
