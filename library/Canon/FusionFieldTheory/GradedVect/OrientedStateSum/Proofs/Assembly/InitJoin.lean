/-
A step of the reversed chain cut along a slab, from the rows of its two levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleSlabs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabReading

/-!
# A reversed step from its rows

Let the long sides of the rows of the two levels of a step of the reversed chain be read as the
objects there and a cell between the rows as the step.  Let the vector of each colour with a loop
on either bridge of the slab be that of a pasting in the row of its level whose outer parts see
the shorter tuple alone and whose middle part is the loops of the slice followed by one cell; at
the cut level the loop of the upper bridge is constant.  If the readings of the loops compose as
pairs, span the cells into the cut and fix them on the circle that is filled, the step is cut
along the slab.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.isInitCut_of_rows`: **the reversed step.**
-/

open CategoryTheory Simplicial Opposite Bundle BordismB HigherBord HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open CobordismLow.DimensionTwo.DualPart
open Surface.StandardModel (radius)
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

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **A reversed step from its rows.** See the module's doc. -/
theorem isInitCut_of_rows (T : LevelChains φ φ' hΦ M)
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
    -- the reading and the two rows
    {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {μ : W _⦋0⦌ ⟶ discreteSpace S} {hM : IsMarked μ} {P : Type} [Preorder P]
    {Q₂ : FinBimodCat k (vect k) (vect k)} {pts : Option (Fin 4) → MarkedBicat hM}
    (R : HomReading pts (slabCats (regular (vect k)) Q₂)) {c₃ : pts (some 3) ⟶ pts none}
    (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
    (F₁ F₂ : SimplexFamily W P) {i₀ i₁ i₂ i₃ : P} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂)
    (h₂₃ : i₂ ≤ i₃) {t₁ t₂ : pts (some 0) ⟶ pts (some 3)} {p : pts (some 0) ⟶ pts (some 1)}
    {d₁ d₂ : pts (some 1) ⟶ pts (some 2)} {q : pts (some 2) ⟶ pts (some 3)}
    (θ₁ : (⟨F₁.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t₁.point)
    (α : (⟨F₁.edge h₀₁⟩ : HoPoint _) ≅ p.point) (β₁ : (⟨F₁.edge h₁₂⟩ : HoPoint _) ≅ d₁.point)
    (γ : (⟨F₁.edge h₂₃⟩ : HoPoint _) ≅ q.point)
    (θ₂ : (⟨F₂.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t₂.point)
    (β₂ : (⟨F₂.edge h₁₂⟩ : HoPoint _) ≅ d₂.point) (m : CellFamily hM F₁ F₂)
    [IsIso (m.at_ h₀₁)] [IsIso (m.at_ h₂₃)]
    (κ₁ : (R.hom (some 0) (some 3)).obj t₁ ≅
      (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g (j + 1)).rev)))
    (κ₂ : (R.hom (some 0) (some 3)).obj t₂ ≅
      (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g j).rev)))
    (σt : t₁ ⟶ t₂) (δ : d₁ ⟶ d₂)
    (hσ : θ₁.hom ≫ σt = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ₂.hom)
    (hδ : β₁.hom ≫ δ = m.at_ h₁₂ ≫ β₂.hom)
    (hstep : (R.hom (some 0) (some 3)).map σt ≫ κ₂.hom =
      κ₁.hom ≫ (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g j.le_succ)))
    -- the parts of the colours and their loops
    {c₀ : pts (some 0) ⟶ pts none} {b₁ : pts (some 1) ⟶ pts none}
    {b₂ : pts (some 2) ⟶ pts none}
    (u₀ : 𝟙 (regular (vect k)) ⟶ (R.hom (some 0) none).obj c₀)
    (gp : (Fin j → G) → (c₀ ⟶ p ≫ b₁)) (g₃ : (Fin j → G) → (b₂ ⟶ q ≫ c₃))
    (loop : G → G → (b₁ ⟶ b₁)) (C₂ : b₁ ⟶ d₁ ≫ b₂) (γ₀ : b₁ ⟶ d₂ ≫ b₂)
    (hcells : (R.hom (some 1) (some 2)).map δ ≠ 0 →
      (∀ s h s' h', (R.hom (some 1) none).map (loop s h) ≫
          (R.hom (some 1) none).map (loop s' h') =
        (R.hom (some 1) none).map (loop (s' * s) (h' * h))) ∧
      (∃ Γ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d₂ ≫ b₂),
        ∀ ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d₂ ≫ b₂),
          ∃ a : G → k, ψ = ∑ h, a h • ((R.hom (some 1) none).map (loop 1 h) ≫ Γ)) ∧
      ∀ s (ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d₂ ≫ b₂)),
        (R.hom (some 1) none).map (loop s 1) ≫ ψ = ψ)
    -- the vectors at the two rows, at the cut one up to one scalar
    (r : k)
    (hv₁ : ∀ z s h, ∃ v : c₀ ⟶ t₁ ≫ c₃,
      v ≫ (F₁.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ).hom =
          gp z ≫ p ◁ ((loop s h ≫ C₂) ≫ d₁ ◁ g₃ z) ∧
        T.vec Z Λ v₀ W₀ hW₀ (levelPlace g (j + 1)) (classPullback
            ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ s) (ℓ h)).comp
              (T.inHandlebody _)) ⟦W₀⟧) ≫
          (hoCat.map Z ⋙ Λ).map
            ((T.sh' (levelPlace g (j + 1))).symm ≪≫ T.sh (levelPlace g (j + 1))).inv =
          ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso u₃ t₁).hom) ≫ (ρ_ _).hom) ≫ κ₁.hom)
    (hv₂ : ∀ z h, ∃ v : c₀ ⟶ t₂ ≫ c₃,
      v ≫ (F₂.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₂ ((asIso (m.at_ h₀₁)).symm ≪≫ α) β₂
          ((asIso (m.at_ h₂₃)).symm ≪≫ γ)).hom =
          gp z ≫ p ◁ ((loop 1 h ≫ γ₀) ≫ d₂ ◁ g₃ z) ∧
        T.vec Z Λ v₀ W₀ hW₀ (levelPlace g j) (classPullback
            ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (Path.refl b₀) (ℓ h)).comp
              (T.inHandlebody _)) ⟦W₀⟧) ≫
          (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g j)).symm ≪≫ T.sh (levelPlace g j)).inv =
          r • (((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso u₃ t₂).hom) ≫ (ρ_ _).hom) ≫
            κ₂.hom)) :
    T.IsInitCut Z Λ v₀ W₀ hW₀ ℓ ha har j := by
  let F := R.hom (some 1) none
  refine ⟨Q₂, Q₂, (R.hom (some 0) (some 1)).obj p, (R.hom (some 2) (some 3)).obj q, F.obj b₁,
    (R.hom (some 2) none).obj b₂, (R.hom (some 1) (some 2)).obj d₁,
    (R.hom (some 1) (some 2)).obj d₂, (R.hom (some 1) (some 2)).map δ,
    rowSlabIso R u₃ F₁ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ κ₁,
    rowSlabIso R u₃ F₂ h₀₁ h₁₂ h₂₃ θ₂ ((asIso (m.at_ h₀₁)).symm ≪≫ α) β₂
      ((asIso (m.at_ h₂₃)).symm ≪≫ γ) κ₂,
    fun h => (Equiv.inv G).trans (Equiv.mulLeft h),
    fun z => u₀ ≫ (R.hom (some 0) none).map (gp z) ≫ (R.compIso p b₁).inv,
    fun z => ((R.hom (some 2) none).map (g₃ z) ≫ (R.legIso u₃ q).hom) ≫ (ρ_ _).hom,
    fun s h => F.map (loop s⁻¹ h⁻¹), F.map C₂ ≫ (R.compIso d₁ b₂).inv,
    r • (F.map γ₀ ≫ (R.compIso d₂ b₂).inv),
    comp_rowSlabIso_eq_whiskered R u₃ F₁ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ κ₁ m θ₂ β₂ κ₂ σt δ hσ hδ _ hstep,
    fun hδ₀ => ?_, fun z s h => ?_, fun z h => ?_⟩
  · obtain ⟨hmul, ⟨Γ, hspan⟩, hfix⟩ := hcells hδ₀
    refine ⟨fun s h s' h' => (hmul s⁻¹ h⁻¹ s'⁻¹ h'⁻¹).trans
        (congrArg₂ (fun u v => F.map (loop u v)) (mul_inv_rev s s').symm (mul_inv_rev h h').symm),
      ⟨Γ ≫ (R.compIso d₂ b₂).inv, fun ψ => ?_⟩, fun s ψ => ?_⟩
    · obtain ⟨a, ha'⟩ := hspan (ψ ≫ (R.compIso d₂ b₂).hom)
      refine ⟨fun h => a h⁻¹, (cancel_mono (R.compIso d₂ b₂).hom).1
        (ha'.trans ((Fintype.sum_equiv (Equiv.inv G) _ (fun h => a h⁻¹ •
          (F.map (loop 1⁻¹ h⁻¹) ≫ Γ)) fun h => ?_).trans ?_))⟩
      · simp [F]
      exact ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun h _ =>
        (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (a h⁻¹ • ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (Γ ≫ ·)
            (Iso.inv_hom_id _)).trans (Category.comp_id _)))))))).symm
    · exact (cancel_mono (R.compIso d₂ b₂).hom).1
        ((Category.assoc _ _ _).trans
          ((congrArg (fun u => F.map (loop s⁻¹ u) ≫ _) inv_one).trans
            (hfix s⁻¹ (ψ ≫ (R.compIso d₂ b₂).hom))))
  · obtain ⟨v, hv, hw⟩ := hv₁ z s⁻¹ h⁻¹
    have key := comp_eq_slabVector_of_reading R u₀ u₃ (F₁.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₁ α β₁ γ)
      (gp z) (loop s⁻¹ h⁻¹ ≫ C₂) (g₃ z) v hv
    have hτ : (Equiv.inv G).trans (Equiv.mulLeft h) s = (h⁻¹)⁻¹ * s⁻¹ := by simp
    rw [hτ]
    refine (congrArg (· ≫ _)
      (levelVector_eq_pairColour W₀ hW₀ e₀ ℓ hℓ ha har _ _ hj z s⁻¹ h⁻¹)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc κ₁ _)).trans (key.trans ?_)))))
    exact congrArg (slabVector _ _)
      ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  · obtain ⟨v, hv, hw⟩ := hv₂ z h⁻¹
    have key := comp_eq_slabVector_of_reading R u₀ u₃ (F₂.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ₂
      ((asIso (m.at_ h₀₁)).symm ≪≫ α) β₂ ((asIso (m.at_ h₂₃)).symm ≪≫ γ))
      (gp z) (loop 1 h⁻¹ ≫ γ₀) (g₃ z) v hv
    simp only [inv_one]
    refine (congrArg (· ≫ _) ((levelVector_eq_pairColour_diag W₀ hW₀ e₀ ℓ hℓ ha har _ _ hj z
      h⁻¹).trans (congrArg (T.vec Z Λ v₀ W₀ hW₀ _) (T.classPullback_pairColour_of_cut ha har _
        ⟨j, hj⟩ _ _ (levelPlace g j) (min_le_left j g) _)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans
        ((smul_comp_eq_slabVector _ _ r ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc κ₂ _)).trans key))).trans ?_)))
    refine congrArg (slabVector _ _) (Eq.trans ?_ (Linear.comp_smul _ _ _ _ r _).symm)
    congr 1
    exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

end FusionFieldTheory.Handles.Tower.LevelChains
