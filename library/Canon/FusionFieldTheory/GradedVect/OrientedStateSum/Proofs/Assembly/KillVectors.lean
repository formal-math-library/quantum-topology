/-
The step that cuts a meridian, from surfaces moved to the row of the top level.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.KillRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.RowReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LoopedVectors

/-!
# A meridian cut from moved parts

Let the surface of each colour with holonomies other than one round the meridian be cut into
three parts and be moved to the top row of the last step, its vector one first vector moved by
the long sides in the loops.  When no cell goes from the end of its middle part to the middle of
the row below followed by the far end, the meridian is cut along the slab.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.isKillCut_of_movedParts`: **the cut at a meridian.**
-/

open CategoryTheory Simplicial Opposite Bundle BordismB HigherBord HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open CobordismLow.DimensionTwo.DualPart
open Surface.StandardModel (carrier radius)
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
  {σ : Equiv.Perm (Fin g)} {M : SlabMargins σ lam c η}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] {B : Type}
  [TopologicalSpace B] {k : Type} [Field k]

set_option maxHeartbeats 1000000 in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **A meridian cut from moved parts of surfaces.** See the module's doc. -/
theorem isKillCut_of_movedParts (T : LevelChains φ φ' hΦ M)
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
    -- the pins of the row in the model
    {X₁ : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X₁}
    {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X₁.curry _⦋0⦌}
    {cl : (Functor.const _).obj Δ[0] ⟶ F} {u : X₁.Obj}
    {hu : cl ≫ l = X₁.objPoint u ≫ (curryMap (𝟙 X₁)).app (op ⦋0⦌)}
    {S : closedCells 2 (n := 1) (oriented E') ⟶ legsHom l l}
    {R₀ : ((X₁.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {last : Fin g}
    (hlast : (last : ℕ) + 1 = g) (hk : last.succ.succ.rev ≤ last.castSucc.succ.rev)
    (r : StepRows hX hu R₀ ((hoCat.map S).map (T.a' _ _ hk)))
    {o : MarkedBicat (isMarked_cells hX)}
    (R : HomReading (r.pts o) (slabCats (regular (vect k)) Q₂))
    (Λ' : hoCat (legsHom l l) ⥤ (regular (vect k) ⟶ regular (vect k)))
    (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
    (εZ : hoCat.map S ⋙ Λ' ≅ hoCat.map Z ⋙ Λ)
    {c₃ : r.pts o (some 3) ⟶ r.pts o none}
    (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
    -- the marks of the surfaces, carried to the top row
    {W : SimplicialObject (SimplicialObject SSet.{0})} {W' : Type}
    {σW : W _⦋0⦌ ⟶ HigherCat.Bridge.discreteSpace W'} {hW : IsMarked σW}
    (Φ' : MarkMap hW (isMarked_cells hX)) {a₁ a₂ a₃ a₄ e : MarkedBicat hW}
    (q₀ : Φ'.pseudofunctor.obj a₁ = r.pts o (some 0))
    (q₁ : Φ'.pseudofunctor.obj a₂ = r.pts o (some 1))
    (q₂ : Φ'.pseudofunctor.obj a₃ = r.pts o (some 2))
    (q₃ : Φ'.pseudofunctor.obj a₄ = r.pts o (some 3)) (qe : Φ'.pseudofunctor.obj e = r.pts o none)
    {x : a₁ ⟶ e} {y₃ : a₄ ⟶ e} {x' : r.pts o (some 0) ⟶ r.pts o none}
    (hx : x'.edge = (Φ'.arr x).edge) (hc₃ : c₃.edge = (Φ'.arr y₃).edge)
    -- one first vector
    {t₀ : a₁ ⟶ a₄} (i : x ≅ t₀ ≫ y₃)
    (w : 𝟙 (regular (vect k)) ⟶ Λ'.obj ((legsLoops hX hu).obj ((homMap Φ' q₀ q₃).obj t₀)))
    -- the row of the surfaces and the cells to the top row
    {G₁ : SimplexFamily W (Fin 4)}
    (m₁ : CellFamily (isMarked_cells hX) (G₁.image Φ'.space)
      (ofPoint (edgeSource (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q))))
    {T₁ : a₁ ⟶ a₄} {f₁ : a₁ ⟶ a₂} {d₁ : a₂ ⟶ a₃} {k₁ : a₃ ⟶ a₄}
    (θ₁ : (⟨G₁.edge (Fin.le_last (0 : Fin 4))⟩ : HoPoint (hW.isPinned.segal 1)) ≅ T₁.point)
    (α₁ : (⟨G₁.edge (Fin.zero_le (1 : Fin 4))⟩ : HoPoint _) ≅ f₁.point)
    (β₁ : (⟨G₁.edge (by decide : (1 : Fin 4) ≤ 2)⟩ : HoPoint _) ≅ d₁.point)
    (γ₁ : (⟨G₁.edge (Fin.le_last (2 : Fin 4))⟩ : HoPoint _) ≅ k₁.point)
    -- the surfaces of the colours, with their cells at the end and their vectors
    (hcolour : ∀ f : C(carrier g, B), (∀ e₀, W₀.holonomy e₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Handles.meridian i₀ hi).map f.continuous))) ≠ 1) →
      ∃ (y₁ : a₂ ⟶ e) (y₂ : a₃ ⟶ e) (η : t₀ ⟶ T₁) (p : x ⟶ f₁ ≫ y₁) (mid : y₁ ⟶ d₁ ≫ y₂)
        (g₁ : y₂ ⟶ k₁ ≫ y₃) (b₁ : r.pts o (some 1) ⟶ r.pts o none)
        (b₂ : r.pts o (some 2) ⟶ r.pts o none),
        b₁.edge = (Φ'.arr y₁).edge ∧ b₂.edge = (Φ'.arr y₂).edge ∧
        (∀ ψ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (r.middle o 1 ≫ b₂),
          ψ = 0) ∧
        (i.hom ≫ η ▷ y₃) ≫
            (G₁.cutEndIso y₃ (Fin.zero_le (1 : Fin 4)) (by decide : (1 : Fin 4) ≤ 2)
              (Fin.le_last (2 : Fin 4)) θ₁ α₁ β₁ γ₁).hom =
          p ≫ f₁ ◁ (mid ≫ d₁ ◁ g₁) ∧
        ∀ e₁ : last.succ.succ.rev = (levelPlace g g).succ.rev,
          T.vec Z Λ v₀ W₀ hW₀ (levelPlace g g) (classPullback
              (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
            (hoCat.map Z ⋙ Λ).map
              ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv =
          w ≫ Λ'.map ((legsLoops hX hu).map ((homMap Φ' q₀ q₃).map η ≫
              movedLong Φ' q₀ q₃ G₁ m₁ (Fin.le_last (0 : Fin 4)) θ₁ r.θ₁) ≫ r.κ₁.hom) ≫
            (εZ.app _ ≪≫
              eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) e₁)).hom) :
    T.IsKillCut Z Λ v₀ W₀ hW₀ σ₀ i₀ hi := by
  have hfirst := r.isIso_first
  have hfinal := r.isIso_last
  have e₁ : last.succ.succ.rev = (levelPlace g g).succ.rev :=
    congrArg Fin.rev (Fin.ext (by simp [levelPlace]; omega))
  have e₂ : last.castSucc.succ.rev = (levelIndex g (g - 1)).rev :=
    congrArg Fin.rev (Fin.ext (by simp [levelIndex]; omega))
  have key : ∀ {x x' : Fin (g + 2)} (h₁ : x = (levelPlace g g).succ.rev)
      (h₂ : x' = (levelIndex g (g - 1)).rev) (hxx : x ≤ x'),
      (hoCat.map S ⋙ Λ').map (T.a' _ _ hxx) ≫ (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) h₂)).hom =
        (εZ.app _ ≪≫
          eqToIso (congrArg (fun x => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y x))) h₁)).hom ≫
          (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))) := by
    rintro _ _ rfl rfl hxx
    simp only [Iso.trans_hom, Iso.app_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    exact εZ.hom.naturality _
  have hstep := r.comp_reading Λ' ω _ _ (key e₁ e₂ hk)
  obtain ⟨u₀, hu₀⟩ := r.exists_unitVector R Λ' ω Φ' q₀ q₃ qe hc₃ u₃ hx i w
  refine T.isKillCut_of_rows (P := Fin 4) Z Λ v₀ W₀ hW₀ σ₀ i₀ hi R u₃
    (ofPoint (edgeSource (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q)))
    (ofPoint (edgeTarget (pinned (X₁.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint r.Q)))
    _ _ _ r.θ₁ (p := r.first o) (d₁ := r.middle o 0) (q := r.last o) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) r.θ₂ (d₂ := r.middle o 1) (Iso.refl _) (rowCells hX r.Q) _ _ r.σt
    (r.middleCell o) r.square ((Category.id_comp _).trans (Category.comp_id _).symm) hstep
    fun f hf => ?_
  obtain ⟨y₁, y₂, η, p, mid, g₁, b₁, b₂, hb₁, hb₂, hzero, hz, hvec⟩ :=
    hcolour f hf
  have hz' : (i.hom ≫ η ▷ y₃) ≫
      (G₁.cutEndIso y₃ (Fin.zero_le (1 : Fin 4)) (by decide : (1 : Fin 4) ≤ 2)
        (Fin.le_last (2 : Fin 4)) θ₁ α₁ β₁ γ₁).hom = p ≫ f₁ ◁ ((𝟙 y₁ ≫ mid) ≫ d₁ ◁ g₁) := by
    rw [Category.id_comp]; exact hz
  obtain ⟨v, hv, hread⟩ := r.exists_loopedVector R Λ' ω Φ' q₀ q₁ q₂ q₃ qe G₁ m₁ _ _ _ θ₁ α₁ β₁
    γ₁ r.θ₁ (Iso.refl (r.first o).point) (Iso.refl (r.middle o 0).point)
    (Iso.refl (r.last o).point) hc₃ hx hb₁ hb₂ i w u₃ u₀ hu₀ η p (𝟙 y₁) mid g₁ hz' r.κ₁ _ _
    (hvec e₁)
  refine ⟨x', b₁, b₂, u₀,
    G₁.movedPart Φ' m₁ q₀ q₁ qe hx hb₁ (Fin.zero_le (1 : Fin 4)) α₁ (Iso.refl _) p,
    G₁.movedPart Φ' m₁ q₁ q₂ qe hb₁ hb₂ (by decide : (1 : Fin 4) ≤ 2) β₁ (Iso.refl _) mid,
    G₁.movedPart Φ' m₁ q₂ q₃ qe hb₂ hc₃ (Fin.le_last (2 : Fin 4)) γ₁ (Iso.refl _) g₁,
    v, hzero, ?_, hread⟩
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl] at hv
  exact hv

end FusionFieldTheory.Handles.Tower.LevelChains
