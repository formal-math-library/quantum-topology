/-
A cut surface brought to the row of a step: its pasting and its vector there.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepVectors

/-!
# Cut surfaces at the row of a step

Let a cell be brought by a cell of its long side to a row, let it paste there from three parts,
and let cells move that row, carried to the hub, to a row of a step.  Then the moved parts paste
to a cell at the row of the step, and this cell is read as the vector of the given one.  A part
after an endomorphism moves to the moved part after the image of the endomorphism.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.movedPart_comp`: moved parts after endomorphisms.
* `FusionFieldTheory.Handles.Tower.StepRows.exists_rowVector`: **the pasting and the vector.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open scoped CategoryTheory.Bicategory

universe w v v₁

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] (G : SimplexFamily W P)
  {a b o : MarkedBicat h} {p q : P}

/-- **A moved part after an endomorphism** of its first edge is the moved part after the image of
the endomorphism. -/
theorem movedPart_comp {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {a' b' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (ho : F.pseudofunctor.obj o = o') {x : a ⟶ o} {y : b ⟶ o}
    {x' : a' ⟶ o'} {y' : b' ⟶ o'} (hx : x'.edge = (F.arr x).edge)
    (hy : y'.edge = (F.arr y).edge) {f : a ⟶ b} {f' : a' ⟶ b'} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) (w : x ⟶ x)
    (z : x ⟶ f ≫ y) :
    G.movedPart F m ha hb ho hx hy hpq α α' (w ≫ z) =
      (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge F ha ho x).symm)) ≫
          (homMap F ha ho).map w ≫
        eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge F ha ho x).symm)).symm) ≫
          G.movedPart F m ha hb ho hx hy hpq α α' z := by
  simp only [movedPart_eq F ha hb ho G m hx hy hpq α α', Functor.map_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R₀ : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a' b' : hoCat (legsHom l l)} {f : a' ⟶ b'}
  (r : StepRows hX hu R₀ f) {o : MarkedBicat (isMarked_cells hX)}
  {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v₁} k} {b Q₂ : FinBimodCat k C D}
  (R : HomReading (r.pts o) (slabCats b Q₂))
  (Λ' : hoCat (legsHom l l) ⥤ (b ⟶ b))
  (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked σ} (M : MarkMap h (isMarked_cells hX)) {a₀ a₁ a₂ a₃ e : MarkedBicat h}
  (h₀ : M.pseudofunctor.obj a₀ = r.pts o (some 0)) (h₁ : M.pseudofunctor.obj a₁ = r.pts o (some 1))
  (h₂ : M.pseudofunctor.obj a₂ = r.pts o (some 2)) (h₃ : M.pseudofunctor.obj a₃ = r.pts o (some 3))
  (he : M.pseudofunctor.obj e = r.pts o none)

/-- **The pasting and the vector of a cut surface at the row of a step.** See the module's
doc. -/
theorem exists_rowVector {P : Type} [Preorder P] (G : SimplexFamily W P) {p₀ p₁ p₂ p₃ : P}
    {G' : SimplexFamily (pinned (X.cells 1)) P}
    (m : CellFamily (isMarked_cells hX) (G.image M.space) G')
    (h₀₁ : p₀ ≤ p₁) (h₁₂ : p₁ ≤ p₂) (h₂₃ : p₂ ≤ p₃) {t t₀ : a₀ ⟶ a₃} {f₁ : a₀ ⟶ a₁}
    {g₁ : a₁ ⟶ a₂} {k₁ : a₂ ⟶ a₃}
    (θ : (⟨G.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge h₀₁⟩ : HoPoint _) ≅ f₁.point) (β : (⟨G.edge h₁₂⟩ : HoPoint _) ≅ g₁.point)
    (γ : (⟨G.edge h₂₃⟩ : HoPoint _) ≅ k₁.point) {t' : pt hX u ⟶ pt hX u}
    {f' : r.pts o (some 0) ⟶ r.pts o (some 1)} {g' : r.pts o (some 1) ⟶ r.pts o (some 2)}
    {k' : r.pts o (some 2) ⟶ r.pts o (some 3)}
    (θ' : (⟨G'.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ :
      HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge h₀₁⟩ : HoPoint _) ≅ f'.point) (β' : (⟨G'.edge h₁₂⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge h₂₃⟩ : HoPoint _) ≅ k'.point)
    {c₃ : a₃ ⟶ e} {x : a₀ ⟶ e} {b₁ : a₁ ⟶ e} {b₂ : a₂ ⟶ e}
    {c₃' : r.pts o (some 3) ⟶ r.pts o none} {x' : r.pts o (some 0) ⟶ r.pts o none}
    {b₁' : r.pts o (some 1) ⟶ r.pts o none} {b₂' : r.pts o (some 2) ⟶ r.pts o none}
    (hc₃ : c₃'.edge = (M.arr c₃).edge) (hx : x'.edge = (M.arr x).edge)
    (hb₁ : b₁'.edge = (M.arr b₁).edge) (hb₂ : b₂'.edge = (M.arr b₂).edge)
    -- the cell, brought to the row, and its parts there
    (z : x ⟶ t₀ ≫ c₃) (φ : t₀ ⟶ t) (gp : x ⟶ f₁ ≫ b₁) (γc : b₁ ⟶ g₁ ≫ b₂) (g₃ : b₂ ⟶ k₁ ≫ c₃)
    (hz : (z ≫ φ ▷ c₃) ≫ (G.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ α β γ).hom =
      gp ≫ f₁ ◁ (γc ≫ g₁ ◁ g₃))
    -- the readings
    (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b) (u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x')
    {z' : hoCat (legsHom l l)} (κ : (legsLoops hX hu).obj t' ≅ z')
    (s : (legsLoops hX hu).obj ((homMap M h₀ h₃).obj t) ⟶ z')
    (key : s = (legsLoops hX hu).map
      (movedLong M h₀ h₃ G m (h₀₁.trans (h₁₂.trans h₂₃)) θ θ') ≫ κ.hom)
    {y : b ⟶ b} (εz : Λ'.obj z' ≅ y) :
    ∃ v : x' ⟶ t' ≫ c₃',
      v ≫ (G'.cutEndIso c₃' h₀₁ h₁₂ h₂₃ θ' α' β' γ').hom =
          G.movedPart M m h₀ h₁ he hx hb₁ h₀₁ α α' gp ≫
            f' ◁ (G.movedPart M m h₁ h₂ he hb₁ hb₂ h₁₂ β β' γc ≫
              g' ◁ G.movedPart M m h₂ h₃ he hb₂ hc₃ h₂₃ γ γ' g₃) ∧
        (u₀ ≫ (R.hom (some 0) none).map
            (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M h₀ he x).symm)))) ≫
          (homMap M h₀ he ⋙ R.hom (some 0) none).map z ≫
            (mappedRead M R h₀ h₃ he hc₃ u₃).app t₀ ≫
              (R.hom (some 0) (some 3)).map ((homMap M h₀ h₃).map φ) ≫
                ω.hom.app ((homMap M h₀ h₃).obj t) ≫ Λ'.map s ≫ εz.hom =
          ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso (y := some 0) u₃ t').hom) ≫ (ρ_ _).hom) ≫
            (ω.app t' ≪≫ Λ'.mapIso κ ≪≫ εz).hom := by
  refine ⟨G.movedPart M m h₀ h₃ he hx hc₃ (h₀₁.trans (h₁₂.trans h₂₃)) θ θ' (z ≫ φ ▷ c₃),
    G.paste_movedPart M m h₀ h₁ h₂ h₃ he h₀₁ h₁₂ h₂₃ θ α β γ θ' α' β' γ' hc₃ hx hb₁ hb₂
      (z ≫ φ ▷ c₃) gp γc g₃ hz, ?_⟩
  have hk : (legsLoops hX hu).map ((homMap M h₀ h₃).map (𝟙 t)) ≫ s =
      (legsLoops hX hu).map (movedLong M h₀ h₃ G m (h₀₁.trans (h₁₂.trans h₂₃)) θ θ') ≫ κ.hom := by
    refine Eq.trans (congrArg (· ≫ s) ((congrArg (legsLoops hX hu).map
      ((homMap M h₀ h₃).map_id t)).trans ((legsLoops hX hu).map_id _))) ?_
    exact (Category.id_comp s).trans key
  refine Eq.trans ?_ (r.read_movedPart_eq R Λ' ω M h₀ h₃ he hc₃ u₃ G m hx _ θ θ' (z ≫ φ ▷ c₃) u₀
    (𝟙 t) κ s hk εz).symm
  have hn := (mappedRead M R h₀ h₃ he hc₃ u₃).naturality φ
  refine congrArg (fun η => (u₀ ≫ _) ≫ η) ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((homMap M h₀ he ⋙ R.hom (some 0) none).map z ≫ ·) ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    (Category.assoc _ _ _))).symm
  exact congrArg (fun η => _ ≫ _ ≫ η) (Category.id_comp _).symm

end FusionFieldTheory.Handles.Tower.StepRows
