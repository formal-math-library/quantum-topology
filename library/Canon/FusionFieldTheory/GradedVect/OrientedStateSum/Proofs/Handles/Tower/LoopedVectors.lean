/-
The vector and the parts of a surface with a loop on its middle part at a row of a step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedPastings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UnitReading

/-!
# Looped surfaces at the rows of a step

Let the cell of a surface, which is one first cell followed by a cell of long sides, be cut into
three parts, the middle one an endomorphism of the middle edge followed by a part without loops.
Moved to a row of a step it is cut into the moved parts, the endomorphism now the image of the
loop, and its vector in every reading is that of the first cell moved by the two cells of long
sides in the loops.  A moved part sees only the part and the cell which moves its edge.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.movedPart_congr`: **what a moved part sees.**
* `FusionFieldTheory.Handles.Tower.StepRows.exists_loopedVector`: **the parts and the vector.**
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
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] {G G₂ : SimplexFamily W P}
  {a b o : MarkedBicat h} {p q p₂ q₂ : P}

/-- **A moved part sees only the part and the cell which moves its edge.** -/
theorem movedPart_congr {G' G₂' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    (m₂ : CellFamily h' (G₂.image F.space) G₂')
    {a' b' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (ho : F.pseudofunctor.obj o = o') {x : a ⟶ o} {y : b ⟶ o}
    {x' : a' ⟶ o'} {y' : b' ⟶ o'} (hx : x'.edge = (F.arr x).edge)
    (hy : y'.edge = (F.arr y).edge) {f f₂ : a ⟶ b} {f' : a' ⟶ b'} (hpq : p ≤ q) (hpq₂ : p₂ ≤ q₂)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    (α₂ : (⟨G₂.edge hpq₂⟩ : HoPoint (h.isPinned.segal 1)) ≅ f₂.point)
    (α₂' : (⟨G₂'.edge hpq₂⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    (z : x ⟶ f ≫ y) (z₂ : x ⟶ f₂ ≫ y) (e : f = f₂)
    (hz : z ≫ eqToHom (congrArg (· ≫ y) e) = z₂)
    (hm : movedLong F ha hb G m hpq α α' =
      eqToHom (congrArg (homMap F ha hb).obj e) ≫ movedLong F ha hb G₂ m₂ hpq₂ α₂ α₂') :
    G.movedPart F m ha hb ho hx hy hpq α α' z =
      G₂.movedPart F m₂ ha hb ho hx hy hpq₂ α₂ α₂' z₂ := by
  subst e hz
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hm ⊢
  rw [movedPart_eq, movedPart_eq, hm]

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R₀ : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a' b' : hoCat (legsHom l l)} {f : a' ⟶ b'}
  (r : StepRows hX hu R₀ f) {o : MarkedBicat (isMarked_cells hX)}
  {k : Type w} [Field k] {C E : FinTensorCat.{w, v, v₁} k} {b Q₂ : FinBimodCat k C E}
  (R : HomReading (r.pts o) (slabCats b Q₂))
  (Λ' : hoCat (legsHom l l) ⥤ (b ⟶ b))
  (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked σ} (M : MarkMap h (isMarked_cells hX)) {a₀ a₁ a₂ a₃ e : MarkedBicat h}
  (h₀ : M.pseudofunctor.obj a₀ = r.pts o (some 0)) (h₁ : M.pseudofunctor.obj a₁ = r.pts o (some 1))
  (h₂ : M.pseudofunctor.obj a₂ = r.pts o (some 2)) (h₃ : M.pseudofunctor.obj a₃ = r.pts o (some 3))
  (he : M.pseudofunctor.obj e = r.pts o none)

/-- **The parts and the vector of a looped surface at a row of a step.** See the module's doc. -/
theorem exists_loopedVector {P : Type} [Preorder P] (G : SimplexFamily W P) {p₀ p₁ p₂ p₃ : P}
    {G' : SimplexFamily (pinned (X.cells 1)) P}
    (m : CellFamily (isMarked_cells hX) (G.image M.space) G')
    (h₀₁ : p₀ ≤ p₁) (h₁₂ : p₁ ≤ p₂) (h₂₃ : p₂ ≤ p₃) {t t₁ : a₀ ⟶ a₃} {f₁ : a₀ ⟶ a₁}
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
    -- one first cell and the vectors it gives
    (i : x ≅ t₁ ≫ c₃) (w : 𝟙 b ⟶ Λ'.obj ((legsLoops hX hu).obj ((homMap M h₀ h₃).obj t₁)))
    (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b) (u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x')
    (hu₀ : ∀ {t₀ t : a₀ ⟶ a₃} (z : x ⟶ t₀ ≫ c₃) (φ : t₀ ⟶ t) (η : t₁ ⟶ t),
      z ≫ φ ▷ c₃ = i.hom ≫ η ▷ c₃ →
      ∀ {z' : hoCat (legsHom l l)}
        (s : (legsLoops hX hu).obj ((homMap M h₀ h₃).obj t) ⟶ z') {y : b ⟶ b}
        (εz : Λ'.obj z' ≅ y),
        (u₀ ≫ (R.hom (some 0) none).map
            (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M h₀ he x).symm)))) ≫
          (homMap M h₀ he ⋙ R.hom (some 0) none).map z ≫
            (mappedRead M R h₀ h₃ he hc₃ u₃).app t₀ ≫
              (R.hom (some 0) (some 3)).map ((homMap M h₀ h₃).map φ) ≫
                ω.hom.app ((homMap M h₀ h₃).obj t) ≫ Λ'.map s ≫ εz.hom =
          w ≫ Λ'.map ((legsLoops hX hu).map ((homMap M h₀ h₃).map η)) ≫ Λ'.map s ≫ εz.hom)
    -- the surface
    (η : t₁ ⟶ t) (gp : x ⟶ f₁ ≫ b₁) (L : b₁ ⟶ b₁) (γc : b₁ ⟶ g₁ ≫ b₂) (g₃ : b₂ ⟶ k₁ ≫ c₃)
    (hz : (i.hom ≫ η ▷ c₃) ≫ (G.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ α β γ).hom =
      gp ≫ f₁ ◁ ((L ≫ γc) ≫ g₁ ◁ g₃))
    {z' : hoCat (legsHom l l)} (κ : (legsLoops hX hu).obj t' ≅ z') {y : b ⟶ b}
    (εz : Λ'.obj z' ≅ y) (vec : 𝟙 b ⟶ y)
    (hvec : vec = w ≫ Λ'.map ((legsLoops hX hu).map ((homMap M h₀ h₃).map η ≫
      movedLong M h₀ h₃ G m (h₀₁.trans (h₁₂.trans h₂₃)) θ θ') ≫ κ.hom) ≫ εz.hom) :
    ∃ v : x' ⟶ t' ≫ c₃',
      v ≫ (G'.cutEndIso c₃' h₀₁ h₁₂ h₂₃ θ' α' β' γ').hom =
          G.movedPart M m h₀ h₁ he hx hb₁ h₀₁ α α' gp ≫
            f' ◁ (((eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge M h₁ he b₁).symm)) ≫
                  (homMap M h₁ he).map L ≫
                eqToHom (MarkedArr.ext' (hb₁.trans (homMap_obj_edge M h₁ he b₁).symm)).symm) ≫
                G.movedPart M m h₁ h₂ he hb₁ hb₂ h₁₂ β β' γc) ≫
              g' ◁ G.movedPart M m h₂ h₃ he hb₂ hc₃ h₂₃ γ γ' g₃) ∧
        vec = ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso (y := some 0) u₃ t').hom) ≫
          (ρ_ _).hom) ≫ (ω.app t' ≪≫ Λ'.mapIso κ ≪≫ εz).hom := by
  obtain ⟨v, hv, hread⟩ := r.exists_rowVector R Λ' ω M h₀ h₁ h₂ h₃ he G m h₀₁ h₁₂ h₂₃ θ α β γ
    θ' α' β' γ' hc₃ hx hb₁ hb₂ (i.hom ≫ η ▷ c₃) (𝟙 t) gp (L ≫ γc) g₃
    ((congrArg (· ≫ _) ((congrArg (_ ≫ ·) (id_whiskerRight t c₃)).trans (Category.comp_id _))).trans
      hz) u₃ u₀ κ _ rfl εz
  have hm := G.movedPart_comp M m h₁ h₂ he hb₁ hb₂ h₁₂ β β' L γc
  rw [hm] at hv
  refine ⟨v, hv, ?_⟩
  refine (hvec.trans ?_).trans ((hu₀ (i.hom ≫ η ▷ c₃) (𝟙 t) η
    ((congrArg (_ ≫ ·) (id_whiskerRight t c₃)).trans (Category.comp_id _)) _ εz).symm.trans hread)
  refine congrArg (w ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ εz.hom) (Eq.trans (congrArg Λ'.map ?_) (Λ'.map_comp _ _))
  exact (congrArg (· ≫ κ.hom) ((legsLoops hX hu).map_comp _ _)).trans (Category.assoc _ _ _)

end FusionFieldTheory.Handles.Tower.StepRows
