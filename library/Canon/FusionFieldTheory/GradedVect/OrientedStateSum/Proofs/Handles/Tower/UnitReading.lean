/-
The vectors at a row of a step from one vector at a first side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.RowReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors

/-!
# Vectors from one vector

Long sides with the last edge are read as the long sides alone by an isomorphism, natural in the
side.  So one vector at a first side determines a vector at the first edge in every reading of a
row, and with it the vectors of all cells which are that first cell followed by a cell of long
sides; these vectors do not see the reading.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.isIso_mappedRead_app`: **the reading is an
  isomorphism.**
* `FusionFieldTheory.Handles.Tower.StepRows.exists_unitVector`: **the vectors from one vector.**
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
  {h' : IsMarked σ'} (F : MarkMap h h') {a d o : MarkedBicat h}

/-- The image of a composite with a last edge is isomorphic to the composite of the images. -/
theorem isIso_homMapComp {a' d' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hd : F.pseudofunctor.obj d = d') (ho : F.pseudofunctor.obj o = o') {c₃ : d ⟶ o}
    {c₃' : d' ⟶ o'} (hc₃ : c₃'.edge = (F.arr c₃).edge) (t : a ⟶ d) :
    IsIso (homMapComp F ha hd ho hc₃ t) := by
  subst ha hd ho
  obtain rfl : c₃' = F.pseudofunctor.map c₃ := MarkedArr.ext' hc₃
  exact Iso.isIso_hom (F.pseudofunctor.mapComp t c₃)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v₁} k} {b Q : FinBimodCat k C D}
  {M : Option (Fin 4) → MarkedBicat h'} (R : Handles.HomReading M (Handles.slabCats b Q))
  (ha : F.pseudofunctor.obj a = M (some 0)) (hd : F.pseudofunctor.obj d = M (some 3))
  (ho : F.pseudofunctor.obj o = M none) {c₃ : d ⟶ o} {c₃' : M (some 3) ⟶ M none}
  (hc₃ : c₃'.edge = (F.arr c₃).edge) (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b)

/-- **Long sides with the last edge are read as the long sides by an isomorphism.** -/
theorem isIso_mappedRead_app (t : a ⟶ d) :
    IsIso ((mappedRead F R ha hd ho hc₃ u₃).app t) := by
  have := isIso_homMapComp F ha hd ho hc₃ t
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ this)
    (Iso.isIso_hom _))
    (Iso.isIso_hom _)

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

/-- A morphism back along isomorphisms and out again along a natural square. -/
theorem comp_inv_comp {𝒞 : Type*} [Category 𝒞] {one X' B P₁ P₀ Pt E₁ E₀ Et O₁ Ot Y : 𝒞}
    (w : one ⟶ O₁) (oi : O₁ ⟶ E₁) (oh : E₁ ⟶ O₁) (ho : oi ≫ oh = 𝟙 O₁) (ν : P₁ ≅ E₁)
    (ii : P₁ ⟶ B) (ih : B ⟶ P₁) (hi : ii ≫ ih = 𝟙 P₁) (e' : B ⟶ X') (e : X' ⟶ B)
    (he : e' ≫ e = 𝟙 B) (zz : B ⟶ P₀) (φP : P₀ ⟶ Pt) (ηP : P₁ ⟶ Pt)
    (hz : zz ≫ φP = ih ≫ ηP) (ν₀ : P₀ ⟶ E₀) (νt : Pt ⟶ Et) (φE : E₀ ⟶ Et)
    (hφ : φP ≫ νt = ν₀ ≫ φE) (ηE : E₁ ⟶ Et) (hη : ηP ≫ νt = ν.hom ≫ ηE) (oht : Et ⟶ Ot)
    (ηO : O₁ ⟶ Ot) (hω : ηE ≫ oht = oh ≫ ηO) (g : Ot ⟶ Y) :
    ((w ≫ oi ≫ ν.inv ≫ ii ≫ e') ≫ e) ≫ zz ≫ ν₀ ≫ φE ≫ oht ≫ g = w ≫ ηO ≫ g := by
  simp only [Category.assoc, reassoc_of% he, ← reassoc_of% hφ, reassoc_of% hz, reassoc_of% hi,
    reassoc_of% hη, reassoc_of% hω, Iso.inv_hom_id_assoc, reassoc_of% ho]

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
  {h : IsMarked σ} (M : MarkMap h (isMarked_cells hX)) {a d e : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = r.pts o (some 0)) (hd : M.pseudofunctor.obj d = r.pts o (some 3))
  (he : M.pseudofunctor.obj e = r.pts o none) {c₃ : d ⟶ e}
  {c₃' : r.pts o (some 3) ⟶ r.pts o none} (hc₃ : c₃'.edge = (M.arr c₃).edge)
  (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b)

/-- **The vectors from one vector at a first side.** See the module's doc. -/
theorem exists_unitVector {x : a ⟶ e} {x' : r.pts o (some 0) ⟶ r.pts o none}
    (hx : x'.edge = (M.arr x).edge) {t₁ : a ⟶ d} (i : x ≅ t₁ ≫ c₃)
    (w : 𝟙 b ⟶ Λ'.obj ((legsLoops hX hu).obj ((homMap M ha hd).obj t₁))) :
    ∃ u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x',
      ∀ {t₀ t : a ⟶ d} (z : x ⟶ t₀ ≫ c₃) (φ : t₀ ⟶ t) (η : t₁ ⟶ t),
        z ≫ φ ▷ c₃ = i.hom ≫ η ▷ c₃ →
        ∀ {z' : hoCat (legsHom l l)}
          (s : (legsLoops hX hu).obj ((homMap M ha hd).obj t) ⟶ z') {y : b ⟶ b}
          (εz : Λ'.obj z' ≅ y),
          (u₀ ≫ (R.hom (some 0) none).map
              (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M ha he x).symm)))) ≫
            (homMap M ha he ⋙ R.hom (some 0) none).map z ≫
              (mappedRead M R ha hd he hc₃ u₃).app t₀ ≫
                (R.hom (some 0) (some 3)).map ((homMap M ha hd).map φ) ≫
                  ω.hom.app ((homMap M ha hd).obj t) ≫ Λ'.map s ≫ εz.hom =
            w ≫ Λ'.map ((legsLoops hX hu).map ((homMap M ha hd).map η)) ≫ Λ'.map s ≫ εz.hom := by
  let ν := @asIso _ _ _ _ _ (isIso_mappedRead_app M R ha hd he hc₃ u₃ t₁)
  refine ⟨w ≫ ω.inv.app ((homMap M ha hd).obj t₁) ≫ ν.inv ≫
    (homMap M ha he ⋙ R.hom (some 0) none).map i.inv ≫ (R.hom (some 0) none).map
      (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M ha he x).symm)).symm), ?_⟩
  intro t₀ t z φ η hz z' s y εz
  have hn : ∀ {p q : a ⟶ d} (ψ : p ⟶ q),
      (homMap M ha he ⋙ R.hom (some 0) none).map (ψ ▷ c₃) ≫
          (mappedRead M R ha hd he hc₃ u₃).app q =
        (mappedRead M R ha hd he hc₃ u₃).app p ≫
          (R.hom (some 0) (some 3)).map ((homMap M ha hd).map ψ) := fun ψ =>
    (mappedRead M R ha hd he hc₃ u₃).naturality ψ
  have hω := ω.hom.naturality ((homMap M ha hd).map η)
  refine comp_inv_comp w _ _ (ω.inv_hom_id_app _) ν _
    ((homMap M ha he ⋙ R.hom (some 0) none).map i.hom) ?_ _ _ ?_ _
    ((homMap M ha he ⋙ R.hom (some 0) none).map (φ ▷ c₃))
    ((homMap M ha he ⋙ R.hom (some 0) none).map (η ▷ c₃)) ?_ _ _ _ (hn φ) _ (hn η) _ _ hω _
  · exact ((homMap M ha he ⋙ R.hom (some 0) none).map_comp _ _).symm.trans
      ((congrArg _ i.inv_hom_id).trans ((homMap M ha he ⋙ R.hom (some 0) none).map_id _))
  · exact ((R.hom (some 0) none).map_comp _ _).symm.trans
      ((congrArg _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
        ((R.hom (some 0) none).map_id _))
  · exact ((homMap M ha he ⋙ R.hom (some 0) none).map_comp _ _).symm.trans
      ((congrArg _ hz).trans ((homMap M ha he ⋙ R.hom (some 0) none).map_comp _ _))

end FusionFieldTheory.Handles.Tower.StepRows
