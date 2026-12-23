import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.Lemmas.CobordismLow.DimensionTwo.BendInverse
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# The adjoints of a coevaluation are bent by equivalences

When every morphism of a symmetric monoidal complete 2-fold Segal space is adjointable, a right
adjoint of a coevaluation `c` is an evaluation twisted by an invertible endomorphism, the inverse
Serre automorphism: both are given as morphisms along which bending is an equivalence.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_leftAdjoint`: adjointable pinned edges are right
  adjoints.
* `CobordismLow.DimensionTwo.DualPart.exists_isInvertible_iso_bendOut`: a right adjoint of a
  coevaluation is an evaluation bent by an invertible endomorphism.
-/

universe u

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {c d : B} {f : c ⟶ d} {g g' : d ⟶ c}

/-- An adjunction `f ⊣ g` carried along an isomorphism `e : g ≅ g'` of its right adjoint: the unit
is followed by `e`, the counit is preceded by the inverse of `e`. -/
def Adjunction.ofIsoRight (adj : f ⊣ g) (e : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ e.hom
  counit := e.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ (e.hom ≫ e.inv) ▷ f ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by
        rw [adj.left_triangle]
        bicategory
  right_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ (g' ◁ f ◁ e.hom ≫ e.inv ▷ (f ≫ g')) ⊗≫
            adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ e.inv ▷ (f ≫ g)) ⊗≫
            ((g ≫ f) ◁ e.hom ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ e.inv ▷ 𝟙 c ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 d ◁ e.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
        dsimp only [rightZigzag]
        bicategory
      _ = (ρ_ g').hom ≫ (e.inv ≫ e.hom) ≫ (λ_ g').inv := by
        rw [adj.right_triangle]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.Bicategory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

section Left

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- A pinned edge over an adjointable morphism has a left adjoint in the homotopy bicategory. -/
theorem exists_leftAdjoint (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    (hadj : IsAdjointable Y (mapPoint (pinnedι Y) c.edge)) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g c) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨z, hz, hzc, -⟩ := hadj.exists_left
  obtain ⟨ω, α, β, _, _, η, ε, -, hω, hd⟩ :=
    exists_pinned_adjunction hrows hcols hc₂ hz c.edge hzc.symm
  obtain ⟨a', b', f, g, -, hg, ⟨adj⟩⟩ := exists_adjunction (h := h) hd
  have e : SSet.π₀.mk g.edge = SSet.π₀.mk c.edge := by rw [hg]; exact hω
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : b' = a := g.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : a' = b := g.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point g ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨f, ⟨adj.ofIsoRight (isoOfCell i)⟩⟩

end Left

section End

open Bicategory InducedBicategory

variable {B : Type*} [Bicategory B] {x : B}
  {f g : Pseudofunctor.EndBicat.pt x ⟶ Pseudofunctor.EndBicat.pt x}

/-- An adjunction between endomorphisms is one in the bicategory of endomorphisms. -/
def endAdjunction (adj : f.hom ⊣ g.hom) : f ⊣ g where
  unit := ⟨adj.unit⟩
  counit := ⟨adj.counit⟩
  left_triangle := hom₂_ext adj.left_triangle
  right_triangle := hom₂_ext adj.right_triangle

end End

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- **The Serre automorphism is invertible.**  When all morphisms are adjointable, a right
adjoint of a morphism `c` into a pair along which bending is an equivalence is a morphism `ev₀`
out of it along which bending out is one, bent by an invertible endomorphism. -/
theorem exists_isInvertible_iso_bendOut
    (hadj : ∀ e : levelPoint ((C.obj (1 : ℕ)).cells 1) 1,
      IsAdjointable ((C.obj (1 : ℕ)).cells 1) e)
    {w : LabelBicat hC ((2 : ℕ) : SegalGamma)} {o : LabelBicat hC oneLabel}
    (c : o ⟶ (tensorWith hC w).obj (Pseudofunctor.EndBicat.pt _))
    (ev₀ : (tensorWith hC w).obj (Pseudofunctor.EndBicat.pt _) ⟶ o)
    [(Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) c).IsEquivalence]
    [(Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) ev₀).IsEquivalence]
    {g : (tensorWith hC w).obj (Pseudofunctor.EndBicat.pt _) ⟶ o}
    (adj : Bicategory.Adjunction c g) :
    ∃ v, IsInvertible v.hom ∧ Nonempty (g ≅ (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _)
      (tensorWith hC w) ev₀).obj v) := by
  have hr := isSegalSpace_cells_row hC (1 : ℕ)
  have hcl := isSegalSpace_cells_column hC (1 : ℕ)
  have hc₂ := isCompleteSegalSpace_cells_row hC (1 : ℕ) (op ⦋2⦌)
  obtain ⟨k, ⟨adjk⟩⟩ := exists_leftAdjoint hr hcl hc₂ ev₀ (hadj _)
  let Fin' := Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) c
  let Fout := Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) ev₀
  let u := Fin'.objPreimage k
  let v := Fout.objPreimage g
  obtain ⟨ru, ⟨au⟩⟩ := exists_rightAdjoint hr hcl hc₂ u.hom (hadj _)
  obtain ⟨lv, ⟨av⟩⟩ := exists_leftAdjoint hr hcl hc₂ v.hom (hadj _)
  have := Bicategory.IsLeftAdjoint.mk
    (endAdjunction (g := Bicategory.InducedBicategory.mkHom ru) au)
  have := Bicategory.IsRightAdjoint.mk
    (endAdjunction (f := Bicategory.InducedBicategory.mkHom lv) av)
  obtain ⟨-, v', ⟨i₁⟩, ⟨i₂⟩⟩ := Bicategory.exists_inverse_of_bend_rightAdjoint adj adjk
    (Fin'.objObjPreimageIso k) (Fout.objObjPreimageIso g)
  let F := (Pseudofunctor.forgetObject ((labelMap hC fstLabel).obj w)).mapFunctor
    (Pseudofunctor.EndBicat.pt _) (Pseudofunctor.EndBicat.pt _)
  exact ⟨v, ⟨v'.hom, ⟨F.mapIso i₁⟩, ⟨F.mapIso i₂⟩⟩, ⟨(Fout.objObjPreimageIso g).symm⟩⟩

end CobordismLow.DimensionTwo.DualPart
