/-
A step and the vectors of its level, read through the rows of its two levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabComparison

/-!
# A step read through two rows

Let the long side of a row be read as the value of an object, and a cell between the rows of two
levels be invertible on their outer edges and be read on the long side as the value of a step.
Then the step is, along one isomorphism for each level, a transformation of the middle part
whiskered by the outer parts, and along the same isomorphism the vector of every colour whose cut
surface is compared with the row of its level is a slab vector.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.rowSlabIso`: the value of a level as a composite at its row.
* `FusionFieldTheory.Handles.Tower.comp_rowSlabIso_eq_slabVector`: **the vector of a colour.**
* `FusionFieldTheory.Handles.Tower.comp_rowSlabIso_eq_whiskered`: **the step, along the
  isomorphisms of the rows.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart TensorCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {hM : IsMarked σ} {P : Type} [Preorder P]
  {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q : FinBimodCat k C D}
  {a : Option (Fin 4) → MarkedBicat hM} (E : HomReading a (slabCats o Q))
  {c₃ : a (some 3) ⟶ a none} (u₃ : (E.hom (some 3) none).obj c₃ ≅ 𝟙 o)
  (G : SimplexFamily W P) {i₀ i₁ i₂ i₃ : P} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
  {t : a (some 0) ⟶ a (some 3)} {p : a (some 0) ⟶ a (some 1)} {d : a (some 1) ⟶ a (some 2)}
  {q : a (some 2) ⟶ a (some 3)}
  (θ : (⟨G.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t.point)
  (α : (⟨G.edge h₀₁⟩ : HoPoint _) ≅ p.point) (β : (⟨G.edge h₁₂⟩ : HoPoint _) ≅ d.point)
  (γ : (⟨G.edge h₂₃⟩ : HoPoint _) ≅ q.point) {x : o ⟶ o}
  (θ₀ : (E.hom (some 0) (some 3)).obj t ≅ x)

/-- An object with whose value the long side of a row is read, as the composite of the readings
of the three short sides. -/
def rowSlabIso : x ≅ (E.hom (some 0) (some 1)).obj p ≫ (E.hom (some 1) (some 2)).obj d ≫
    (E.hom (some 2) (some 3)).obj q :=
  θ₀.symm ≪≫ unitSlab (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃
    (G.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ α β γ))

/-- **The vector of a colour at the row of its level.** When the cell of the cut surface of a
colour is the pasting of those of its parts in its own row, and a cell of rows compares its row
with that of the level, the vector of the colour, moved by the long side of that cell, is a slab
vector of the moved parts. -/
theorem comp_rowSlabIso_eq_slabVector (F : SimplexFamily W P) (m : CellFamily hM F G)
    {t' : a (some 0) ⟶ a (some 3)} {p' : a (some 0) ⟶ a (some 1)}
    {d' : a (some 1) ⟶ a (some 2)} {q' : a (some 2) ⟶ a (some 3)}
    (θ' : (⟨F.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨F.edge h₀₁⟩ : HoPoint _) ≅ p'.point) (β' : (⟨F.edge h₁₂⟩ : HoPoint _) ≅ d'.point)
    (γ' : (⟨F.edge h₂₃⟩ : HoPoint _) ≅ q'.point) {c₀ : a (some 0) ⟶ a none}
    {b₁ : a (some 1) ⟶ a none} {b₂ : a (some 2) ⟶ a none}
    (u₀ : 𝟙 o ⟶ (E.hom (some 0) none).obj c₀) (v : c₀ ⟶ t' ≫ c₃) (gp : c₀ ⟶ p' ≫ b₁)
    (γc : b₁ ⟶ d' ≫ b₂) (g₃ : b₂ ⟶ q' ≫ c₃)
    (hv : v ≫ (F.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ' α' β' γ').hom = gp ≫ p' ◁ (γc ≫ d' ◁ g₃))
    (σt : t' ⟶ t) (φ : p' ⟶ p) (η : d' ⟶ d) (ψ : q' ⟶ q)
    (hσ : θ'.hom ≫ σt = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ.hom)
    (hφ : α'.hom ≫ φ = m.at_ h₀₁ ≫ α.hom) (hη : β'.hom ≫ η = m.at_ h₁₂ ≫ β.hom)
    (hψ : γ'.hom ≫ ψ = m.at_ h₂₃ ≫ γ.hom) (w : 𝟙 o ⟶ x)
    (hw : w = ((u₀ ≫ (E.hom (some 0) none).map v ≫ (E.legIso u₃ t').hom) ≫ (ρ_ _).hom) ≫
      (E.hom (some 0) (some 3)).map σt ≫ θ₀.hom) :
    w ≫ (rowSlabIso E u₃ G h₀₁ h₁₂ h₂₃ θ α β γ θ₀).hom =
      slabVector (u₀ ≫ (E.hom (some 0) none).map (gp ≫ φ ▷ b₁) ≫ (E.compIso p b₁).inv)
        (((E.hom (some 2) none).map (g₃ ≫ ψ ▷ c₃) ≫ (E.legIso u₃ q).hom) ≫ (ρ_ _).hom)
        ((E.hom (some 1) none).map (γc ≫ η ▷ b₂) ≫ (E.compIso d b₂).inv) := by
  subst hw
  have key := map_comp_eq_slabVector E u₃ F G h₀₁ h₁₂ h₂₃ θ' α' β' γ' θ m α β γ σt φ η ψ hσ hφ
    hη hψ u₀ v gp γc g₃ hv
  refine Eq.trans ?_ key
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc θ₀ _))))

/-- **The step at the rows of its two levels.** A cell of rows which is invertible on the outer
edges and is read on the long side as the step of the values is, along the isomorphisms of the
two rows, read as the transformation of the middle part whiskered by the outer parts of the
first row. -/
theorem comp_rowSlabIso_eq_whiskered {G' : SimplexFamily W P} (m : CellFamily hM G G')
    [IsIso (m.at_ h₀₁)] [IsIso (m.at_ h₂₃)] {t' : a (some 0) ⟶ a (some 3)}
    {d' : a (some 1) ⟶ a (some 2)}
    (θ' : (⟨G'.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t'.point)
    (β' : (⟨G'.edge h₁₂⟩ : HoPoint _) ≅ d'.point) {x' : o ⟶ o}
    (θ₁ : (E.hom (some 0) (some 3)).obj t' ≅ x') (σt : t ⟶ t') (η : d ⟶ d')
    (hσ : θ.hom ≫ σt = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ'.hom)
    (hη : β.hom ≫ η = m.at_ h₁₂ ≫ β'.hom) (step : x ⟶ x')
    (hstep : (E.hom (some 0) (some 3)).map σt ≫ θ₁.hom = θ₀.hom ≫ step) :
    step ≫ (rowSlabIso E u₃ G' h₀₁ h₁₂ h₂₃ θ' ((asIso (m.at_ h₀₁)).symm ≪≫ α) β'
        ((asIso (m.at_ h₂₃)).symm ≪≫ γ) θ₁).hom =
      (rowSlabIso E u₃ G h₀₁ h₁₂ h₂₃ θ α β γ θ₀).hom ≫ (E.hom (some 0) (some 1)).obj p ◁
        (E.hom (some 1) (some 2)).map η ▷ (E.hom (some 2) (some 3)).obj q := by
  have key := map_cell_eq_whiskered E u₃ G G' h₀₁ h₁₂ h₂₃ θ α β γ θ' m
    ((asIso (m.at_ h₀₁)).symm ≪≫ α) β' ((asIso (m.at_ h₂₃)).symm ≪≫ γ) σt η hσ
    (by simp) hη (by simp)
  have hs : step ≫ θ₁.inv = θ₀.inv ≫ (E.hom (some 0) (some 3)).map σt :=
    (Iso.comp_inv_eq θ₁).2 ((Category.assoc _ _ _).trans ((congrArg (θ₀.inv ≫ ·) hstep).trans
      (Iso.inv_hom_id_assoc θ₀ step))).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans
    ((Category.assoc _ _ _).trans ((congrArg (θ₀.inv ≫ ·) key).trans
      (Category.assoc _ _ _).symm)))

/-- A multiple of a vector of a level is the slab vector of that multiple of the middle part. -/
theorem smul_comp_eq_slabVector {Q₁ Q₂ : FinBimodCat k C D} {p₀ : o ⟶ Q₁} {q₀ : Q₂ ⟶ o}
    {b₁ : Q₁ ⟶ o} {b₂ : Q₂ ⟶ o} {gp : 𝟙 o ⟶ p₀ ≫ b₁} {gq : b₂ ⟶ q₀} {d₀ : Q₁ ⟶ Q₂}
    {γ₀ : b₁ ⟶ d₀ ≫ b₂} (v : 𝟙 o ⟶ x) (e : x ⟶ p₀ ≫ d₀ ≫ q₀) (c : k)
    (h : v ≫ e = slabVector gp gq γ₀) : (c • v) ≫ e = slabVector gp gq (c • γ₀) := by
  have hγ := slabVector_smul_sum gp gq c fun _ : Fin 1 => γ₀
  simp only [Fin.sum_univ_one] at hγ
  rw [Linear.smul_comp, h, hγ]

end FusionFieldTheory.Handles.Tower
