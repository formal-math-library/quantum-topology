/-
Endomorphisms of an object in the homotopy bicategory read its chains.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedIdentity
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainPins
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFunctor
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The homotopy bicategory reads chains of endomorphisms

Let `y` be an object of a complete fold Segal space and `m` its mark.  The endomorphisms of `m`
in the homotopy bicategory of the cells, in the usual order of composition, read the chains of
endomorphisms of `y`: composition is the triangle of a chain and the laws are those of the
bicategory in the simplices of chains.

* `HigherFusion.markedReading`: the reading.
* `HigherFusion.markedReading_realize_isEquivalence`: it exhibits the endomorphisms.
* `HigherFusion.bracket_markedCell`: its comparison at any triangle of a chain.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading (pointFunctor horCompFunctor triangleCompIso)
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Brackets

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)} {f : MarkedArr h a b} {g : MarkedArr h b c}

/-- A face of an identity of two names of a point is an identity of the names of the faces. -/
theorem face_eqToHom {p q : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋p⦌) {x y : levelPoint W p}
    {x' y' : levelPoint W q} (hx : levelMap θ x = x') (hy : levelMap θ y = y') (e : x = y)
    (e' : x' = y') :
    h.isPinned.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk e') := by
  subst e hx hy
  exact h.isPinned.face_id _ _

/-- Pasting identities of names gives an identity of names. -/
theorem paste_eqToHom (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (e : triangleOf W ω i j k = triangleOf W ω' i' j' k') (e₁ : edgeOf W ω i j = edgeOf W ω' i' j')
    (e₂ : edgeOf W ω j k = edgeOf W ω' j' k') (e₃ : edgeOf W ω i k = edgeOf W ω' i' k') :
    paste h.isPinned hij hjk hij' hjk' (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) =
      eqToHom (congrArg HoPoint.mk e₃) := by
  rw [paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk e))
    (face_eqToHom (h := h) _ _ _ e e₁) (face_eqToHom (h := h) _ _ _ e e₂),
    face_eqToHom (h := h) _ _ _ e e₃]

/-- The unopposite of an identity of names is one. -/
theorem unmop_eqToHom' {D : Type*} [Category D] {x y : Dᴹᵒᵖ} (e : x = y) :
    (eqToHom e).unmop = eqToHom (congrArg MonoidalOpposite.unmop e) := by
  subst e
  rfl

/-- A bracket followed by cells between the short sides. -/
theorem bracket_whisker {f f' : a ⟶ b} {g g' : b ⟶ c} (hij : i ≤ j) (hjk : j ≤ k)
    {α : h.isPinned.Cell (edgeOf W ω i j) f.edge} {β : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω i j) f'.edge} {β' : h.isPinned.Cell (edgeOf W ω j k) g'.edge}
    {φ : f ⟶ f'} {ψ : g ⟶ g'} (hα : α ≫ φ = α') (hβ : β ≫ ψ = β') :
    bracket hij hjk α β ≫ (Bicategory.whiskerRight φ g ≫ Bicategory.whiskerLeft f' ψ) =
      bracket hij hjk α' β' := by
  refine Eq.trans (congrArg (bracket hij hjk α β ≫ ·) (?_ : _ = horCell φ ψ))
    ((bracket_horCell α β φ ψ).trans (congrArg₂ (bracket hij hjk) hα hβ))
  refine (horCell_comp φ (𝟙 f'.point) (𝟙 g.point) ψ).trans (congrArg₂ horCell ?_ ?_)
  · exact Category.comp_id _
  · exact Category.id_comp _

/-- The bracket of named sides only depends on the triangle. -/
theorem bracket_congr_triangle (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (e : triangleOf W ω i j k = triangleOf W ω' i' j' k') (e₁ : edgeOf W ω i j = f.edge)
    (e₂ : edgeOf W ω j k = g.edge) (e₁' : edgeOf W ω' i' j' = f.edge)
    (e₂' : edgeOf W ω' j' k' = g.edge) (e₃ : edgeOf W ω i k = edgeOf W ω' i' k') :
    bracket (h := h) hij hjk (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₃) ≫ bracket (h := h) hij' hjk'
        (eqToHom (congrArg HoPoint.mk e₁')) (eqToHom (congrArg HoPoint.mk e₂')) := by
  rw [← paste_eqToHom (h := h) hij hjk hij' hjk' e (e₁.trans e₁'.symm) (e₂.trans e₂'.symm) e₃,
    paste_bracket, eqToHom_trans, eqToHom_trans]

/-- A comparison at a triangle, carried along identities of names to another name of it. -/
theorem bracket_transport {f f' : a ⟶ b} {g g' : b ⟶ c} {l l' : a ⟶ c} (hij : i ≤ j) (hjk : j ≤ k)
    (hij' : i' ≤ j') (hjk' : j' ≤ k') (e : triangleOf W ω i j k = triangleOf W ω' i' j' k')
    (ef : f = f') (eg : g = g') (el : l' = l) (e₁ : edgeOf W ω i j = f.edge)
    (e₂ : edgeOf W ω j k = g.edge) (e₃ : edgeOf W ω i k = l.edge)
    (e₁' : edgeOf W ω' i' j' = f'.edge) (e₂' : edgeOf W ω' j' k' = g'.edge)
    (e₃' : edgeOf W ω' i' k' = l'.edge) (τ : CategoryStruct.comp f' g' ⟶ l')
    (hτ : bracket (h := h) hij' hjk' (eqToHom (congrArg HoPoint.mk e₁'))
        (eqToHom (congrArg HoPoint.mk e₂')) ≫ τ =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₃')) :
    bracket (h := h) hij hjk (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) ≫
      ((Bicategory.whiskerRight (eqToHom ef) g ≫ Bicategory.whiskerLeft f' (eqToHom eg)) ≫ τ ≫
        eqToHom el : CategoryStruct.comp f g ⟶ l) =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₃) := by
  subst ef eg el
  have e₄ : edgeOf W ω i k = edgeOf W ω' i' k' := e₃.trans e₃'.symm
  have hs : ((Bicategory.whiskerRight (𝟙 f) g ≫ Bicategory.whiskerLeft f (𝟙 g)) ≫ τ ≫ 𝟙 l' :
      CategoryStruct.comp f g ⟶ l') = τ := by simp
  refine (congrArg (bracket (h := h) hij hjk (eqToHom (congrArg HoPoint.mk e₁))
    (eqToHom (congrArg HoPoint.mk e₂)) ≫ ·) hs).trans ?_
  rw [bracket_congr_triangle hij hjk hij' hjk' e e₁ e₂ e₁' e₂' e₄]
  exact (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) hτ).trans (eqToHom_trans _ _))

/-- The underlying morphism of a comparison carried along identities of names. -/
theorem unmop_transport {D : Type*} [Category D] [MonoidalCategory D] {u v w u' v' w' : Dᴹᵒᵖ}
    (eu : u = u') (ev : v = v') (ew : w = w') (t : u' ⊗ v' ≅ w') :
    ((eqToIso eu ⊗ᵢ eqToIso ev) ≪≫ t ≪≫ (eqToIso ew).symm).hom.unmop =
      (eqToHom (congrArg MonoidalOpposite.unmop ev) ⊗ₘ
          eqToHom (congrArg MonoidalOpposite.unmop eu)) ≫ t.hom.unmop ≫
        eqToHom (congrArg MonoidalOpposite.unmop ew.symm) := by
  subst eu ev ew
  simp

/-- A cell of simplices carries the unit cell at a vertex to the unit cell. -/
theorem face_unitCell {N : ℕ} {ω ω' : levelPoint W N} {i : Fin (N + 1)} (hi : markAt σ ω i = a.mark)
    (hi' : markAt σ ω' i = a.mark) (Θ : h.isPinned.Cell ω ω') :
    h.isPinned.face (SimplexCategory.mkOfLe i (i ⊔ i) le_sup_left) rfl rfl Θ ≫ unitCell ω' i hi' =
      unitCell ω i hi := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (h := h) hi hi'
  refine Eq.trans (congrArg (· ≫ _) ?_) hκ
  rw [h.isPinned.cell_zero_eq κ
    (h.isPinned.face (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) rfl rfl Θ)]
  apply HoPoint.arrow_injective
  refine (h.isPinned.arrow_face _ rfl rfl Θ).trans (Eq.symm ?_)
  refine (h.isPinned.arrow_face _ _ _ _).trans ((congrArg (HoArrow.map _)
    (h.isPinned.arrow_face _ rfl rfl Θ)).trans ?_)
  rw [HoArrow.map_map, ← Functor.map_comp, ← op_comp]
  congr 3
  ext v
  fin_cases v <;> simp [SimplexCategory.mkOfLe, SimplexCategory.mkHom]

/-- Unit cells at one vertex under two names agree. -/
theorem unitCell_congr {i : Fin (N + 1)} {i' : Fin (M + 1)}
    (e : levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω')
    (e' : edgeOf W ω i i = edgeOf W ω' i' i') (hi : markAt σ ω i = a.mark)
    (hi' : markAt σ ω' i' = a.mark) :
    eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e') ≫ unitCell ω' i' hi' =
      unitCell ω i hi := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (h := h) hi hi'
  refine Eq.trans (congrArg (· ≫ _) ?_) hκ
  rw [h.isPinned.cell_zero_eq κ (eqToHom (congrArg HoPoint.mk e))]
  exact (face_eqToHom (h := h) _ _ _ e e').symm

/-- Comparisons of units by unit cells are natural in cells of simplices. -/
theorem unit_natural {N : ℕ} {ω ω' : levelPoint W N} {i : Fin (N + 1)}
    {θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋N⦌} (hθ : SimplexCategory.mkOfLe i (i ⊔ i) le_sup_left = θ)
    (Θ : h.isPinned.Cell ω ω') (hi : markAt σ ω i = a.mark) (hi' : markAt σ ω' i = a.mark)
    {g g' : MarkedArr h a a} (e : edgeOf W ω i i = g.edge) (e' : edgeOf W ω' i i = g'.edge)
    (hx : levelMap θ ω = edgeOf W ω i i) (hy : levelMap θ ω' = edgeOf W ω' i i)
    (ψ : g.point ⟶ g'.point)
    (hψ : h.isPinned.face θ hx hy Θ = eqToHom (congrArg HoPoint.mk e) ≫ ψ ≫
      eqToHom (congrArg HoPoint.mk e').symm) :
    (inv (unitCell ω i hi) ≫ eqToHom (congrArg HoPoint.mk e)) ≫ ψ =
      inv (unitCell ω' i hi') ≫ eqToHom (congrArg HoPoint.mk e') := by
  subst hθ
  have hu := (congrArg (· ≫ unitCell ω' i hi') hψ).symm.trans (face_unitCell (h := h) hi hi' Θ)
  rw [Category.assoc, IsIso.inv_comp_eq, ← hu]
  simp

/-- The right unit law at a triangle with a degenerate second side. -/
theorem rightUnitor_of_brackets {x : MarkedBicat h} {i l : Fin (N + 1)} {f : a ⟶ x} {e : x ⟶ x}
    (hil : i ≤ l) (hl : markAt σ ω l = x.mark) (e₁ : edgeOf W ω i l = f.edge)
    (e₂ : edgeOf W ω l l = e.edge) (u : 𝟙 x ⟶ e) (C : CategoryStruct.comp f e ⟶ f)
    (hu : unitCell ω l hl ≫ u = eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₂))
    (hC : bracket (h := h) hil le_rfl (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) ≫ C =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₁)) :
    (Bicategory.rightUnitor f).hom = Bicategory.whiskerLeft f u ≫ C := by
  let α : h.isPinned.Cell (edgeOf W ω i l) f.edge := eqToHom (congrArg HoPoint.mk e₁)
  let B : h.isPinned.Cell (edgeOf W ω i l) (compArr f (idArr x)).edge :=
    bracket hil le_rfl α (unitCell ω l hl)
  have : IsIso B := isIso_bracket _ _
  refine (cancel_epi B).1 ?_
  refine (bracket_rightUnitor hil hl α).trans ?_
  symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans hC)
  exact (bracket_horCell α (unitCell ω l hl) (𝟙 f.point) u).trans
    (congrArg₂ (bracket hil le_rfl) (Category.comp_id _) hu)

/-- The left unit law at a triangle with a degenerate first side. -/
theorem leftUnitor_of_brackets {x : MarkedBicat h} {i l : Fin (N + 1)} {f : x ⟶ b} {e : x ⟶ x}
    (hil : i ≤ l) (hi : markAt σ ω i = x.mark) (e₁ : edgeOf W ω i i = e.edge)
    (e₂ : edgeOf W ω i l = f.edge) (u : 𝟙 x ⟶ e) (C : CategoryStruct.comp e f ⟶ f)
    (hu : unitCell ω i hi ≫ u = eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₁))
    (hC : bracket (h := h) le_rfl hil (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) ≫ C =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) e₂)) :
    (Bicategory.leftUnitor f).hom = Bicategory.whiskerRight u f ≫ C := by
  let β : h.isPinned.Cell (edgeOf W ω i l) f.edge := eqToHom (congrArg HoPoint.mk e₂)
  let B : h.isPinned.Cell (edgeOf W ω i l) (compArr (idArr x) f).edge :=
    bracket le_rfl hil (unitCell ω i hi) β
  have : IsIso B := isIso_bracket _ _
  refine (cancel_epi B).1 ?_
  refine (bracket_leftUnitor hil hi β).trans ?_
  symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans hC)
  exact (bracket_horCell (unitCell ω i hi) β u (𝟙 f.point)).trans
    (congrArg₂ (bracket le_rfl hil) hu (Category.comp_id _))

/-- The associativity law at a 3-simplex. -/
theorem assoc_of_brackets {x : MarkedBicat h} {l : Fin (N + 1)} {f₁ : a ⟶ b} {f₂ : b ⟶ c}
    {f₃ : c ⟶ x} {f₁₂ : a ⟶ c} {f₂₃ : b ⟶ x} {f₁₂₃ : a ⟶ x} (hij : i ≤ j) (hjk : j ≤ k)
    (hkl : k ≤ l) (d₁ : edgeOf W ω i j = f₁.edge) (d₂ : edgeOf W ω j k = f₂.edge)
    (d₃ : edgeOf W ω k l = f₃.edge) (d₁₂ : edgeOf W ω i k = f₁₂.edge)
    (d₂₃ : edgeOf W ω j l = f₂₃.edge) (d : edgeOf W ω i l = f₁₂₃.edge)
    (C₁₂ : CategoryStruct.comp f₁ f₂ ⟶ f₁₂) (C₂₃ : CategoryStruct.comp f₂ f₃ ⟶ f₂₃)
    (C : CategoryStruct.comp f₁₂ f₃ ⟶ f₁₂₃) (C' : CategoryStruct.comp f₁ f₂₃ ⟶ f₁₂₃)
    (h₁₂ : bracket (h := h) hij hjk (eqToHom (congrArg HoPoint.mk d₁))
        (eqToHom (congrArg HoPoint.mk d₂)) ≫ C₁₂ =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) d₁₂))
    (h₂₃ : bracket (h := h) hjk hkl (eqToHom (congrArg HoPoint.mk d₂))
        (eqToHom (congrArg HoPoint.mk d₃)) ≫ C₂₃ =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) d₂₃))
    (hC : bracket (h := h) (hij.trans hjk) hkl (eqToHom (congrArg HoPoint.mk d₁₂))
        (eqToHom (congrArg HoPoint.mk d₃)) ≫ C =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) d))
    (hC' : bracket (h := h) hij (hjk.trans hkl) (eqToHom (congrArg HoPoint.mk d₁))
        (eqToHom (congrArg HoPoint.mk d₂₃)) ≫ C' =
      eqToHom (congrArg (HoPoint.mk (hZ := h.isPinned.segal 1)) d)) :
    Bicategory.whiskerRight C₁₂ f₃ ≫ C =
      (Bicategory.associator f₁ f₂ f₃).hom ≫ Bicategory.whiskerLeft f₁ C₂₃ ≫ C' := by
  let α : h.isPinned.Cell (edgeOf W ω i j) f₁.edge := eqToHom (congrArg HoPoint.mk d₁)
  let β : h.isPinned.Cell (edgeOf W ω j k) f₂.edge := eqToHom (congrArg HoPoint.mk d₂)
  let γ : h.isPinned.Cell (edgeOf W ω k l) f₃.edge := eqToHom (congrArg HoPoint.mk d₃)
  let L : h.isPinned.Cell (edgeOf W ω i k) (compArr f₁ f₂).edge := bracket hij hjk α β
  let R : h.isPinned.Cell (edgeOf W ω j l) (compArr f₂ f₃).edge := bracket hjk hkl β γ
  let B : h.isPinned.Cell (edgeOf W ω i l) (compArr (compArr f₁ f₂) f₃).edge :=
    bracket (hij.trans hjk) hkl L γ
  have : IsIso L := isIso_bracket _ _
  have : IsIso B := isIso_bracket _ _
  refine (cancel_epi B).1 ?_
  refine Eq.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans hC)) ?_
  · exact (bracket_horCell L γ C₁₂ (𝟙 f₃.point)).trans
      (congrArg₂ (bracket (hij.trans hjk) hkl) h₁₂ (Category.comp_id _))
  symm
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ _) (bracket_bracket_associator hij hjk hkl α β γ)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans hC')
  exact (bracket_horCell α R (𝟙 f₁.point) C₂₃).trans
    (congrArg₂ (bracket hij (hjk.trans hkl)) (Category.comp_id _) h₂₃)

end Brackets


variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X) (y : X.Obj)
  (m : MarkedBicat (isMarked_cells hX)) (hm : m.mark = objMark X y)

/-- The arrows as endomorphisms, in the usual order of composition. -/
def markedRealize : hoCat (X.homSpace y y) ⥤ (EndMonoidal m)ᴹᵒᵖ :=
  endArr hX y m hm ⋙ mopFunctor _

instance : (markedRealize hX y m hm).IsEquivalence := by
  have : (mopFunctor (m ⟶ m)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  have : (endArr hX y m hm).IsEquivalence :=
    inferInstanceAs (endArr hX y m hm).IsEquivalence
  unfold markedRealize
  infer_instance

/-- An edge of the simplex of a chain is the endomorphism at that edge. -/
theorem edgeOf_chainPoints {a : ℕ} (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) {i j : Fin (a + 1)}
    (hij : i ≤ j) (h₀ : θ.toOrderHom 0 = i) (h₁ : θ.toOrderHom 1 = j)
    (T : hoCat (endChainSpace X y ⦋a⦌)) :
    edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point i j =
      ((endArr hX y m hm).obj ((edgeArrow X y θ).obj T)).edge := by
  refine Eq.trans ?_ (congrArg HoPoint.point (Functor.congr_obj (edge_endArr hX y m hm θ) T))
  refine congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌ =>
    levelMap ψ ((chainPoints hX y a).obj T).point) ?_
  ext v
  fin_cases v
  · exact congrArg Fin.val h₀.symm
  · exact congrArg Fin.val ((sup_of_le_right hij).trans h₁.symm)

/-- The comparison of composition at chains of two. -/
def markedTensor :
    (HigherFusion.edgeFunctor X y (markedRealize hX y m hm) (SimplexCategory.δ (0 : Fin 3))).prod'
        (HigherFusion.edgeFunctor X y (markedRealize hX y m hm) (SimplexCategory.δ (2 : Fin 3))) ⋙
        tensor _ ≅
      HigherFusion.edgeFunctor X y (markedRealize hX y m hm) (SimplexCategory.δ (1 : Fin 3)) :=
  let e := triangleCompIso (chainPoints hX y 2)
    (F₁ := edgeArrow X y (SimplexCategory.δ (2 : Fin 3)) ⋙ endArr hX y m hm)
    (F₂ := edgeArrow X y (SimplexCategory.δ (0 : Fin 3)) ⋙ endArr hX y m hm)
    (F₃ := edgeArrow X y (SimplexCategory.δ (1 : Fin 3)) ⋙ endArr hX y m hm)
    (edge_endArr hX y m hm _) (edge_endArr hX y m hm _) (edge_endArr hX y m hm _)
  NatIso.ofComponents (fun T => (e.app T).symm.mop) fun f =>
    congrArg Quiver.Hom.mop (e.inv.naturality f)

/-- The comparison at a chain of two, as a bracket. -/
theorem markedTensor_bracket (T : hoCat (endChainSpace X y ⦋2⦌))
    (e₁ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y 2).obj T).point 0 1 =
      ((endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.δ (2 : Fin 3))).obj T)).edge)
    (e₂ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y 2).obj T).point 1 2 =
      ((endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.δ (0 : Fin 3))).obj T)).edge)
    (e₃ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y 2).obj T).point 0 2 =
      ((endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.δ (1 : Fin 3))).obj T)).edge) :
    bracket (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₁)) (eqToHom (congrArg HoPoint.mk e₂)) ≫
        ((markedTensor hX y m hm).app T).hom.unmop =
      eqToHom (congrArg HoPoint.mk e₃) := by
  let B : (isMarked_cells hX).isPinned.Cell _ _ :=
    bracket (h := isMarked_cells hX) (f := (endArr hX y m hm).obj _) (g := (endArr hX y m hm).obj _)
      (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk e₁)) (eqToHom (congrArg HoPoint.mk e₂))
  have : IsIso B := isIso_bracket _ _
  change B ≫ inv B ≫ eqToHom (congrArg HoPoint.mk e₃) = _
  exact IsIso.hom_inv_id_assoc _ _

/-- The comparison at a triangle of a chain, as a bracket. -/
theorem bracket_markedCell {a : ℕ} (φ : (⦋2⦌ : SimplexCategory) ⟶ ⦋a⦌)
    {i j k : Fin (a + 1)} (hi : φ.toOrderHom 0 = i) (hj : φ.toOrderHom 1 = j)
    (hk : φ.toOrderHom 2 = k) (hij : i ≤ j) (hjk : j ≤ k)
    {p q r : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace X y ⦋a⦌))
    (e₁ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point i j =
      ((endArr hX y m hm).obj ((edgeArrow X y q).obj T)).edge)
    (e₂ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point j k =
      ((endArr hX y m hm).obj ((edgeArrow X y p).obj T)).edge)
    (e₃ : edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point i k =
      ((endArr hX y m hm).obj ((edgeArrow X y r).obj T)).edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk e₁)) (eqToHom (congrArg HoPoint.mk e₂)) ≫
        (compositeIsoAt X y (markedRealize hX y m hm) (markedTensor hX y m hm)
            φ hp hq hr T).hom.unmop =
      eqToHom (congrArg HoPoint.mk e₃) := by
  let T' := (hoCat.map (endChainsMap y φ)).obj T
  have hT : levelMap φ ((chainPoints hX y a).obj T).point = ((chainPoints hX y 2).obj T').point :=
    (congrArg HoPoint.point (Functor.congr_obj (chainPoints_map hX y φ) T)).symm
  have hfull : triangleOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point i j k =
      triangleOf (pinned (X.cells 1)) ((chainPoints hX y 2).obj T').point 0 1 2 := by
    rw [← hT]
    refine Eq.trans (b := levelMap φ ((chainPoints hX y a).obj T).point) ?_ ?_
    · refine congrArg (fun ψ : (⦋2⦌ : SimplexCategory) ⟶ ⦋a⦌ =>
        levelMap ψ ((chainPoints hX y a).obj T).point) ?_
      subst hi hj hk
      ext v
      fin_cases v <;> simp [SimplexCategory.mkOfLeComp, SimplexCategory.mkHom, hij, hjk]
    · symm
      refine Eq.trans (congrArg (fun ψ : (⦋2⦌ : SimplexCategory) ⟶ ⦋2⦌ =>
        levelMap ψ (levelMap φ ((chainPoints hX y a).obj T).point)) (show _ = 𝟙 _ by decide)) ?_
      exact IsPinned.levelMap_levelMap (Category.id_comp φ) _
  have f₁ := edgeOf_chainPoints hX y m hm (SimplexCategory.δ (2 : Fin 3))
    (by decide : (0 : Fin 3) ≤ 1) rfl rfl T'
  have f₂ := edgeOf_chainPoints hX y m hm (SimplexCategory.δ (0 : Fin 3))
    (by decide : (1 : Fin 3) ≤ 2) rfl rfl T'
  have f₃ := edgeOf_chainPoints hX y m hm (SimplexCategory.δ (1 : Fin 3))
    (by decide : (0 : Fin 3) ≤ 2) rfl rfl T'
  rw [compositeIsoAt, edgeCompIso, edgeCompIso, edgeCompIso, unmop_transport]
  exact bracket_transport hij hjk _ _ hfull _ _ _ e₁ e₂ e₃ f₁ f₂ f₃ _
    (markedTensor_bracket hX y m hm T' f₁ f₂ f₃)

include hm in
/-- The mark at a vertex of the simplex of a chain is `m`. -/
theorem markAt_chain {a : ℕ} (T : hoCat (endChainSpace X y ⦋a⦌)) (i : Fin (a + 1)) :
    markAt (pinnedMark (X.cells 1)) ((chainPoints hX y a).obj T).point i = m.mark :=
  (markAt_chainPoints hX y a T i).trans hm.symm

/-- A map of chains acts on an edge by the face at that edge. -/
theorem endHom_map_edge {a : ℕ} (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌)
    {T T' : hoCat (endChainSpace X y ⦋a⦌)} (f : T ⟶ T') {e e' : levelPoint (pinned (X.cells 1)) 1}
    (hx : levelMap θ ((chainPoints hX y a).obj T).point = e)
    (hy : levelMap θ ((chainPoints hX y a).obj T').point = e')
    (he : e = ((endArr hX y m hm).obj ((edgeArrow X y θ).obj T)).edge)
    (he' : e' = ((endArr hX y m hm).obj ((edgeArrow X y θ).obj T')).edge) :
    (isMarked_cells hX).isPinned.face θ hx hy ((chainPoints hX y a).map f) =
      eqToHom (congrArg HoPoint.mk he) ≫
        (pointFunctor m m).map ((endArr hX y m hm).map ((edgeArrow X y θ).map f)) ≫
          eqToHom (congrArg HoPoint.mk he').symm := by
  have h := Functor.congr_hom (edge_endArr hX y m hm θ) f
  subst hx hy
  exact h

/-- The comparison of units at a chain of length zero, in the homotopy bicategory. -/
def markedUnitApp (T : hoCat (endChainSpace X y ⦋0⦌)) :
    𝟙 m ≅ (endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).obj T) :=
  isoOfCell
    ((asIso (CobordismLow.DimensionTwo.DualPart.unitCell (h := isMarked_cells hX)
        ((chainPoints hX y 0).obj T).point 0
        (markAt_chain hX y m hm T 0))).symm ≪≫
      eqToIso (congrArg HoPoint.mk
        (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1)) le_rfl rfl rfl T)))

/-- The cell of the comparison of units. -/
theorem pointFunctor_map_markedUnitApp (T : hoCat (endChainSpace X y ⦋0⦌)) :
    (pointFunctor m m).map (markedUnitApp hX y m hm T).hom =
      inv (CobordismLow.DimensionTwo.DualPart.unitCell (h := isMarked_cells hX)
          ((chainPoints hX y 0).obj T).point 0 (markAt_chain hX y m hm T 0)) ≫
        eqToHom (congrArg HoPoint.mk
          (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1)) le_rfl rfl rfl T)) :=
  rfl

/-- The comparisons of units are natural. -/
theorem markedUnitApp_naturality {T T' : hoCat (endChainSpace X y ⦋0⦌)} (f : T ⟶ T') :
    (markedUnitApp hX y m hm T).hom ≫
        (endArr hX y m hm).map ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).map f) =
      (markedUnitApp hX y m hm T').hom := by
  have hθ : SimplexCategory.mkOfLe (0 : Fin 1) (0 ⊔ 0) le_sup_left =
      SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
  have hmap := endHom_map_edge hX y m hm (SimplexCategory.σ (0 : Fin 1)) f
    (e := edgeOf _ ((chainPoints hX y 0).obj T).point 0 0)
    (e' := edgeOf _ ((chainPoints hX y 0).obj T').point 0 0)
    (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
      levelMap θ ((chainPoints hX y 0).obj T).point) hθ.symm)
    (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
      levelMap θ ((chainPoints hX y 0).obj T').point) hθ.symm)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1))
      (i := 0) (j := 0) le_rfl rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1))
      (i := 0) (j := 0) le_rfl rfl rfl T')
  have hn := unit_natural (h := isMarked_cells hX) (i := (0 : Fin 1))
    (g := (endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).obj T))
    (g' := (endArr hX y m hm).obj ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).obj T'))
    hθ ((chainPoints hX y 0).map f) (markAt_chain hX y m hm T 0) (markAt_chain hX y m hm T' 0)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1))
      (i := 0) (j := 0) le_rfl rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1))
      (i := 0) (j := 0) le_rfl rfl rfl T') _ _
    ((pointFunctor m m).map
      ((endArr hX y m hm).map ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).map f))) hmap
  apply (pointFunctor m m).map_injective
  rw [Functor.map_comp, pointFunctor_map_markedUnitApp, pointFunctor_map_markedUnitApp]
  exact hn

/-- The comparison of units, natural in the chain. -/
def markedUnit :
    (Functor.const (hoCat (endChainSpace X y ⦋0⦌))).obj (𝟙_ ((EndMonoidal m)ᴹᵒᵖ)) ≅
      HigherFusion.edgeFunctor X y (markedRealize hX y m hm) (SimplexCategory.σ (0 : Fin 1)) :=
  NatIso.ofComponents (fun T => (markedUnitApp hX y m hm T).mop) fun f =>
    (Category.id_comp _).trans (congrArg Quiver.Hom.mop (markedUnitApp_naturality hX y m hm f).symm)

/-- The comparison of units at a vertex of a chain, as a unit cell. -/
theorem unitCell_markedUnit {a : ℕ} (ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋a⦌) {v : Fin (a + 1)}
    (hv : ψ.toOrderHom 0 = v) {c : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ ψ = c) (T : hoCat (endChainSpace X y ⦋a⦌))
    (e : edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point v v =
      ((endArr hX y m hm).obj ((edgeArrow X y c).obj T)).edge) :
    CobordismLow.DimensionTwo.DualPart.unitCell (h := isMarked_cells hX)
        ((chainPoints hX y a).obj T).point v (markAt_chain hX y m hm T v) ≫
      (pointFunctor m m).map
        ((markedUnit hX y m hm).hom.app ((hoCat.map (endChainsMap y ψ)).obj T) ≫
          (edgeCompIso X y (markedRealize hX y m hm) ψ hc T).inv).unmop =
      eqToHom (congrArg HoPoint.mk e) := by
  have hψ : levelMap ψ ((chainPoints hX y a).obj T).point =
      ((chainPoints hX y 0).obj ((hoCat.map (endChainsMap y ψ)).obj T)).point :=
    (congrArg HoPoint.point (Functor.congr_obj (chainPoints_map hX y ψ) T)).symm
  have he := edgeArrow_obj_map ψ hc T
  have hlev : levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) ((chainPoints hX y a).obj T).point =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        ((chainPoints hX y 0).obj ((hoCat.map (endChainsMap y ψ)).obj T)).point := by
    rw [← hψ]
    refine (IsPinned.levelMap_levelMap ?_ _).symm
    subst hv
    ext i
    fin_cases i
    rfl
  have hedge : edgeOf (pinned (X.cells 1)) ((chainPoints hX y a).obj T).point v v =
      edgeOf (pinned (X.cells 1))
        ((chainPoints hX y 0).obj ((hoCat.map (endChainsMap y ψ)).obj T)).point 0 0 :=
    e.trans ((congrArg (fun q => ((endArr hX y m hm).obj q).edge) he).trans
      (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1)) (i := 0) (j := 0) le_rfl rfl rfl
        _).symm)
  have hu := unitCell_congr (h := isMarked_cells hX) hlev hedge (markAt_chain hX y m hm T v)
    (markAt_chain hX y m hm _ 0)
  rw [edgeCompIso, eqToIso.inv, unmop_comp, Functor.map_comp, unmop_eqToHom', eqToHom_map]
  change _ ≫ (pointFunctor m m).map (markedUnitApp hX y m hm _).hom ≫ _ = _
  rw [pointFunctor_map_markedUnitApp, ← hu]
  let U := CobordismLow.DimensionTwo.DualPart.unitCell (h := isMarked_cells hX)
    ((chainPoints hX y 0).obj ((hoCat.map (endChainsMap y ψ)).obj T)).point 0
    (markAt_chain hX y m hm _ 0)
  have : IsIso U := inferInstance
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (eqToHom _ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (IsIso.hom_inv_id_assoc U _))).trans ?_
  exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- **The homotopy bicategory reads the chains of endomorphisms.** -/
def markedReading : EndReading X y ((EndMonoidal m)ᴹᵒᵖ) where
  realize := markedRealize hX y m hm
  tensorIso := markedTensor hX y m hm
  unitIso := markedUnit hX y m hm
  associator_eq T := by
    have e := fun {i j : Fin 4} (hij : i ≤ j) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌)
      (h₀ : θ.toOrderHom 0 = i) (h₁ : θ.toOrderHom 1 = j) =>
        edgeOf_chainPoints hX y m hm θ hij h₀ h₁ T
    have d₀₁ := e (by decide : (0 : Fin 4) ≤ 1)
      (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) rfl rfl
    have d₁₂ := e (by decide : (1 : Fin 4) ≤ 2)
      (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl
    have d₂₃ := e (by decide : (2 : Fin 4) ≤ 3)
      (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl
    have d₀₂ := e (by decide : (0 : Fin 4) ≤ 2)
      (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) rfl rfl
    have d₁₃ := e (by decide : (1 : Fin 4) ≤ 3)
      (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl
    have d₀₃ := e (by decide : (0 : Fin 4) ≤ 3)
      (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4)) rfl rfl
    have key := assoc_of_brackets (h := isMarked_cells hX) (i := (0 : Fin 4)) (j := 1) (k := 2)
      (l := 3) (by decide) (by decide) (by decide)
      d₀₁ d₁₂ d₂₃ d₀₂ d₁₃ d₀₃ _ _ _ _
      (bracket_markedCell hX y m hm (SimplexCategory.δ (3 : Fin 4)) (i := 0) (j := 1) (k := 2) rfl
        rfl rfl (by decide) (by decide)
        (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (by ext i; fin_cases i <;> rfl) rfl rfl T d₀₁ d₁₂ d₀₂)
      (bracket_markedCell hX y m hm (SimplexCategory.δ (0 : Fin 4)) (i := 1) (j := 2) (k := 3) rfl
        rfl rfl (by decide) (by decide)
        (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl
        T d₁₂ d₂₃ d₁₃)
      (bracket_markedCell hX y m hm (SimplexCategory.δ (1 : Fin 4)) (i := 0) (j := 2) (k := 3) rfl
        rfl rfl (by decide) (by decide)
        (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) T d₀₂ d₂₃ d₀₃)
      (bracket_markedCell hX y m hm (SimplexCategory.δ (2 : Fin 4)) (i := 0) (j := 1) (k := 3) rfl
        rfl rfl (by decide) (by decide)
        (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T d₀₁ d₁₃ d₀₃)
    apply MonoidalOpposite.hom_ext
    exact (Iso.inv_comp_eq _).2 key
  leftUnitor_eq T := by
    have e := edgeOf_chainPoints hX y m hm (𝟙 (⦋1⦌ : SimplexCategory)) (i := 0) (j := 1)
      (by decide) rfl rfl T
    have e' := edgeOf_chainPoints hX y m hm
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) (i := 1) (j := 1) le_rfl
      rfl rfl T
    have key := rightUnitor_of_brackets (h := isMarked_cells hX) (i := (0 : Fin 2)) (l := 1)
      (by decide) (markAt_chain hX y m hm T 1) e e' _ _
      (unitCell_markedUnit hX y m hm (SimplexCategory.δ (0 : Fin 2)) (v := 1) rfl rfl T e')
      (bracket_markedCell hX y m hm (SimplexCategory.σ (1 : Fin 2)) (i := 0) (j := 1) (k := 1) rfl
        rfl rfl (by decide) le_rfl
        (p := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) (q := 𝟙 _) (r := 𝟙 _)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) T e e' e)
    apply MonoidalOpposite.hom_ext
    exact key
  rightUnitor_eq T := by
    have e := edgeOf_chainPoints hX y m hm (𝟙 (⦋1⦌ : SimplexCategory)) (i := 0) (j := 1)
      (by decide) rfl rfl T
    have e' := edgeOf_chainPoints hX y m hm
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) (i := 0) (j := 0) le_rfl
      rfl rfl T
    have key := leftUnitor_of_brackets (h := isMarked_cells hX) (i := (0 : Fin 2)) (l := 1)
      (by decide) (markAt_chain hX y m hm T 0) e' e _ _
      (unitCell_markedUnit hX y m hm (SimplexCategory.δ (1 : Fin 2)) (v := 0) rfl rfl T e')
      (bracket_markedCell hX y m hm (SimplexCategory.σ (0 : Fin 2)) (i := 0) (j := 0) (k := 1) rfl
        rfl rfl le_rfl (by decide) (p := 𝟙 _)
        (q := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) (r := 𝟙 _)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) T e' e e)
    apply MonoidalOpposite.hom_ext
    exact key

/-- The reading exhibits the endomorphisms. -/
theorem markedReading_realize_isEquivalence : (markedReading hX y m hm).realize.IsEquivalence :=
  inferInstanceAs (markedRealize hX y m hm).IsEquivalence

end HigherFusion
