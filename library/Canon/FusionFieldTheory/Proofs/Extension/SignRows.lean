/-
The rows of the whole member along the sign of a saddle passing a cusp.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeValue
import Canon.FusionFieldTheory.Proofs.Extension.RowPaths

/-!
# The rows of the whole member along the sign

The end columns of the two signs of a saddle passing a cusp, joined by paths along the sign, give
a path of pinned outer squares whose image is the value at the whole member along the sign. So
the cells of the paths of its two rows conjugate the outer square of the second sign to that of
the first, and the isomorphisms of an exchange can be taken from these paths: then the values of
the boundaries on the bent sources and targets agree along them.

## Main results

* `FusionFieldTheory.Extension.exists_rowCells_of_squarePath`: the cells of its rows.
* `FusionFieldTheory.Extension.eq_whiskerLeft_conjugate`: the values agree along them.
* `FusionFieldTheory.Extension.exists_exchange_of_rows`: **the exchange from the rows**: conjugate
  cells with bent values on their rows.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Paths

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a b : ℕ}

/-- A path of grids with pins of its columns is covered by a path between given pinned grids. -/
theorem exists_pinned_gridPath (P : ((Y _⦋a⦌) _⦋b⦌) _⦋1⦌)
    (g : Fin (a + 1) → ((pinned Y _⦋0⦌) _⦋b⦌) _⦋1⦌)
    (hg : ∀ i, imageAt (pinnedι Y) (g i) = columnAt i P)
    (K : Fin 2 → ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌)
    (hP : ∀ e : Fin 2, ((Y _⦋a⦌) _⦋b⦌).δ e P = imageAt (pinnedι Y) (K e))
    (hK : ∀ (e : Fin 2) i, ((pinned Y _⦋0⦌) _⦋b⦌).δ e (g i) = columnAt i (K e)) :
    ∃ Γ : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋1⦌, imageAt (pinnedι Y) Γ = P ∧
      (∀ i, columnAt i Γ = g i) ∧ ∀ e : Fin 2, ((pinned Y _⦋a⦌) _⦋b⦌).δ e Γ = K e := by
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_columns (Y := Y) (a := op ⦋a⦌) (b := op ⦋b⦌) P g hg
  refine ⟨Γ, hΓ, hΓv, fun e => pinned_grid_ext ?_ fun i => ?_⟩
  · exact (SSet.δ_naturality_apply _ e Γ).trans ((congrArg _ hΓ).trans (hP e))
  · exact (SSet.δ_naturality_apply _ e Γ).trans ((congrArg _ (hΓv i)).trans (hK e i))

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **The cells of the rows of a path of squares.** The arrows of the paths of the two rows are
invertible and carry the first square to the last. -/
theorem exists_rowCells_of_squarePath {Γ : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋1⦌}
    {k k' : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ((pinned Y _⦋1⦌) _⦋1⦌).δ 1 Γ = k) (hk' : ((pinned Y _⦋1⦌) _⦋1⦌).δ 0 Γ = k')
    {p q p' q' : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)}
    (hp : edgeSource _ k = p.point) (hq : edgeTarget _ k = q.point)
    (hp' : edgeSource _ k' = p'.point) (hq' : edgeTarget _ k' = q'.point) :
    ∃ (u : p ≅ p') (v : q ≅ q'),
      HoPoint.arrow u.hom = (pathArrow (SSet.yonedaEquiv.symm Γ ≫ (pinned Y _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap (pinned Y _⦋1⦌)) ∧
      HoPoint.arrow v.hom = (pathArrow (SSet.yonedaEquiv.symm Γ ≫ (pinned Y _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (pinned Y _⦋1⦌)) ∧
      HoPoint.edgeHom k hp hq ≫ v.hom = u.hom ≫ HoPoint.edgeHom k' hp' hq' := by
  have h₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm Γ = SSet.const k := by
    rw [← hk, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm Γ = SSet.const k' := by
    rw [← hk', intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hend : ∀ (j i : Fin 2) {c}, intervalVertex i ≫ SSet.yonedaEquiv.symm Γ = SSet.const c →
      pathEnd (SSet.yonedaEquiv.symm Γ ≫ (pinned Y _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) i =
        ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c := by
    intro j i c hc
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const _)
    rw [← Category.assoc, hc, SSet.const_comp]
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq ((pathArrow (SSet.yonedaEquiv.symm Γ ≫
      (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap (pinned Y _⦋1⦌)))
    (p := p) (q := p')
    ((constMap_app_zero_apply _ _).trans ((hend 0 0 h₀).trans hp))
    ((constMap_app_zero_apply _ _).trans ((hend 0 1 h₁).trans hp'))
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq ((pathArrow (SSet.yonedaEquiv.symm Γ ≫
      (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (pinned Y _⦋1⦌)))
    (p := q) (q := q')
    ((constMap_app_zero_apply _ _).trans ((hend 1 0 h₀).trans hq))
    ((constMap_app_zero_apply _ _).trans ((hend 1 1 h₁).trans hq'))
  have := isIso_of_arrow_pathArrow u _ hu
  have := isIso_of_arrow_pathArrow v _ hv
  exact ⟨asIso u, asIso v, hu, hv, HoPoint.comp_eq_comp_of_edgePath _ h₀ h₁ _ _ rfl rfl _
    (HoPoint.arrow_edgeHom _ _ _) _ (HoPoint.arrow_edgeHom _ _ _) u hu v hv⟩

end Paths

universe w v₁ u₁

/-- **The values agree along the exchange.** When the value on one row is the path beside the
boundaries followed by the value on the other, and both values are pastings after comparisons of
their rows with composites, the pastings agree along the composite isomorphism. -/
theorem eq_whiskerLeft_conjugate {B : Type u₁} [Bicategory.{w, v₁} B] {e T o : B}
    {F F₁ : e ⟶ T} (ι : F ≅ F₁) {m l x y : T ⟶ o} (i' : m ≅ x) (a : m ≅ l) (i : l ≅ y)
    {G : e ⟶ o} {Xm : F ≫ x ⟶ G} {Xl : F₁ ≫ y ⟶ G} {Am : F ≫ m ⟶ G} {Al : F₁ ≫ l ⟶ G}
    (hm : Am = F ◁ i'.hom ≫ Xm) (hl : Al = F₁ ◁ i.hom ≫ Xl)
    (h : Am = ι.hom ▷ m ≫ F₁ ◁ a.hom ≫ Al) :
    Xm = ι.hom ▷ x ≫ F₁ ◁ (i'.symm ≪≫ a ≪≫ i).hom ≫ Xl := by
  rw [← cancel_epi (F ◁ i'.hom), ← hm, h, hl, Bicategory.whisker_exchange_assoc]
  simp

/-- **The exchange from the rows.** Let two conjugate cells be, by `i`, `j` and by `i'`, `j'`,
the cells `φ` and `χ`, and let along these the values on the four rows, read at boundaries `F` and
`F₁` isomorphic to `FT`, be `Xl`, `Xl'`, `Xm` and `Xm'`. If the values on the rows agree along the
conjugating cells, then `χ` is `φ` conjugate by isomorphisms along which the values agree. -/
theorem exists_exchange_of_rows {B : Type u₁} [Bicategory.{w, v₁} B] {e T o : B}
    {F F₁ FT : e ⟶ T} (π : F ≅ FT) (π₁ : F₁ ≅ FT) {G : e ⟶ o} {m m' l l' x x' y y' : T ⟶ o}
    {K : l ⟶ l'} {L : m ⟶ m'} {φ : y ⟶ y'} {χ : x ⟶ x'}
    {Vm : FT ≫ m ⟶ G} {Vm' : FT ≫ m' ⟶ G} {Vl : FT ≫ l ⟶ G} {Vl' : FT ≫ l' ⟶ G}
    {Xm : F ≫ x ⟶ G} {Xm' : F ≫ x' ⟶ G} {Xl : F₁ ≫ y ⟶ G} {Xl' : F₁ ≫ y' ⟶ G}
    (i : l ≅ y) (j : l' ≅ y') (hK : K = i.hom ≫ φ ≫ j.inv)
    (i' : m ≅ x) (j' : m' ≅ x') (hL : L = i'.hom ≫ χ ≫ j'.inv)
    (hm : π.hom ▷ m ≫ Vm = F ◁ i'.hom ≫ Xm) (hm' : π.hom ▷ m' ≫ Vm' = F ◁ j'.hom ≫ Xm')
    (hl : π₁.hom ▷ l ≫ Vl = F₁ ◁ i.hom ≫ Xl) (hl' : π₁.hom ▷ l' ≫ Vl' = F₁ ◁ j.hom ≫ Xl')
    (a : m ≅ l) (b : m' ≅ l') (h : L ≫ b.hom = a.hom ≫ K)
    (ha : Vm = FT ◁ a.hom ≫ Vl) (hb : Vm' = FT ◁ b.hom ≫ Vl') :
    ∃ (s : x ≅ y) (t : x' ≅ y'), χ = s.hom ≫ φ ≫ t.inv ∧
      Xm = (π ≪≫ π₁.symm).hom ▷ x ≫ F₁ ◁ s.hom ≫ Xl ∧
      Xm' = (π ≪≫ π₁.symm).hom ▷ x' ≫ F₁ ◁ t.hom ≫ Xl' := by
  have key : ∀ {m l : T ⟶ o} (a : m ≅ l) {Vm : FT ≫ m ⟶ G} {Vl : FT ≫ l ⟶ G},
      Vm = FT ◁ a.hom ≫ Vl →
        π.hom ▷ m ≫ Vm = (π ≪≫ π₁.symm).hom ▷ m ≫ F₁ ◁ a.hom ≫ π₁.hom ▷ l ≫ Vl := by
    intro m l a Vm Vl h
    rw [h, Bicategory.whisker_exchange_assoc, Iso.trans_hom, Bicategory.comp_whiskerRight,
      Category.assoc, ← Bicategory.comp_whiskerRight_assoc (η := π₁.symm.hom)]
    simp
  refine ⟨i'.symm ≪≫ a ≪≫ i, j'.symm ≪≫ b ≪≫ j, ?_,
    eq_whiskerLeft_conjugate (π ≪≫ π₁.symm) i' a i hm hl (key a ha),
    eq_whiskerLeft_conjugate (π ≪≫ π₁.symm) j' b j hm' hl' (key b hb)⟩
  subst hK hL
  rw [← Iso.eq_comp_inv] at h
  rw [← cancel_epi i'.hom, ← cancel_mono j'.inv]
  simp only [Category.assoc] at h ⊢
  simp [h]

end FusionFieldTheory.Extension
