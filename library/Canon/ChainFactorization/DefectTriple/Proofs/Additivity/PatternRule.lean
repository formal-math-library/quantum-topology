import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMix
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRestrict
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CellPattern
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction

/-!
# Little discs at the occupied cells of patterns

Over a map of patterns a family of discs is a row grid when all radii are equal, each coordinate
of a centre depends only on the edge in that direction of the cell, and cells whose targets share
an edge are spaced along their own edges. Row grids are a rule for little discs over patterns; it
allows the discs of partial grids, and over all cells the products of configurations of intervals.

## Main definitions

* `Canon.RectilinearFamily.IsRowGrid`
* `Canon.LittleDiscs.DiscRule.rowGrid`
* `Canon.PartialGrid.toPatternPart`

## Main results

* `Canon.DiscAlgebra.exists_patternSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {n l : ℕ}

namespace RectilinearFamily

variable {P Q R : CellPattern n}

/-- The edge in a direction of an occupied cell. -/
abbrev rowOf (P : CellPattern n) (s : Fin P.size.card) (i : Fin n) : Fin (P.index i).len :=
  finPiFinEquiv.symm (P.cell s) i

/-- A family over a map of patterns with one radius, each coordinate given by the edge in its
direction, and spaced along the edges within one edge of the target. -/
structure IsRowGrid (f : P ⟶ Q) (φ : RectilinearFamily n P.size Q.size l) : Prop where
  map_eq : φ.map = f.map
  radius_eq : ∀ s s' x, φ.map.toFun s ≠ none → φ.map.toFun s' ≠ none →
    φ.radius s x = φ.radius s' x
  centre_eq : ∀ s s' i x, φ.map.toFun s ≠ none → φ.map.toFun s' ≠ none →
    rowOf P s i = rowOf P s' i → φ.centre s x i = φ.centre s' x i
  spaced : ∀ s s' t t' i x, φ.map.toFun s = some t → φ.map.toFun s' = some t' →
    rowOf Q t i = rowOf Q t' i → rowOf P s i < rowOf P s' i →
    φ.centre s x i + 2 * φ.radius s x ≤ φ.centre s' x i

variable {f : P ⟶ Q} {g : Q ⟶ R} {φ : RectilinearFamily n P.size Q.size l}
  {ψ : RectilinearFamily n Q.size R.size l}

theorem IsRowGrid.covers (hφ : φ.IsRowGrid f) {s t} (h : φ.map.toFun s = some t) (i : Fin n) :
    SegalGamma.Covers (f.base i) (rowOf Q t i) (rowOf P s i) :=
  (SegalGamma.ofSimplicesHom_eq_some_iff f.base _ _).1
    (CellPattern.ofSimplicesHom_cell f (hφ.map_eq ▸ h)) i

theorem isRowGrid_id (P : CellPattern n) (l : ℕ) :
    (RectilinearFamily.id n P.size l).IsRowGrid (𝟙 P) where
  map_eq := rfl
  radius_eq _ _ _ _ _ := rfl
  centre_eq _ _ _ _ _ _ _ := rfl
  spaced s s' t t' i x h h' e hlt := by
    obtain rfl : s = t := Option.some.inj h
    obtain rfl : s' = t' := Option.some.inj h'
    exact absurd e hlt.ne

theorem IsRowGrid.comp (hφ : φ.IsRowGrid f) (hψ : ψ.IsRowGrid g) :
    (φ.comp ψ).IsRowGrid (f ≫ g) where
  map_eq := by
    show φ.map ≫ ψ.map = f.map ≫ g.map
    rw [hφ.map_eq, hψ.map_eq]
  radius_eq s s' x h h' := by
    obtain ⟨γ, δ, hs, hγ⟩ := exists_of_comp_ne_none h
    obtain ⟨γ', δ', hs', hγ'⟩ := exists_of_comp_ne_none h'
    simp only [RectilinearFamily.comp, compRadius, hs, hs', hγ, hγ', Option.elim_some,
      ContinuousMap.mul_apply]
    rw [hψ.radius_eq γ γ' x (by simp [hγ]) (by simp [hγ']),
      hφ.radius_eq s s' x (by simp [hs]) (by simp [hs'])]
  centre_eq s s' i x h h' e := by
    obtain ⟨γ, δ, hs, hγ⟩ := exists_of_comp_ne_none h
    obtain ⟨γ', δ', hs', hγ'⟩ := exists_of_comp_ne_none h'
    simp only [RectilinearFamily.comp, compCentre, hs, hs', hγ, hγ', Option.elim_some,
      ContinuousMap.add_apply, ContinuousMap.coe_smul', Pi.smul_apply', PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have eγ : rowOf Q γ i = rowOf Q γ' i := (hφ.covers hs i).unique (e ▸ hφ.covers hs' i)
    rw [hψ.centre_eq γ γ' i x (by simp [hγ]) (by simp [hγ']) eγ,
      hψ.radius_eq γ γ' x (by simp [hγ]) (by simp [hγ']),
      hφ.centre_eq s s' i x (by simp [hs]) (by simp [hs']) e]
  spaced s s' δ δ' i x h h' eδ hlt := by
    obtain ⟨γ, -, hs, -⟩ := exists_of_comp_ne_none (f := φ) (g := ψ) (i := s)
      (show (φ.comp ψ).map.toFun s ≠ none by simp [h])
    obtain ⟨γ', -, hs', -⟩ := exists_of_comp_ne_none (f := φ) (g := ψ) (i := s')
      (show (φ.comp ψ).map.toFun s' ≠ none by simp [h'])
    have hδ : ψ.map.toFun γ = some δ := by
      refine Eq.trans ?_ h
      exact (congrArg (fun o ↦ Option.bind o ψ.map.toFun) hs).symm
    have hδ' : ψ.map.toFun γ' = some δ' := by
      refine Eq.trans ?_ h'
      exact (congrArg (fun o ↦ Option.bind o ψ.map.toFun) hs').symm
    simp only [RectilinearFamily.comp, compCentre, compRadius, hs, hs', hδ, hδ', Option.elim_some,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_smul', Pi.smul_apply',
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hR : ψ.radius γ x = ψ.radius γ' x :=
      hψ.radius_eq γ γ' x (by simp [hδ]) (by simp [hδ'])
    have hr : φ.radius s x = φ.radius s' x :=
      hφ.radius_eq s s' x (by simp [hs]) (by simp [hs'])
    have hpos := ψ.radius_pos γ x
    rcases lt_trichotomy (rowOf Q γ i) (rowOf Q γ' i) with hγlt | eγ | hγgt
    · have h₁ := hψ.spaced γ γ' δ δ' i x hδ hδ' eδ hγlt
      have h₂ := abs_centre_le φ s (by simp [hs]) x i
      have h₃ := abs_centre_le φ s' (by simp [hs']) x i
      rw [← hR]
      nlinarith [le_abs_self (φ.centre s x i), neg_le_abs (φ.centre s' x i)]
    · have h₁ := hφ.spaced s s' γ γ' i x hs hs' eγ hlt
      rw [hψ.centre_eq γ γ' i x (by simp [hδ]) (by simp [hδ']) eγ, ← hR]
      nlinarith
    · have h₁ := hφ.covers hs i
      have h₂ := hφ.covers hs' i
      have h₃ : (((f.base i).toOrderHom (rowOf Q γ' i).succ : Fin _) : ℕ) ≤
          (f.base i).toOrderHom (rowOf Q γ i).castSucc :=
        Fin.le_def.1 ((f.base i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 hγgt))
      have := Fin.lt_def.1 hlt
      have := h₁.1
      have := h₂.2
      omega

/-- The discs at the occupied cells of a family on all cells. -/
def restrictCells (f : P ⟶ Q)
    (φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj (op P.index))
      ((SegalGamma.ofSimplices n).obj (op Q.index)) l)
    (hφ : φ.map = SegalGamma.ofSimplicesHom f.base) :
    RectilinearFamily n P.size Q.size l where
  map := f.map
  centre s := φ.centre (P.cell s)
  radius s := φ.radius (P.cell s)
  radius_pos s x := φ.radius_pos _ x
  inside s x h := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    exact φ.inside _ x (by
      rw [hφ]
      exact ne_of_eq_of_ne (CellPattern.ofSimplicesHom_cell f ht) (Option.some_ne_none _))
  separated s s' x hne h e := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    refine φ.separated _ _ x (fun hc ↦ hne (P.cell_injective hc)) ?_ ?_
    · rw [hφ]
      exact ne_of_eq_of_ne (CellPattern.ofSimplicesHom_cell f ht) (Option.some_ne_none _)
    · rw [hφ]
      exact (CellPattern.ofSimplicesHom_cell f ht).trans
        (CellPattern.ofSimplicesHom_cell f (e.symm.trans ht)).symm
  centre_of_none s h := φ.centre_of_none _ (by
    rw [hφ]
    by_contra hne
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨t, ht, -⟩ := CellPattern.exists_map_eq_some f hγ
    rw [h] at ht
    cases ht)
  radius_of_none s h := φ.radius_of_none _ (by
    rw [hφ]
    by_contra hne
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨t, ht, -⟩ := CellPattern.exists_map_eq_some f hγ
    rw [h] at ht
    cases ht)
  radius_of_dim_zero h s := φ.radius_of_dim_zero h _

theorem isRowGrid_restrictCells (f : P ⟶ Q)
    {φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj (op P.index))
      ((SegalGamma.ofSimplices n).obj (op Q.index)) l}
    (hφ : φ.IsGrid (A := op P.index) (B := op Q.index) f.base.op) :
    (restrictCells f φ hφ.map_eq).IsRowGrid f := by
  have hne : ∀ s, f.map.toFun s ≠ none → φ.map.toFun (P.cell s) ≠ none := fun s h ↦ by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    rw [hφ.map_eq]
    exact ne_of_eq_of_ne (CellPattern.ofSimplicesHom_cell f ht) (Option.some_ne_none _)
  refine { map_eq := rfl, radius_eq := fun s s' x h h' ↦ ?_,
           centre_eq := fun s s' i x h h' e ↦ ?_,
           spaced := fun s s' t t' i x h h' e hlt ↦ ?_ }
  · exact hφ.radius_eq _ _ x (hne s h) (hne s' h')
  · exact hφ.centre_eq _ _ i x (hne s h) (hne s' h') e
  · refine hφ.spaced _ _ (Q.cell t) (Q.cell t') i x ?_ ?_ e hlt
    · rw [hφ.map_eq]; exact CellPattern.ofSimplicesHom_cell f h
    · rw [hφ.map_eq]; exact CellPattern.ofSimplicesHom_cell f h'

/-- Row grids over one map mix linearly. -/
theorem exists_mix_isRowGrid {φ φ' : RectilinearFamily n P.size Q.size 0}
    (h : φ.IsRowGrid f) (h' : φ'.IsRowGrid f) (t : unitInterval) :
    ∃ χ : RectilinearFamily n P.size Q.size 0, χ.IsRowGrid f ∧ ∀ i s,
      χ.centre i s = (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s ∧
        χ.radius i s = (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s := by
  have hm : φ'.map = φ.map := h'.map_eq.trans h.map_eq.symm
  obtain ⟨χ, hχ, hv⟩ := exists_mix φ φ' hm (fun s s' hne hs e x ↦ by
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 hs
    have hγ' := e.symm.trans hγ
    obtain ⟨i, hi⟩ : ∃ i, rowOf P s i ≠ rowOf P s' i := by
      by_contra hc
      push Not at hc
      exact hne (P.cell_injective (finPiFinEquiv.symm.injective (funext hc)))
    have hr := h.radius_eq s s' x hs (e ▸ hs)
    have hr' := h'.radius_eq s s' x (hm ▸ hs) (hm ▸ e ▸ hs)
    refine ⟨i, ?_⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have a₁ := h.spaced s s' γ γ i x hγ hγ' rfl hlt
      have a₂ := h'.spaced s s' γ γ i x (hm ▸ hγ) (hm ▸ hγ') rfl hlt
      left
      constructor <;> unfold Before <;> linarith
    · have a₁ := h.spaced s' s γ γ i x hγ' hγ rfl hgt
      have a₂ := h'.spaced s' s γ γ i x (hm ▸ hγ') (hm ▸ hγ) rfl hgt
      right
      constructor <;> unfold Before <;> linarith) t
  refine ⟨χ, ?_, hv⟩
  refine { map_eq := hχ.trans h.map_eq, radius_eq := fun s s' x hs hs' ↦ ?_,
           centre_eq := fun s s' i x hs hs' e ↦ ?_,
           spaced := fun s s' γ γ' i x hs hs' e hlt ↦ ?_ }
  · rw [hχ] at hs hs'
    rw [(hv s x).2, (hv s' x).2, h.radius_eq s s' x hs hs',
      h'.radius_eq s s' x (hm ▸ hs) (hm ▸ hs')]
  · rw [hχ] at hs hs'
    rw [(hv s x).1, (hv s' x).1]
    simp only [PiLp.add_apply, PiLp.smul_apply]
    rw [h.centre_eq s s' i x hs hs' e, h'.centre_eq s s' i x (hm ▸ hs) (hm ▸ hs') e]
  · rw [hχ] at hs hs'
    have a₁ := h.spaced s s' γ γ' i x hs hs' e hlt
    have a₂ := h'.spaced s s' γ γ' i x (hm ▸ hs) (hm ▸ hs') e hlt
    rw [(hv s x).1, (hv s x).2, (hv s' x).1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [t.2.1, t.2.2]

end RectilinearFamily

namespace LittleDiscs.DiscRule

/-- **Row grids** are a rule over patterns. -/
noncomputable def rowGrid (n : ℕ) : DiscRule n (CellPattern.occupied n) where
  Allowed f φ := φ.IsRowGrid f
  map_eq h := h.map_eq
  id_mem A := RectilinearFamily.isRowGrid_id A 0
  comp_mem h h' := h.comp h'
  mix_mem h h' t := RectilinearFamily.exists_mix_isRowGrid h h' t
  exists_mem {A B} f :=
    let ⟨_, hφ⟩ := RectilinearFamily.exists_isGrid (A := op A.index) (B := op B.index) f.base.op 0
    ⟨_, RectilinearFamily.isRowGrid_restrictCells f hφ⟩

/-- Products of configurations of intervals in the part of row grids over all cells. -/
noncomputable def gridToRowGrid (n : ℕ) :
    ((grid n).part : SSet.{0}) ⟶ ((rowGrid n).part : SSet.{0}) :=
  (rowGrid n).partMap (grid n) (CellPattern.full n) (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact
      { map_eq := h.map_eq
        radius_eq := h.radius_eq
        centre_eq := h.centre_eq
        spaced := h.spaced }

theorem gridToRowGrid_base :
    gridToRowGrid n ≫ (rowGrid n).partBase = (grid n).partBase ≫ nerveMap (CellPattern.full n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem gridToRowGrid_discs :
    gridToRowGrid n ≫ (rowGrid n).partDiscs = (grid n).partDiscs :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end LittleDiscs.DiscRule

/-- The members of a row grid are row grids. -/
theorem RectilinearFamily.IsRowGrid.isFamily {P Q : CellPattern n} {f : P ⟶ Q}
    {φ : RectilinearFamily n P.size Q.size l} (h : φ.IsRowGrid f) :
    (LittleDiscs.DiscRule.rowGrid n).IsFamily f φ := fun x ↦
  { map_eq := h.map_eq
    radius_eq := fun s s' _ ↦ h.radius_eq s s' x
    centre_eq := fun s s' i _ ↦ h.centre_eq s s' i x
    spaced := fun s s' t t' i _ ↦ h.spaced s s' t t' i x }

namespace PartialGrid

open LittleDiscs

/-- The family of a nesting of partial grids is a row grid over its map of patterns. -/
theorem isRowGrid_family {X Y : PartialGrid n} (f : X ⟶ Y) (l : ℕ) :
    (family f l).IsRowGrid ((toPattern n).map f) where
  map_eq := rfl
  radius_eq s s' x h h' := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 h'
    change (occupiedMap f).toFun _ = _ at ht ht'
    simp only [family, ht, ht']
    rfl
  centre_eq s s' i x h h' e := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 h'
    change (occupiedMap f).toFun _ = _ at ht ht'
    have e' : finPiFinEquiv.symm (X.cell s) i = finPiFinEquiv.symm (X.cell s') i := e
    have eγ : finPiFinEquiv.symm (Y.cell t) i = finPiFinEquiv.symm (Y.cell t') i :=
      ((SegalGamma.ofSimplicesHom_eq_some_iff f.1 _ _).1
          ((occupiedMap_eq_some_iff f s t).1 ht) i).unique
        (e' ▸ (SegalGamma.ofSimplicesHom_eq_some_iff f.1 _ _).1
          ((occupiedMap_eq_some_iff f s' t').1 ht') i)
    simp only [family, ht, ht', centre, Option.elim, ContinuousMap.const_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    exact congrArg₂ (fun u v ↦ Y.radius⁻¹ * (u - v)) (congrArg (X.coord i) e)
      (congrArg (Y.coord i) eγ)
  spaced s s' t t' i x h h' e hlt := by
    change (occupiedMap f).toFun _ = _ at h h'
    have hn : n ≠ 0 := by rintro rfl; exact i.elim0
    simp only [family, h, h', hn, if_false, Option.elim, ContinuousMap.const_apply, centre,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have := X.spaced i _ _ hlt
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc, ← add_div,
      div_le_div_iff_of_pos_right Y.radius_pos]
    have hY : Y.coord i (finPiFinEquiv.symm (Y.cell t) i) =
        Y.coord i (finPiFinEquiv.symm (Y.cell t') i) := congrArg (Y.coord i) e
    have key : ∀ a b c d : ℝ, a + 2 * X.radius ≤ b → c = d → a - c + 2 * X.radius ≤ b - d :=
      fun _ _ _ _ _ _ ↦ by linarith
    exact key _ _ _ _ this hY

/-- Chains of partial grids in the part of row grids. -/
noncomputable def toPatternPart (n : ℕ) :
    CategoryTheory.nerve (PartialGrid n) ⟶ ((DiscRule.rowGrid n).part : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (toLittleDiscs n).ofNerve (nerveMap (toPattern n))) (by
    rintro m _ ⟨c, rfl⟩
    refine ⟨fun _ ↦ rfl, fun a b hab L p ↦ ?_⟩
    exact DiscRule.maps_congr (DiscRule.rowGrid n) (hX := rfl) (hY := rfl) rfl rfl
      (heq_of_eq (congrArg (fun h ↦ (toPattern n).map ((c : ComposableArrows _ m.unop.len).map h))
        (Subsingleton.elim _ _))) rfl rfl HEq.rfl
      (isRowGrid_family _ L.unop.len).isFamily)

theorem toPatternPart_base :
    toPatternPart n ≫ (DiscRule.rowGrid n).partBase = nerveMap (toPattern n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem toPatternPart_discs :
    toPatternPart n ≫ (DiscRule.rowGrid n).partDiscs = (toLittleDiscs n).ofNerve :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end PartialGrid

namespace DiscAlgebra

open LittleDiscs

variable {S : SymmetricMonoidalQuasicategory.{u}}

/-- An algebra over little discs gives a section over patterns which inverts inert maps, is the
algebra on partial grids, and on all cells is every iterated algebra to which it restricts. -/
theorem exists_patternSection (D : DiscAlgebra n S) :
    ∃ a : NerveSection (nerveMap (CellPattern.occupied n)) S.diagram,
      (∀ e : ComposableArrows (CellPattern n) 1,
        SegalGamma.IsInert ((CellPattern.occupied n).map e.hom) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) e))) ∧
      (D.toSection.pullback (PartialGrid.toLittleDiscs n).ofNerve).IsEquivalentTo
        (fun {m} c ↦ a.app ((nerveMap (PartialGrid.toPattern n)).app m c)) ∧
      ∀ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), D.RestrictsTo A →
        (a.pullback (nerveMap (CellPattern.full n))).IsEquivalentTo fun {m} x ↦
          (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) x) := by
  obtain ⟨s, hs⟩ := (DiscRule.rowGrid n).exists_lift (𝟙 (CategoryTheory.nerve (CellPattern n)))
  obtain ⟨a, ha⟩ := D.exists_ruleSection (R := DiscRule.rowGrid n) (𝟙 _) s hs
  let a' : NerveSection (nerveMap (CellPattern.occupied n)) S.diagram := a
  have hF := S.isQuasicategory
  refine ⟨a', fun e he ↦ D.isEquivalenceEdge_ruleSection s hs a' ha e he, ?_, fun A hA ↦ ?_⟩
  · let p : CategoryTheory.nerve (PartialGrid n) ⟶ CategoryTheory.nerve (CellPattern n) :=
      nerveMap (PartialGrid.toPattern n)
    obtain ⟨b, hb⟩ := D.exists_ruleSection (R := DiscRule.rowGrid n) p
      (PartialGrid.toPatternPart n) PartialGrid.toPatternPart_base
    have h := D.isEquivalentTo_of_lifts (PartialGrid.toPatternPart n) (p ≫ s)
      PartialGrid.toPatternPart_base (by rw [Category.assoc, hs, Category.comp_id])
      b (a.pullback p) hb fun x ↦ ha _
    refine NerveSection.IsEquivalentTo.congr (h := h) (p := p ≫ nerveMap (CellPattern.occupied n)) ?_ (fun c ↦ (hb c).trans ?_)
      fun c ↦ HEq.rfl
    · exact (congrArg (p ≫ ·) rfl).trans (((DiscRule.rowGrid n).comp_part_toGamma _
        PartialGrid.toPatternPart_base).symm.trans
          (congrArg (· ≫ LittleDiscs.toGamma n) PartialGrid.toPatternPart_discs))
    · exact NerveSection.app_congr_heq D.toSection
        (ConcreteCategory.congr_hom (NatTrans.congr_app PartialGrid.toPatternPart_discs _) c)
  · let p : CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ⟶ CategoryTheory.nerve (CellPattern n) :=
      nerveMap (CellPattern.full n)
    obtain ⟨g, hg⟩ := (DiscRule.grid n).exists_lift
      (𝟙 (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ))
    obtain ⟨b, hb⟩ := D.exists_ruleSection (R := DiscRule.grid n) (𝟙 _) g hg
    have hb' := D.isEquivalentTo_of_restrictsTo_grid g hg b hb hA
    have hl : (g ≫ DiscRule.gridToRowGrid n) ≫ (DiscRule.rowGrid n).partBase = p := by
      rw [Category.assoc, DiscRule.gridToRowGrid_base, ← Category.assoc, hg, Category.id_comp]
    obtain ⟨c, hc⟩ := D.exists_ruleSection (R := DiscRule.rowGrid n) p
      (g ≫ DiscRule.gridToRowGrid n) hl
    have h := D.isEquivalentTo_of_lifts (p ≫ s) (g ≫ DiscRule.gridToRowGrid n)
      (by rw [Category.assoc, hs, Category.comp_id]) hl (a.pullback p) c (fun x ↦ ha _) hc
    refine NerveSection.IsEquivalentTo.trans hF (t := c) h ?_
    refine NerveSection.IsEquivalentTo.congr (h := hb') (Category.id_comp _)
      (fun x ↦ (hb x).trans (HEq.trans ?_ (hc x).symm)) fun x ↦ HEq.rfl
    exact NerveSection.app_congr_heq D.toSection (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (g ≫ ·) DiscRule.gridToRowGrid_discs).symm.trans (Category.assoc _ _ _).symm) _) x)

end DiscAlgebra

end Canon
