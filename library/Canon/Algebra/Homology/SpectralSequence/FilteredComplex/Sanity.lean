import Canon.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.Algebra.Category.Grp.Adjunctions

open CategoryTheory Set Topology

universe u v w

namespace ChainComplex

/-- The complex `I` with `I_n = ℤ` for every `n`, `d : I_1 → I_0` the identity and every
other differential zero. -/
def elemComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then 𝟙 _ else 0
  shape i j h := by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by simp)
  d_comp_d' i j k _ _ := by
    by_cases hij : i = 1 ∧ j = 0
    · rw [if_neg (by omega : ¬ (j = 1 ∧ k = 0)), Limits.comp_zero]
    · rw [if_neg hij, Limits.zero_comp]

/-- The filtration of `I` with `F_pI_n = I_n` for `n ≤ p` and `F_pI_n = 0` for `n > p`. -/
def elemFil : GradedModule.Filtration ℤ (fun n => elemComplex.X n) where
  piece p n := if n ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega

/-- Helper fact: `F_pI_n = I_n` for `n ≤ p`. -/
theorem mem_elemFil_of_le {p n : ℤ} (h : n ≤ p) (x : elemComplex.X n) : x ∈ elemFil.piece p n := by
  show x ∈ (if n ≤ p then ⊤ else ⊥ : Submodule ℤ (elemComplex.X n))
  rw [if_pos h]
  exact Submodule.mem_top

/-- Helper fact: `F_pI_n = 0` for `p < n`. -/
theorem eq_zero_of_mem_elemFil {p n : ℤ} (h : p < n) {x : elemComplex.X n}
    (hx : x ∈ elemFil.piece p n) : x = 0 := by
  have hx' : x ∈ (if n ≤ p then ⊤ else ⊥ : Submodule ℤ (elemComplex.X n)) := hx
  rwa [if_neg (by omega), Submodule.mem_bot] at hx'

/-- Helper fact: `d : I_1 → I_0` is the identity. -/
theorem elemComplex_d_one_zero {i j : ℤ} (hi : i = 1) (hj : j = 0) (x : elemComplex.X i) :
    (elemComplex.d i j).hom x = x := by
  show (if i = 1 ∧ j = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0 :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ).hom x = x
  rw [if_pos ⟨hi, hj⟩]
  rfl

/-- Helper fact: the differentials of `I` other than `d : I_1 → I_0` vanish. -/
theorem elemComplex_d_eq_zero {i j : ℤ} (h : ¬ (i = 1 ∧ j = 0)) : elemComplex.d i j = 0 := by
  show (if i = 1 ∧ j = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0 :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0
  rw [if_neg h]

/-- `C^1_{1,0}(I) = I_1`: every element of `I_1` has filtration `1` and boundary in `F_0I_0`. -/
theorem cyclesUpToFiltration_elem_one : elemComplex.cyclesUpToFiltration elemFil 1 1 0 = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.mem_inf.2
    ⟨mem_elemFil_of_le (by omega) _, Submodule.mem_comap.2 (mem_elemFil_of_le (by omega) _)⟩

/-- `C^2_{1,0}(I) = 0`: the boundary of a nonzero element of `I_1` is not in `F_{-1}I_0 = 0`. -/
theorem cyclesUpToFiltration_elem_two : elemComplex.cyclesUpToFiltration elemFil 2 1 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h := eq_zero_of_mem_elemFil (by omega) (Submodule.mem_comap.1 (Submodule.mem_inf.1 hx).2)
  rwa [elemComplex_d_one_zero (i := 1 + 0) (j := 1 + 0 - 1) (by omega) (by omega)] at h

/-- `C^0_{0,1}(I) = 0`: `F_0I_1 = 0`, although every element of `I_1` has boundary in `F_0I_0`. -/
theorem cyclesUpToFiltration_elem_zero_one :
    elemComplex.cyclesUpToFiltration elemFil 0 0 1 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx =>
    eq_zero_of_mem_elemFil (p := 0) (n := 0 + 1) (by omega) (Submodule.mem_inf.1 hx).1

/-- The cycles up to filtration `r` shrink as `r` grows: `C^{r+1}_{p,q} ⊆ C^r_{p,q}`. -/
theorem cyclesUpToFiltration_succ_le {R : Type u} [CommRing R]
    (A : ChainComplex (ModuleCat.{v} R) ℤ) (F : GradedModule.Filtration R (fun n => A.X n))
    (r : ℕ) (p q : ℤ) :
    A.cyclesUpToFiltration F (r + 1) p q ≤ A.cyclesUpToFiltration F r p q :=
  inf_le_inf_left _ (Submodule.comap_mono (F.mono (by omega) _))

/-- `C^∞_{1,0}(I) = 0`: no nonzero element of `F_1I_1` has boundary in every `F_{1-r}I_0`. -/
theorem limitCycles_elem : elemComplex.limitCycles elemFil 1 0 = ⊥ :=
  eq_bot_iff.2 ((iInf_le _ 1).trans cyclesUpToFiltration_elem_two.le)

/-- `C^∞_{0,0}(I) = I_0`: `F_0I_0 = I_0` and `I_0` consists of cycles. -/
theorem limitCycles_elem_zero : elemComplex.limitCycles elemFil 0 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => (Submodule.mem_iInf _).2 fun r =>
    Submodule.mem_inf.2 ⟨mem_elemFil_of_le (by omega) _, Submodule.mem_comap.2 ?_⟩
  rw [elemComplex_d_eq_zero (i := 0 + 0) (j := 0 + 0 - 1) (by omega), ModuleCat.hom_zero,
    LinearMap.zero_apply]
  exact zero_mem _

/-- `d(C^∞)_{0,0}(I) = I_0`: `I_0` is the image of `C^1_{1,0}(I) = I_1` under `d`. -/
theorem limitBoundaries_elem : elemComplex.limitBoundaries elemFil 0 0 = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 1 (Submodule.mem_map.2 ⟨x,
    Submodule.mem_inf.2 ⟨mem_elemFil_of_le (by omega) _,
      Submodule.mem_comap.2 (mem_elemFil_of_le (by omega) _)⟩,
    elemComplex_d_one_zero (by omega) (by omega) _⟩)

/-- Limit boundaries are limit cycles, `d(C^∞)_{p,q} ⊆ C^∞_{p,q}`, since `d ∘ d = 0`. -/
theorem limitBoundaries_le_limitCycles {R : Type u} [CommRing R]
    (A : ChainComplex (ModuleCat.{v} R) ℤ) (F : GradedModule.Filtration R (fun n => A.X n))
    (p q : ℤ) : A.limitBoundaries F p q ≤ A.limitCycles F p q := by
  refine iSup_le fun s => le_iInf fun r => ?_
  rintro _ ⟨a, ha, rfl⟩
  have h2 := Submodule.mem_comap.1 (Submodule.mem_inf.1 ha).2
  rw [show p + (s : ℤ) + (q - s + 1) - 1 = p + q by omega, show p + (s : ℤ) - s = p by omega]
    at h2
  refine Submodule.mem_inf.2 ⟨h2, Submodule.mem_comap.2 ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, A.d_comp_d, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  exact zero_mem _

end ChainComplex

namespace GradedModule

/-- The graded module `n ↦ ℤ^{c n}`, the cellular chains (or cochains) of a CW complex
with `c n` cells in dimension `n`. -/
abbrev CellModule (c : ℤ → ℕ) (n : ℤ) : Type := Fin (c n) → ℤ

/-- `F_pC_n = C_n` for `n ≤ p + k` and `0` otherwise. For `k = 0` this is the skeletal
filtration `F_pC_n = C_n(X^p)` of cellular chains. -/
def cellFil (c : ℤ → ℕ) (k : ℤ) : Filtration ℤ (CellModule c) where
  piece p n := if n ≤ p + k then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega

/-- The filtration with `F_pC = C` for every `p`. -/
def topFil (c : ℤ → ℕ) : Filtration ℤ (CellModule c) where
  piece _ _ := ⊤
  mono _ _ _ _ := le_rfl

/-- The decreasing filtration `F^pC^n = C^n` for `p ≤ n + k` and `0` otherwise. For
`k = 0` these are the cellular cochains vanishing on the `(p-1)`-skeleton. -/
def cellCoFil (c : ℤ → ℕ) (k : ℤ) : DecreasingFiltration ℤ (CellModule c) where
  piece p n := if p ≤ n + k then ⊤ else ⊥
  anti p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega

/-- The decreasing filtration with `F^pC = C` for every `p`. -/
def topCoFil (c : ℤ → ℕ) : DecreasingFiltration ℤ (CellModule c) where
  piece _ _ := ⊤
  anti _ _ _ _ := le_rfl

/-- The skeletal filtration of the cellular chains of a CW complex (no cells in negative
dimension) is canonically bounded. -/
theorem cellFil_isCanonicallyBounded (c : ℤ → ℕ) (hc : ∀ n < 0, c n = 0) :
    (cellFil c 0).IsCanonicallyBounded := by
  refine ⟨fun n => (Submodule.eq_bot_iff _).2 fun x hx => ?_, fun n => by
    simp only [cellFil, add_zero, Std.le_refl, ↓reduceIte]⟩
  by_cases hn : n ≤ -1
  · exact funext fun i => absurd i.isLt (by have := hc n (by omega); omega)
  · have hx' : x ∈ (if n ≤ -1 + 0 then ⊤ else ⊥ : Submodule ℤ (CellModule c n)) := hx
    rw [if_neg (by omega), Submodule.mem_bot] at hx'
    exact hx'

/-- The filtration with `F_pC = C` for all `p` is not canonically bounded when there is a 0-cell:
`F_{-1}C_0 ≠ 0`. -/
theorem topFil_not_isCanonicallyBounded (c : ℤ → ℕ) (hc : c 0 ≠ 0) :
    ¬ (topFil c).IsCanonicallyBounded := by
  intro h
  have h1 : (fun _ => 1 : CellModule c 0) ∈ (topFil c).piece (-1) 0 := Submodule.mem_top
  rw [h.1 0, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 ⟨0, Nat.pos_of_ne_zero hc⟩)

/-- The skeletal filtration shifted by one, `F_pC_n = C_n` for `n ≤ p - 1`, is not canonically
bounded when there is a 0-cell: `F_0C_0 = 0`. -/
theorem cellFil_shift_not_isCanonicallyBounded (c : ℤ → ℕ) (hc : c 0 ≠ 0) :
    ¬ (cellFil c (-1)).IsCanonicallyBounded := by
  intro h
  have h1 : (fun _ => 1 : CellModule c 0) ∈ (cellFil c (-1)).piece 0 0 := by
    rw [h.2 0]; exact Submodule.mem_top
  have h2 : (fun _ => 1 : CellModule c 0) ∈
      (if (0 : ℤ) ≤ 0 + -1 then ⊤ else ⊥ : Submodule ℤ (CellModule c 0)) := h1
  rw [if_neg (by omega), Submodule.mem_bot] at h2
  exact one_ne_zero (congrFun h2 ⟨0, Nat.pos_of_ne_zero hc⟩)

/-- The filtration of the cellular cochains of a CW complex (no cells in negative dimension) by
vanishing on skeleta is canonically bounded. -/
theorem cellCoFil_isCanonicallyBoundedDecreasing (c : ℤ → ℕ) (hc : ∀ n < 0, c n = 0) :
    (cellCoFil c 0).IsCanonicallyBounded := by
  refine ⟨fun n => ?_, fun n => show (if n + 1 ≤ n + 0 then ⊤ else ⊥ :
    Submodule ℤ (CellModule c n)) = ⊥ from if_neg (by omega)⟩
  by_cases hn : 0 ≤ n + 0
  · exact show (if (0 : ℤ) ≤ n + 0 then ⊤ else ⊥ : Submodule ℤ (CellModule c n)) = ⊤ from
      if_pos hn
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [show x = 0 from funext fun i => absurd i.isLt (by have := hc n (by omega); omega)]
    exact zero_mem _

/-- The decreasing filtration with `F^pC = C` for all `p` is not canonically bounded when there
is a 0-cell: `F^1C^0 ≠ 0`. -/
theorem top_not_isCanonicallyBoundedDecreasing (c : ℤ → ℕ) (hc : c 0 ≠ 0) :
    ¬ (topCoFil c).IsCanonicallyBounded := by
  intro h
  have h1 : (fun _ => 1 : CellModule c 0) ∈ (⊤ : Submodule ℤ (CellModule c 0)) :=
    Submodule.mem_top
  have h2 : (⊤ : Submodule ℤ (CellModule c 0)) = ⊥ := h.2 0
  rw [h2, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 ⟨0, Nat.pos_of_ne_zero hc⟩)

/-- The cochain filtration shifted by one, `F^pC^n = C^n` for `p ≤ n + 1`, is not canonically
bounded when there is a 0-cell: `F^1C^0 = C^0 ≠ 0`. -/
theorem cellCoFil_shift_not_isCanonicallyBoundedDecreasing (c : ℤ → ℕ) (hc : c 0 ≠ 0) :
    ¬ (cellCoFil c 1).IsCanonicallyBounded := by
  intro h
  have h1 : (fun _ => 1 : CellModule c 0) ∈ (cellCoFil c 1).piece (0 + 1) 0 := by
    show _ ∈ (if (0 : ℤ) + 1 ≤ 0 + 1 then ⊤ else ⊥ : Submodule ℤ (CellModule c 0))
    rw [if_pos (by omega)]; exact Submodule.mem_top
  rw [h.2 0, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 ⟨0, Nat.pos_of_ne_zero hc⟩)

end GradedModule

namespace Topology.CWSpace

variable {E : Type u} {B : Type w} [TopologicalSpace E] [TopologicalSpace B] [CWSpace B]

/-- If the `p`-skeleton is all of `B`, the skeletal filtration is everything in filtration `p`:
`F_{p,n-p} = G_n(E)`. -/
theorem skeletalFiltration_piece_eq_top (G : ℤ → TopCat.{u} ⥤ AddCommGrpCat.{v}) (f : C(E, B))
    (p : ℕ) (n : ℤ) (h : (RelCWComplex.skeleton (univ : Set B) p : Set B) = univ) :
    (skeletalFiltration G f).piece p n = ⊤ := by
  have hs : ∀ e : E,
      e ∈ f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) (((p : ℤ) + 1).toNat : ℕ∞) : Set B) := by
    intro e
    have he : f e ∈ (RelCWComplex.skeleton (univ : Set B) p : Set B) := by
      rw [h]; exact mem_univ _
    have hp : (((p : ℤ) + 1).toNat : ℕ∞) = (p : ℕ∞) + 1 := by
      rw [show ((p : ℤ) + 1).toNat = p + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [mem_preimage, hp]
    exact he
  refine eq_top_iff.2 fun y _ => LinearMap.mem_range.2 ⟨((G n).map (TopCat.ofHom
    ⟨fun e => ⟨e, hs e⟩, Continuous.subtype_mk continuous_id hs⟩)).hom y, ?_⟩
  simp only [AddMonoidHom.coe_toIntLinearMap]
  rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← CategoryTheory.Functor.map_comp]
  calc _ = ((G n).map (𝟙 (TopCat.of E))).hom y := rfl
    _ = y := by rw [CategoryTheory.Functor.map_id]; rfl

/-- If `G_n` vanishes on the empty space, the skeletal filtration vanishes in filtration `-1`:
`F_{-1,n+1} = 0`, as `B^{-1} = ∅`. -/
theorem skeletalFiltration_piece_neg_one (G : ℤ → TopCat.{u} ⥤ AddCommGrpCat.{v}) (f : C(E, B))
    (n : ℤ) (hG : ∀ X : TopCat.{u}, IsEmpty X → Subsingleton ((G n).obj X)) :
    (skeletalFiltration G f).piece (-1) n = ⊥ := by
  have he : IsEmpty
      (f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) (((-1 : ℤ) + 1).toNat : ℕ∞) : Set B)) :=
    ⟨fun x => by
      simpa only [Int.reduceNeg, neg_add_cancel, Int.toNat_zero, CharP.cast_eq_zero,
        CWComplex.skeletonLT_zero_eq_empty, preimage_empty, Int.reduceAdd, mem_empty_iff_false]
        using x.2⟩
  have := hG (TopCat.of _) he
  refine eq_bot_iff.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
  rw [Subsingleton.elim x 0, map_zero]
  exact zero_mem _

/-- The one-point space as a CW complex with a single 0-cell. -/
instance : CWSpace PUnit.{1} where
  toT2Space := inferInstance
  toCWComplex := CWComplex.ofDiscreteTopology

/-- `G_n` is the free abelian group on the points of a space, for every `n`. -/
abbrev freePoints : ℤ → TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  fun _ => forget TopCat ⋙ AddCommGrpCat.free

/-- Helper fact: the `0`-skeleton of the point is the point. -/
theorem punit_skeleton_zero :
    (RelCWComplex.skeleton (univ : Set PUnit.{1}) ((0 : ℕ) : ℕ∞) : Set PUnit.{1}) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ (univ : Set PUnit.{1}) := mem_univ x
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set PUnit.{1}))] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨m, j, hj⟩ := hx
  cases m with
  | zero => exact CWComplex.mem_skeleton_iff.2 ⟨0, le_rfl, j, hj⟩
  | succ m => exact PEmpty.elim j

/-- For `f = id` on the one-point CW complex and `G_n` the free abelian group on the points, the
skeletal filtration of `G_0(pt) = ℤ` jumps from `F_{-1} = 0` to `F_0 = ℤ`. -/
theorem skeletalFiltration_punit :
    (skeletalFiltration freePoints (ContinuousMap.id PUnit.{1})).piece (-1) 0 = ⊥ ∧
      (skeletalFiltration freePoints (ContinuousMap.id PUnit.{1})).piece 0 0 = ⊤ ∧
      (⊥ : Submodule ℤ ((freePoints 0).obj (TopCat.of PUnit.{1}))) ≠ ⊤ := by
  refine ⟨skeletalFiltration_piece_neg_one _ _ 0 fun X hX =>
    inferInstanceAs (Subsingleton (FreeAbelianGroup X)), ?_, ?_⟩
  · have h := skeletalFiltration_piece_eq_top freePoints (ContinuousMap.id PUnit.{1}) 0 0
      punit_skeleton_zero
    rwa [Nat.cast_zero] at h
  · have : Nontrivial ((freePoints 0).obj (TopCat.of PUnit.{1})) :=
      inferInstanceAs (Nontrivial (FreeAbelianGroup PUnit.{1}))
    exact bot_ne_top

end Topology.CWSpace

