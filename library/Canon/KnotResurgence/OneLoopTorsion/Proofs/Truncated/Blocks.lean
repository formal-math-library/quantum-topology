/-
The blocks of the matching and of the map from the spine.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.ChainMap
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Matching
import Canon.Lemmas.SpineCalculus.AdjointDet
import Canon.Lemmas.Torsion.Matching

/-!
# The matching in the twisted chains of the truncated triangulation

The simplices of the subdivided truncated triangulation with their three coefficients are those
kept, as many as the cells of the spine, and the matched ones.  The map from the spine vanishes at
the lower simplices and is invertible on those kept, by matrices of the adjoint action, and the
boundary between matched simplices is triangular for the rank of the matching.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.chainSplit`: the splitting of the indices.

## Main results

* `SpineCalculus.OneLoop.Truncated.inclMatrix_chainSplit_lower`: the lower rows vanish.
* `SpineCalculus.OneLoop.Truncated.det_inclMatrix_kept_sq`: the kept blocks.
* `SpineCalculus.OneLoop.Truncated.det_twistedBoundary_matched_sq`: the matched blocks.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  (h : T.IsOrientedIdeal) (V : VertexLift T)

/-- The matrices that carry coefficients have determinant one. -/
theorem det_corr (D : Dims) (x : Flag T) : (corr hI γ ρ D x).det = 1 :=
  det_adjointPSL _

/-- The cells of the spine with three coefficients are the kept simplices with three. -/
def spineKept : ∀ n, SpineIndex T n ≃ Kept T n × Fin 3
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | 2 => Equiv.refl _
  | _ + 3 =>
    ⟨fun z => (z : Empty).elim, fun z => (z.1 : Empty).elim, fun z => (z : Empty).elim,
      fun z => (z.1 : Empty).elim⟩

/-- The simplices as kept, lower and upper ones. -/
def simplexSplit (n : ℕ) :
    Kept T n ⊕ (Pair T (n + 1) ⊕ Pair T n) ≃ (triangulation hI).Simplex n :=
  (matchingEquiv h n).trans (simplexEquiv T n)

/-- The indices of the twisted chains as those of the spine, lower and upper ones. -/
def chainSplit (n : ℕ) :
    SpineIndex T n ⊕ ((Pair T (n + 1) × Fin 3) ⊕ (Pair T n × Fin 3)) ≃
      (triangulation hI).Simplex n × Fin 3 :=
  (((spineKept n).sumCongr (Equiv.sumProdDistrib _ _ _).symm).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans ((simplexSplit hI h n).prodCongr (Equiv.refl _))

/-- No pair has its upper simplex in dimension zero. -/
instance isEmpty_pair : IsEmpty (Pair T 0) :=
  ⟨fun x => by
    rcases x with ⟨a, ha⟩ | z
    · have := (toggle_allChains _ a.1.code_mem).1 ha
      rw [Shape.length_code] at this
      omega
    · exact (z : Empty).elim⟩

/-- The value of a chain at a simplex. -/
theorem chainHom_apply {n : ℕ} (c : Shape n) (x : Flag T) (u : Fin 3 → ℂ) (a : Cell T n)
    (i : Fin 3) :
    chainHom hI γ ρ c x u (simplexEquiv T n a, i) =
      open Classical in if a = cellAt c x then (corr hI γ ρ (c.1 0) x *ᵥ u) i else 0 := by
  classical
  show (if a.support = (cellAt c x).support then _ else 0) = _
  by_cases ha : a = cellAt c x
  · rw [if_pos ha, if_pos (by rw [ha])]
  · rw [if_neg ha, if_neg fun e => ha (eq_of_support_eq e)]

/-- A chain vanishes at a simplex of another list. -/
theorem chainHom_apply_of_code_ne {n : ℕ} {c : Shape n} (x : Flag T) (u : Fin 3 → ℂ)
    {a : Cell T n} (hne : a.1.code ≠ c.code) (i : Fin 3) :
    chainHom hI γ ρ c x u (simplexEquiv T n a, i) = 0 := by
  rw [chainHom_apply, if_neg]
  rintro rfl
  exact hne rfl

/-- Lists of lower simplices. -/
theorem code_lowerCell (n : ℕ) (y : Pair T (n + 1)) :
    IsLower (lowerCell h n y).1.code ∨ (lowerCell h n y).1.code ∈
      [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]] := by
  rcases y with a | z
  · exact Or.inl (code_lowerCell_inl h a).1
  · exact Or.inr (code_lowerCell_inr h n z)

/-- The lists in the images of the spine are no lists of lower simplices. -/
theorem code_image_ne : ∀ l ∈ [[({3} : Finset (Fin 4))], [{2, 3}, {2}], [{2, 3}, {3}]] ++
      (List.map (fun p : Finset (Fin 4) × Finset (Fin 4) => [{1, 2, 3}, p.1, p.2])
        [({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}), ({2, 3}, {2}), ({2, 3}, {3})]),
    ¬(IsLower l ∨ l ∈
      [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]]) := by
  decide +kernel

/-- The lists of the triangles of a chamber. -/
theorem code_triShape : ∀ σ : Perm (Fin 3), (triShape σ).code ∈
    List.map (fun p : Finset (Fin 4) × Finset (Fin 4) => [{1, 2, 3}, p.1, p.2])
      [({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}), ({2, 3}, {2}),
          ({2, 3}, {3})] := by
  decide +kernel

/-- Only one triangle of a chamber has the kept list. -/
theorem code_triShape_eq_iff : ∀ σ : Perm (Fin 3),
    (triShape σ).code = [{1, 2, 3}, {1, 2}, {1}] ↔ σ = 1 := by
  decide +kernel

/-- The lists of the two segments at a side. -/
theorem code_lowShape : (lowShape sideOrder).code = [{2, 3}, {2}] ∧
    (lowShape (sideOrder * swap 0 1)).code = [{2, 3}, {3}] := by
  decide +kernel

/-- Shapes with one list are one. -/
theorem shapes_eq : pointShape (⟨{3}, by decide⟩ : Dims) = shapeTet ∧
    lowShape sideOrder = shapeSide ∧ triShape 1 = shapeByFace :=
  ⟨Shape.code_injective (by rw [codes.1]; simp [Shape.code, pointShape]),
    Shape.code_injective (code_lowShape.1.trans codes.2.2.2.1.symm),
    Shape.code_injective (((code_triShape_eq_iff 1).2 rfl).trans
      codes.2.2.2.2.2.2.2.1.symm)⟩

/-- The wedge of the flag before crossing is the reverse. -/
theorem wedgeOf_mul_swap (s : T.Wedge) :
    wedgeOf ((s.1, s.2.1 * swap 2 3) : Flag T) = Wedge.reverse T s := by
  have hsign : Perm.sign (s.2.1 * swap 2 3) ≠ 1 := by
    rw [Perm.sign_mul, s.2.2, Perm.sign_swap (by decide)]
    decide
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [wedgeOf, evenOrder, dif_neg hsign, Wedge.reverse, mul_assoc]
  congr 1
  decide

/-- The segments at a side at a kept simplex. -/
theorem segPair_apply_kept (f : T.Face) (z : T.Face × Bool) (u : Fin 3 → ℂ) (i : Fin 3) :
    segPair hI γ ρ sideOrder (sideFlag (T.side z)) u
        (simplexEquiv T 1 (cellAt shapeSide (faceFlag T (f, true))), i) =
      open Classical in
      if z = (f, true) then (corr hI γ ρ (shapeSide.1 0) (faceFlag T z) *ᵥ u) i else 0 := by
  classical
  rw [segPair, LinearMap.sub_apply, Pi.sub_apply, shapes_eq.2.1, chainHom_apply,
    chainHom_apply_of_code_ne hI γ ρ _ _ (by
      show shapeSide.code ≠ _
      rw [codes.2.2.2.1, code_lowShape.2]
      decide) i, sub_zero]
  by_cases hz : z = (f, true)
  · subst hz
    rw [if_pos rfl, if_pos (show cellAt shapeSide (faceFlag T (f, true)) =
      cellAt shapeSide (sideFlag (T.side (f, true))) from rfl)]
    rfl
  · rw [if_neg hz, if_neg fun e => hz (cls_faceFlag_eq_iff.1 (cls_of_cellAt_eq rfl e.symm))]

/-- A chamber at a kept simplex. -/
theorem chamber_apply_kept (e : T.Edge) (x : Flag T) (u : Fin 3 → ℂ) (i : Fin 3) :
    chamber hI γ ρ x u
        (simplexEquiv T 2 (cellAt shapeByFace (flagOf (Wedge.reverse T (baseWedge e)))), i) =
      open Classical in if wedgeOf x = Wedge.reverse T (baseWedge e) then
        (corr hI γ ρ (shapeByFace.1 0) x *ᵥ u) i else 0 := by
  classical
  rw [chamber, LinearMap.sum_apply, Finset.sum_apply, Fintype.sum_eq_single 1 fun σ hσ => by
    rw [LinearMap.smul_apply, Pi.smul_apply, chainHom_apply_of_code_ne hI γ ρ _ _ (fun e' => hσ
      ((code_triShape_eq_iff σ).1 (e'.symm.trans codes.2.2.2.2.2.2.2.1))) i, smul_zero]]
  rw [LinearMap.smul_apply, Pi.smul_apply, shapes_eq.2.2, chainHom_apply, Perm.sign_one]
  simp only [Units.val_one, Int.cast_one, one_smul]
  have hcls : ∀ {D : Finset (Fin 4)}, D = {1, 2, 3} → ∀ x y : Flag T,
      cls D x = cls D y ↔ wedgeOf x = wedgeOf y := by
    rintro D rfl x y
    exact cls_one_two_three_eq_iff
  by_cases hw : wedgeOf x = Wedge.reverse T (baseWedge e)
  · rw [if_pos hw, if_pos]
    exact cellAt_eq_cellAt_iff.2 ((hcls rfl _ _).2 (by rw [wedgeOf_flagOf, hw]))
  · rw [if_neg hw, if_neg]
    intro e'
    exact hw (((hcls rfl _ _).1 (cls_of_cellAt_eq rfl e')).symm.trans (wedgeOf_flagOf _))

/-- **The lower rows of the map from the spine vanish.** -/
theorem inclMatrix_chainSplit_lower : ∀ (n : ℕ) (a : Pair T (n + 1) × Fin 3) (j : SpineIndex T n),
    inclMatrix hI γ ρ V n (chainSplit hI h n (Sum.inr (Sum.inl a))) j = 0 := by
  classical
  intro n ⟨y, i⟩ j
  have hne : ∀ {c : Shape n}, c.code ∈ [[({3} : Finset (Fin 4))], [{2, 3}, {2}], [{2, 3}, {3}]] ++
      (List.map (fun p : Finset (Fin 4) × Finset (Fin 4) => [{1, 2, 3}, p.1, p.2])
        [({1, 2}, {1}), ({1, 2}, {2}), ({1, 3}, {1}), ({1, 3}, {3}), ({2, 3}, {2}),
          ({2, 3}, {3})]) → (lowerCell h n y).1.code ≠ c.code := fun hc e =>
    code_image_ne _ hc (e ▸ code_lowerCell h n y)
  change inclMatrix hI γ ρ V n (simplexEquiv T n (lowerCell h n y), i) j = 0
  match n with
  | 0 =>
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 0) j).symm _).trans ?_
    generalize (Pi.single j 1 : SpineIndex T 0 → ℂ) = v
    refine (congrFun (inclMatrix_zero_mulVec hI γ ρ V v) _).trans ?_
    change T.Tet × Fin 3 → ℂ at v
    simp only [tetHom, centreHom, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply]
    refine sum_eq_zero fun t _ => chainHom_apply_of_code_ne hI γ ρ _ _ (hne ?_) i
    rw [shapes_eq.1, codes.1]
    exact List.mem_append_left _ (by simp)
  | 1 =>
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 1) j).symm _).trans ?_
    generalize (Pi.single j 1 : SpineIndex T 1 → ℂ) = v
    refine (congrFun (inclMatrix_one_mulVec hI γ ρ V v) _).trans ?_
    change T.Face × Fin 3 → ℂ at v
    simp only [faceHom, segPair, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      Finset.sum_apply, Pi.sub_apply]
    have h0 := fun x u => chainHom_apply_of_code_ne hI γ ρ (c := lowShape sideOrder) x u
      (hne (List.mem_append_left _ (by simp [code_lowShape.1]))) i
    have h1 := fun x u => chainHom_apply_of_code_ne hI γ ρ (c := lowShape (sideOrder * swap 0 1))
      x u (hne (List.mem_append_left _ (by simp [code_lowShape.2]))) i
    simp [h0, h1]
  | 2 =>
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 2) j).symm _).trans ?_
    generalize (Pi.single j 1 : SpineIndex T 2 → ℂ) = v
    refine (congrFun (inclMatrix_two_mulVec hI γ ρ V v) _).trans ?_
    change T.Edge × Fin 3 → ℂ at v
    have h0 : ∀ (x : Flag T) u, chamber hI γ ρ x u (simplexEquiv T 2 (lowerCell h 2 y), i) = 0 :=
      fun x u => by
        simp only [chamber, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply]
        refine sum_eq_zero fun σ _ => ?_
        rw [chainHom_apply_of_code_ne hI γ ρ _ _
          (hne (List.mem_append_right _ (code_triShape σ))) i, smul_zero]
    simp [edgeHom, h0]
  | _ + 3 => exact (j : Empty).elim

/-- A matrix of blocks on the diagonal. -/
theorem det_blockDiagonal_sq {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (e : β ≃ α × Fin 3) (g : α → Matrix (Fin 3) (Fin 3) ℂ) (hg : ∀ a, (g a).det ^ 2 = 1)
    (A : Matrix β β ℂ) (hA : ∀ a i b j, A (e.symm (a, i)) (e.symm (b, j)) =
      open Classical in if a = b then g a i j else 0) : A.det ^ 2 = 1 := by
  classical
  have := Fintype.ofFinite α
  have := Torsion.det_twisted_mul_self_eq_one (fun y x : α => if y = x then (1 : ℂ) else 0)
    (fun y _ => g y) (fun _ => 0) (fun y x hne h0 => absurd (if_neg hne) h0)
    (fun x => by simp) (fun x => by rw [← sq]; exact hg x)
  rw [sq, ← det_submatrix_equiv_self e.symm A]
  convert this using 3 <;>
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp [hA]

/-- The coefficient of a unit vector at a block. -/
theorem mulVec_single_block {α β : Type*} [DecidableEq β] (e : β ≃ α × Fin 3)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (a b : α) (i j : Fin 3) :
    (A *ᵥ fun k => (Pi.single (e.symm (b, j)) 1 : β → ℂ) (e.symm (a, k))) i =
      open Classical in if a = b then A i j else 0 := by
  classical
  simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mulVec, dotProduct]
  split_ifs with h <;> simp [h]

/-- The centres at a kept simplex. -/
theorem tetHom_apply_kept (v : T.Tet × Fin 3 → ℂ) (t : T.Tet) (i : Fin 3) :
    tetHom hI γ ρ v (simplexEquiv T 0 (cellAt shapeTet ((t, 1) : Flag T)), i) =
      (corr hI γ ρ (shapeTet.1 0) (t, 1) *ᵥ fun k => v (t, k)) i := by
  classical
  simp only [tetHom, centreHom, shapes_eq.1, LinearMap.sum_apply, LinearMap.comp_apply,
    Finset.sum_apply, chainHom_apply, cellAt_eq_cellAt_iff]
  refine (Fintype.sum_eq_single t fun s hs => if_neg fun e => hs ?_).trans ((if_pos rfl).trans rfl)
  exact (cls_three_eq_iff.1 (cls_congr (D' := {3}) rfl e)).symm

/-- The segments of the faces at a kept simplex. -/
theorem faceHom_apply_kept (v : T.Face × Fin 3 → ℂ) (f : T.Face) (i : Fin 3) :
    faceHom hI γ ρ V v (simplexEquiv T 1 (cellAt shapeSide (faceFlag T (f, true))), i) =
      -((corr hI γ ρ (shapeSide.1 0) (faceFlag T (f, true)) *
        Hyperbolic.adjointMatrixHom (V.mat f)) *ᵥ fun k => v (f, k)) i := by
  classical
  simp only [faceHom, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Finset.sum_apply, Pi.sub_apply, mulVecLin_apply, segPair_apply_kept]
  rw [Fintype.sum_eq_single f fun s hs => by
    rw [if_neg (by simp), if_neg (by simp [hs]), sub_zero], if_neg (by simp), if_pos rfl,
    mulVec_mulVec, zero_sub]
  rfl

include h in
/-- The discs of the edges at a kept simplex. -/
theorem edgeHom_apply_kept (v : T.Edge × Fin 3 → ℂ) (e : T.Edge) (i : Fin 3)
    (hV : (V.wedgeFrame (baseWedge e)).det ≠ 0) :
    edgeHom hI γ ρ V v
        (simplexEquiv T 2 (cellAt shapeByFace (flagOf (Wedge.reverse T (baseWedge e)))), i) =
      (corr hI γ ρ (shapeByFace.1 0) ((baseWedge e).1, (baseWedge e).2.1 * swap 2 3) *ᵥ
        fun k => v (e, k)) i := by
  classical
  have hneg : ∀ s : T.Wedge, IsLeft s → ¬wedgeOf ((s.1, s.2.1) : Flag T) =
      Wedge.reverse T (baseWedge e) := fun s hs eq => by
    have : s = Wedge.reverse T (baseWedge e) := (wedgeOf_flagOf s).symm.trans eq
    subst this
    exact (isLeft_reverse_iff h _).1 hs (isLeft_baseWedge e)
  have hpos : ∀ s : T.Wedge, wedgeOf ((s.1, s.2.1 * swap 2 3) : Flag T) =
      Wedge.reverse T (baseWedge e) → s = baseWedge e := fun s eq =>
    (Function.Involutive.injective (Wedge.reverse_reverse T))
      ((wedgeOf_mul_swap s).symm.trans eq)
  simp only [edgeHom, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Finset.sum_apply, Pi.sub_apply, mulVecLin_apply, chamber_apply_kept]
  rw [Fintype.sum_eq_single e fun d hd => sum_eq_zero fun s hs => ?_]
  · rw [sum_eq_single (baseWedge e) (fun s hs hse => ?_) fun hmem => ?_]
    · rw [if_pos (wedgeOf_mul_swap _), if_neg (hneg _ (isLeft_baseWedge e)), sub_zero,
        mul_nonsing_inv _ hV.isUnit, one_mulVec]
      rfl
    · rw [if_neg fun eq => hse (hpos s eq),
        if_neg (hneg s (isLeft_iff_exists.2 ⟨e, (mem_filter.1 hs).2⟩)), sub_zero]
    · exact (hmem (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim
  · rw [if_neg fun eq => ?_, if_neg (hneg s (isLeft_iff_exists.2 ⟨d, (mem_filter.1 hs).2⟩)),
      sub_zero]
    obtain rfl := hpos s eq
    have hd' := congrArg (CuspVertex.edge T) (mem_filter.1 hs).2
    rw [edge_edgeVertex] at hd'
    exact hd (hd'.symm.trans (edge_edgeVertex e))

include hI in
/-- **The blocks of the kept simplices.** -/
theorem det_inclMatrix_kept_sq (hV : ∀ e, (V.wedgeFrame (baseWedge e)).det ≠ 0) : ∀ n : ℕ,
    ((inclMatrix hI γ ρ V n).submatrix (fun i => chainSplit hI h n (Sum.inl i)) id).det ^ 2 = 1
  | 0 => by
    classical
    refine det_blockDiagonal_sq (spineKept 0) (fun t => corr hI γ ρ (shapeTet.1 0) (t, 1))
      (fun t => by rw [det_corr, one_pow]) _ fun t i t' j => ?_
    show inclMatrix hI γ ρ V 0 (simplexEquiv T 0 (cellAt shapeTet ((t, 1) : Flag T)), i) (t', j) = _
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 0) (t', j)).symm _).trans ?_
    refine (congrFun (inclMatrix_zero_mulVec hI γ ρ V _) _).trans
      ((tetHom_apply_kept hI γ ρ _ t i).trans ?_)
    exact mulVec_single_block (spineKept 0) (corr hI γ ρ (shapeTet.1 0) (t, 1)) t t' i j
  | 1 => by
    classical
    refine det_blockDiagonal_sq (spineKept 1) (fun f =>
        -(corr hI γ ρ (shapeSide.1 0) (faceFlag T (f, true)) *
      Hyperbolic.adjointMatrixHom (V.mat f))) (fun f => ?_) _ fun f i f' j => ?_
    · rw [det_neg, det_mul, det_corr, det_adjointMatrixHom]
      norm_num
    show inclMatrix hI γ ρ V 1 (simplexEquiv T 1 (cellAt shapeSide (faceFlag T (f, true))), i)
      (f', j) = _
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 1) (f', j)).symm _).trans ?_
    refine (congrFun (inclMatrix_one_mulVec hI γ ρ V _) _).trans
      ((faceHom_apply_kept hI γ ρ V _ f i).trans ?_)
    rw [← Pi.neg_apply, ← neg_mulVec]
    exact mulVec_single_block (spineKept 1) _ f f' i j
  | 2 => by
    classical
    refine det_blockDiagonal_sq (spineKept 2) (fun e => corr hI γ ρ (shapeByFace.1 0)
        ((baseWedge e).1, (baseWedge e).2.1 * swap 2 3))
      (fun e => by rw [det_corr, one_pow]) _ fun e i e' j => ?_
    show inclMatrix hI γ ρ V 2
      (simplexEquiv T 2 (cellAt shapeByFace (flagOf (Wedge.reverse T (baseWedge e)))), i)
      (e', j) = _
    refine (congrFun (mulVec_single_one (inclMatrix hI γ ρ V 2) (e', j)).symm _).trans ?_
    refine (congrFun (inclMatrix_two_mulVec hI γ ρ V _) _).trans
      ((edgeHom_apply_kept hI γ ρ h V _ e i (hV e)).trans ?_)
    exact mulVec_single_block (spineKept 2)
      (corr hI γ ρ (shapeByFace.1 0) ((baseWedge e).1, (baseWedge e).2.1 * swap 2 3)) e e' i j
  | n + 3 => by
    have : IsEmpty (SpineIndex T (n + 3)) := inferInstanceAs (IsEmpty Empty)
    rw [det_isEmpty, one_pow]

open Classical in
/-- **The blocks of the matched simplices.** -/
theorem det_twistedBoundary_matched_sq (n : ℕ) [Fintype (Pair T (n + 1))] :
    (((triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) n).submatrix
        (fun a => chainSplit hI h n (Sum.inr (Sum.inl a)))
        fun b => chainSplit hI h (n + 1) (Sum.inr (Sum.inr b))).det ^ 2 = 1 := by
  let p : Pair T (n + 1) → (triangulation hI).Simplex n := fun y =>
    simplexEquiv T n (lowerCell h n y)
  let q : Pair T (n + 1) → (triangulation hI).Simplex (n + 1) := fun x =>
    simplexEquiv T (n + 1) (upperCell h (n + 1) x)
  let ε : Pair T (n + 1) → Pair T (n + 1) → ℂ := fun y x =>
    ∑ v ∈ (q x).1, if (q x).1.erase v = (p y).1 then (-1) ^ ((q x).1.filter (· < v)).card else 0
  let g : Pair T (n + 1) → Pair T (n + 1) → Matrix (Fin 3) (Fin 3) ℂ := fun y x =>
    (Hyperbolic.adjointPSL (ρ ((triangulation hI).edgeLoop (lifts γ) ((q x).vertex 0)
      ((p y).vertex 0))) : Matrix (Fin 3) (Fin 3) ℂ)
  have := Torsion.det_twisted_mul_self_eq_one ε g (pairRank h n) (fun y x hne h0 => ?_)
    (fun x => ?_) fun x => by rw [det_adjointPSL, one_mul]
  · rw [sq]
    convert this using 3 <;>
    · ext ⟨y, i⟩ ⟨x, j⟩
      change ∑ v ∈ (q x).1, (if (q x).1.erase v = (p y).1 then
        (-1) ^ ((q x).1.filter (· < v)).card * g y x i j else 0) = ε y x * g y x i j
      simp only [ε, Finset.sum_mul, ite_mul, zero_mul]
  · obtain ⟨v, hv, h1⟩ := exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨i, -, rfl⟩ := mem_image.1 (show v ∈ (upperCell h (n + 1) x).support from hv)
    refine pairRank_lt h x y i (eq_of_support_eq ?_) hne
    rw [support_face]
    exact (Classical.not_not.1 fun e => h1 (if_neg fun e' => e e'.symm))
  · obtain ⟨i, hi⟩ := exists_face_upperCell_eq h n x
    have hs : (p x).1 = (q x).1.erase (number T ((upperCell h (n + 1) x).vertex i)) := by
      show (lowerCell h n x).support = _
      rw [← hi, support_face]
      rfl
    have hmem : number T ((upperCell h (n + 1) x).vertex i) ∈ (q x).1 :=
      mem_image_of_mem _ (mem_univ i)
    simp only [ε]
    rw [sum_eq_single_of_mem _ hmem fun v hv hne => if_neg fun e =>
      hne ((erase_inj _ hv).1 (e.trans hs)), if_pos hs.symm, ← mul_pow, neg_mul_neg, one_mul,
      one_pow]

end SpineCalculus.OneLoop.Truncated

end
