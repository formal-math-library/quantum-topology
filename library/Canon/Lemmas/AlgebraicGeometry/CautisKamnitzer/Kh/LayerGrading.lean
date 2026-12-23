/-
The grading of the values of the layers of the states.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubbleBeside
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstance
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateEdges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateValues
import Canon.Lemmas.Diagram.StepGrading
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading of the values of the layers of the states

Along the layers of a word the object of the point stays a shift by a height and an opposite twist
of the value of a flat word, a layer at height one raising the height by one.  So the total
cohomology at the end of the layers of a state has in each quantum degree the dimension of the
labellings of this degree, and every dot, which a shift by two and a twist by minus two carries
back, lowers the degree by two.

## Main definitions

* `CautisKamnitzer.IsRowValue`, `CautisKamnitzer.stateDegreePart`

## Main results

* `CautisKamnitzer.IsRowValue.step`
* `CautisKamnitzer.stateDegreePart_properties`, `CautisKamnitzer.endDot_mem_stateDegreePart`
* `CautisKamnitzer.finrank_stateSpace`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open Diagram.Layered Diagram.Sliced FoamCat

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The object is the value of the word, shifted by the height and twisted down by it. -/
def IsRowValue (r : ℤ) (W : List (Bool × ℕ)) {n : ℕ} (h : n < N) (X : RowCategory w N n) : Prop :=
  Nonempty (X ⟨h⟩ ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W n h.le))

/-- The point begins the empty word at height zero. -/
theorem isRowValue_nil (hN : 0 < N) {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) :
    IsRowValue w 0 [] hN X := by
  obtain ⟨f⟩ := nonempty_transform_flatKernel_nil w (N := N)
  exact ⟨e ≪≫ f.symm ≪≫ ((shiftTwistZeroIso _).app _).symm⟩

/-- The steps of a flat word that a layer gives. -/
def layerFlat : LayerStep → List (Bool × ℕ)
  | .inl (b, i) => [(!b, i)]
  | .inr ((true, _), i) => [(true, i), (false, i)]
  | .inr ((false, _), _) => []

/-- Whether a layer stands at height one of the cube. -/
def isHigh : LayerStep → Bool := Sum.elim (fun _ => false) fun s => s.1.2

/-- The flat word of a word of layers read downwards. -/
def layersFlat (A : List LayerStep) : List (Bool × ℕ) :=
  A.reverse.flatMap layerFlat

variable {w}

/-- A kernel that puts steps under the words of height zero does so at each height. -/
theorem nonempty_kernelTransform_iso {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules)
    {W W' : List (Bool × ℕ)}
    (hK : IsFlatValue w 0 W' hn ((kernelTransform w K).obj (transformValue w W m hm)))
    {r : ℤ} {X : DerivedCategory (chartDiagram hm 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W m hm)) :
    Nonempty ((kernelTransform w K).obj X ≅
      (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W' n hn)) := by
  obtain ⟨f⟩ := hK
  exact ⟨(kernelTransform w K).mapIso e ≪≫ (kernelTransformShiftTwistIso w K r (-r)).app _ ≪≫
    (GradedRingDiagram.shiftTwist _ r (-r)).mapIso (f ≪≫ (derivedTwistZeroIso _).app _)⟩

/-- The same, the kernel being shifted by one and twisted down by one. -/
theorem nonempty_kernelTransform_iso_succ {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules)
    {W W' : List (Bool × ℕ)}
    (hK : IsFlatValue w 0 W' hn ((kernelTransform w K).obj (transformValue w W m hm)))
    {r : ℤ} {X : DerivedCategory (chartDiagram hm 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W m hm)) :
    Nonempty ((kernelTransform w ((GradedRingDiagram.shiftTwist _ 1 (-1)).obj K)).obj X ≅
      (GradedRingDiagram.shiftTwist _ (r + 1) (-(r + 1))).obj (transformValue w W' n hn)) := by
  let _ := wordOrder m
  obtain ⟨f⟩ := nonempty_kernelTransform_iso K hK e
  exact ⟨fourierMukaiShiftTwistAppIso _ _ _ 1 (-1) X ≪≫
    (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso f ≪≫
    (shiftTwistAddIso _ (s := r) (s' := 1) rfl (show -r + -1 = -(r + 1) by omega)).app _⟩

/-- Equal kernels have isomorphic values. -/
theorem nonempty_kernelTransform_congr {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    {K K' : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules} (h : K = K')
    {X : DerivedCategory (chartDiagram hm 2 w).Modules}
    {Y : DerivedCategory (chartDiagram hn 2 w).Modules}
    (e : Nonempty ((kernelTransform w K).obj X ≅ Y)) :
    Nonempty ((kernelTransform w K').obj X ≅ Y) :=
  h ▸ e

/-- The value of a word is a flat value of height zero. -/
theorem isFlatValue_transformValue (W : List (Bool × ℕ)) {n : ℕ} (hn : n ≤ N) :
    IsFlatValue w 0 W hn (transformValue w W n hn) :=
  ⟨((derivedTwistZeroIso _).app _).symm⟩

/-- **A layer puts its steps under the word and raises the height by its own.** -/
theorem IsRowValue.step {r : ℤ} {W : List (Bool × ℕ)} {n : ℕ} {hn : n < N} {s : LayerStep}
    {A : List LayerStep} (hA : IsLayerPath (s :: A) n) (hm : afterLayer s n < N)
    {X : RowCategory w N n} (h : IsRowValue w r W hn X) :
    IsRowValue w (r + if isHigh s then 1 else 0) (layerFlat s ++ W) hm
      ((layerStepFunctor w N s n).obj X) := by
  obtain ⟨e⟩ := h
  suffices Nonempty ((kernelTransform w (layerKernel w N s n hn.le hm.le)).obj (X ⟨hn⟩) ≅
      (GradedRingDiagram.shiftTwist _ (r + if isHigh s then 1 else 0)
        (-(r + if isHigh s then 1 else 0))).obj (transformValue w (layerFlat s ++ W) _ hm.le)) from
    this.map ((layerStepEvalIso w N s hn hm).app X ≪≫ ·)
  have h₀ := fun {k : ℕ} (hk : k ≤ N) => isFlatValue_transformValue (w := w) W hk
  match s, n, hA with
  | .inl (false, i), n, hA =>
    have hi : i < n + 1 := Nat.lt_succ_iff.2 hA.1.1
    simp only [layerKernel, layerFlat, isHigh, Sum.elim_inl, add_zero, Bool.not_false,
      Bool.false_eq_true, if_false, List.singleton_append]
    exact nonempty_kernelTransform_congr (dif_pos hi).symm
      (nonempty_kernelTransform_iso _ ((h₀ hn.le).capTransform hm.le ⟨i, hi⟩) e)
  | .inl (true, i), n, hA =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hA.1.1; omega⟩
    have hi : i < k + 1 := by have := hA.1.1; omega
    simp only [layerKernel, layerFlat, isHigh, Sum.elim_inl, add_zero, Bool.not_true,
      Bool.false_eq_true, if_false, List.singleton_append]
    exact nonempty_kernelTransform_congr (dif_pos hi).symm
      (nonempty_kernelTransform_iso _ ((h₀ hn.le).cupTransform hm.le ⟨i, hi⟩) e)
  | .inr ((t, b), i), n, hA =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hA.1; simp only at this; omega⟩
    have hi : i < k + 1 := by have := hA.1; simp only at this; omega
    let _ := wordOrder (k + 2)
    have hK : IsFlatValue w 0 (layerFlat (.inr ((t, b), i)) ++ W) hn.le
        ((kernelTransform w (resolutionKernel w hn.le t false ⟨i, hi⟩)).obj
          (transformValue w W (k + 2) hn.le)) := by
      cases t
      · exact (h₀ hn.le).diagonal
      · simp only [resolutionKernel, cond_true, cond_false, layerFlat, List.cons_append,
          List.nil_append]
        have h₁ := ((h₀ hn.le).capComponent ⟨i, hi⟩).derivedTwist (m := 1) (r' := 0) (by omega)
        let Z := (chartDiagram hn.le 2 w).prod (chartDiagram hn.le 2 w)
        exact h₁.of_iso (((fourierMukai _ _).mapIso ((Z.derivedTwist 1).mapIso
            ((shiftFunctorZero _ ℤ).app _).symm)).app _ ≪≫
          fourierMukaiShiftTwistAppIso _ _ _ 0 1 _ ≪≫
          (GradedRingDiagram.derivedTwist _ 1).mapIso ((shiftFunctorZero _ ℤ).app _))
    cases b <;> simp only [layerKernel, isHigh, Sum.elim_inr, add_zero, Bool.false_eq_true,
      if_false, if_true]
    · exact nonempty_kernelTransform_congr (dif_pos hi).symm
        (nonempty_kernelTransform_iso _ hK e)
    · exact nonempty_kernelTransform_congr (dif_pos hi).symm
        (nonempty_kernelTransform_iso_succ _ hK e)

variable (hN : 0 < N)

variable (w) in
/-- The degree parts of the values of the rows: all of the trivial ones. -/
def rowPart : ∀ n, ℤ → ∀ X : RowCategory w N n, Submodule ℂ ((rowValue w hN n).obj X)
  | 0, q, X => degreePart w 0 (X ⟨hN⟩) q
  | _ + 1, _, _ => ⊤

/-- Morphisms keep the parts of the rows. -/
theorem map_mem_rowPart : ∀ n q (X Y : RowCategory w N n) (f : X ⟶ Y), ∀ v ∈ rowPart w hN n q X,
    ((rowValue w hN n).map f).hom v ∈ rowPart w hN n q Y
  | 0, _, _, _, f, _, hv => map_mem_totalPart w (f ⟨hN⟩) hv
  | _ + 1, _, _, _, _, _, _ => Submodule.mem_top

/-- Forgetting the shift of the dots lowers the degree by two. -/
theorem valueShift_mem_rowPart : ∀ n q (X : RowCategory w N n),
    ∀ v ∈ rowPart w hN n q ((rowShift w N n).obj X),
      ((rowValueShiftIso w hN n).hom.app X).hom v ∈ rowPart w hN n (q - 2) X
  | 0, q, X, _, hv => by
    have h := totalShiftIso_mem_totalPart w (-2) 2 (X ⟨hN⟩) hv
    rw [show ((2 : ℤ) + (0 - q), -q - -2) = (0 - (q - 2), -(q - 2)) from
      Prod.ext (by omega) (by omega)] at h
    exact h
  | _ + 1, _, _, _, _ => Submodule.mem_top

/-- A property of all values of one height and word holds at the end of the layers. -/
theorem alongPart_induction_rowValue {R : ℤ} {V : List (Bool × ℕ)}
    (P : ∀ M : ModuleCat.{0} ℂ, (ℤ → Submodule ℂ M) → Prop)
    (h₀ : ∀ X : RowCategory w N 0, IsRowValue w R V hN X →
      P ((rowValue w hN 0).obj X) fun q => rowPart w hN 0 q X) :
    ∀ (A : List LayerStep) {n : ℕ}, IsLayerPath A n →
      (∀ B, B <+: A → lastRow afterLayer B n < N) →
      ∀ {r W} (hn : n < N) {X : RowCategory w N n}, IsRowValue w r W hn X →
        r + A.countP isHigh = R → layersFlat A ++ W = V →
        P (((layerFunctors w hN).along A n).obj X) fun q =>
          StepFunctors.alongPart (layerFunctors w hN) (rowPart w hN) A n q X
  | [], n, hA, _, r, W, hn, X, hX, hR, hV => by
    obtain rfl : n = 0 := hA
    obtain rfl : r = R := by simpa using hR
    obtain rfl : W = V := by simpa [layersFlat] using hV
    exact h₀ X hX
  | s :: A, n, hA, hrows, r, W, hn, X, hX, hR, hV =>
    have hm : afterLayer s n < N := hrows [s] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
    alongPart_induction_rowValue P h₀ A hA.tail
      (fun B hB => hrows (s :: B) (List.cons_prefix_cons.2 ⟨rfl, hB⟩)) hm (hX.step hA hm)
      (by rw [← hR, List.countP_cons]; split_ifs <;> push_cast <;> ring)
      (by rw [← hV]; simp [layersFlat])

namespace StateLayers

open FlatResolution

/-- The layers of a state stay in the rows of the diagram. -/
theorem lastRow_prefix_stateWord_lt : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → u.length < N → (∀ l ∈ ls, (l.cod Bool.not PEmpty.elim).length < N) →
      ∀ B, B <+: stateWord ls σ → lastRow afterLayer B v.length < N
  | [], u, v, _, h, hu, _, B, hB => by
    obtain rfl : B = [] := List.prefix_nil.1 hB
    exact (congrArg List.length h : u.length = v.length) ▸ hu
  | l :: ls, u, v, σ, h, hu, hl, B, hB => by
    obtain ⟨rfl, h'⟩ := h
    rcases List.prefix_concat_iff.1 (show B <+: stateWord ls σ ++ [_] from hB) with rfl | hB
    · show lastRow afterLayer (stateWord (l :: ls) σ) v.length < N
      rw [lastRow_stateWord (ls := l :: ls) (u := l.dom Bool.not PEmpty.elim) σ ⟨rfl, h'⟩]
      exact hu
    · exact lastRow_prefix_stateWord_lt σ h' (hl l List.mem_cons_self)
        (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) B hB

/-- The flat word of the layers of a state is the flat word of the state. -/
theorem layersFlat_stateWord (σ : ℕ → Bool) :
    ∀ ls : List TangleLayer, layersFlat (stateWord ls σ) = flatWord ls σ
  | [] => rfl
  | l :: ls => by
    have ih := layersFlat_stateWord σ ls
    simp only [layersFlat] at ih ⊢
    rw [stateWord, flatWord, List.reverse_append, List.flatMap_append, ih]
    congr 1
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [layerStep, layerFlat, pieceSteps]
    split_ifs <;> simp [*]

/-- The layers at height one of a state are those of its crossings at one. -/
theorem countP_isHigh_stateWord (σ : ℕ → Bool) :
    ∀ ls : List TangleLayer, (stateWord ls σ).countP isHigh =
      ((Finset.range (crossings ls)).filter fun n => σ n = true).card
  | [] => rfl
  | l :: ls => by
    rw [stateWord, List.countP_append, countP_isHigh_stateWord σ ls]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [crossings, layerStep, isHigh, List.countP_cons, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs <;> simp [*]

/-- The height of the layers of a state. -/
theorem countP_isHigh_eq_stateHeight (D : TangleDiagram [] []) (st : (toPD D.toSliced).State) :
    ((stateWord D.1 (stateBit st)).countP isHigh : ℤ) = KhovanovB.stateHeight st := by
  rw [countP_isHigh_stateWord, KhovanovB.stateHeight, ← numCrossings_toPD D, Nat.cast_inj,
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  simp only [stateBit]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨⟨n, h⟩, by simpa [dif_pos h] using hn, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.isLt, by simpa [c.isLt] using hc⟩

end StateLayers

open StateLayers FlatResolution

variable (w) in
/-- The part of the degree `q` of the value of the layers of a state at an object. -/
def stateDegreePart (D : TangleDiagram [] []) (X : RowCategory w N 0)
    (st : (toPD D.toSliced).State) (q : ℤ) :
    Submodule ℂ (stateSpace (layerFunctors w hN) D X st) :=
  StepFunctors.alongPart (layerFunctors w hN) (rowPart w hN) (stateWord D.1 (stateBit st)) 0 q X

/-- **The values of the layers of the states at the point are graded with the dimensions of the
labellings.** -/
theorem stateDegreePart_properties {D : TangleDiagram [] []} (hD : D.width < N)
    {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) (st : (toPD D.toSliced).State) :
    iSupIndep (stateDegreePart w hN D X st) ∧ iSup (stateDegreePart w hN D X st) = ⊤ ∧
      ∀ q, Module.Finite ℂ (stateDegreePart w hN D X st q) ∧
        Module.finrank ℂ (stateDegreePart w hN D X st q) =
          Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
            (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q} := by
  refine alongPart_induction_rowValue hN
    (fun M part => iSupIndep part ∧ iSup part = ⊤ ∧ ∀ q, Module.Finite ℂ (part q) ∧
      Module.finrank ℂ (part q) = Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
        (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q})
    (R := KhovanovB.stateHeight st) (V := flatWord D.1 (stateBit st)) (fun X₀ hX₀ => ?_)
    (stateWord D.1 (stateBit st)) (by simpa using isLayerPath_stateWord (stateBit st) D.2 [] rfl)
    (lastRow_prefix_stateWord_lt (stateBit st) D.2 hN
      fun l hl => (D.length_cod_le_width l hl).trans_lt hD)
    hN (isRowValue_nil w hN e) (by rw [zero_add, countP_isHigh_eq_stateHeight])
    (by rw [List.append_nil, layersFlat_stateWord])
  obtain ⟨f⟩ := hX₀
  refine degreePart_properties w _ fun i j => ?_
  set r := KhovanovB.stateHeight st
  obtain ⟨hF, hr⟩ := IsFlatValue.finrank_pointPiece D hD.le st
    ((isFlatValue_transformValue _ (Nat.zero_le N)).derivedTwist (m := -r) (r' := r) (by omega))
    (r + i) j
  let g := ((pointPiece w N i j).mapIso (f ≪≫
    (((chartDiagram (Nat.zero_le N) 2 w).derivedTwist (-r)).commShiftIso r).app _ ≪≫
    (shiftFunctor _ r).mapIso ((derivedTwistZeroIso _).app _).symm) ≪≫
    (pointPieceShiftIso w 0 r i j (r + i) j rfl (sub_zero j)).app _).toLinearEquiv
  exact ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans (hr.trans (if_congr (by omega) rfl rfl))⟩

/-- The value of the layers of a state at the point has a dimension for each labelling. -/
theorem finrank_stateSpace {D : TangleDiagram [] []} (hD : D.width < N)
    {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) (st : (toPD D.toSliced).State) :
    Module.finrank ℂ (stateSpace (layerFunctors w hN) D X st) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st) := by
  classical
  obtain ⟨hind, htop, hd⟩ := stateDegreePart_properties hN hD e st
  let deg : ((toPD D.toSliced).Circle st → Bool) → ℤ := fun ℓ =>
    (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree
  have b : ∀ q, Module.Basis {ℓ // deg ℓ = q} ℂ (stateDegreePart w hN D X st q) := fun q =>
    haveI := (hd q).1
    (Module.finBasisOfFinrankEq ℂ _ (hd q).2).reindex (Fintype.equivFin _).symm
  rw [Module.finrank_eq_card_basis (((DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    hind htop).collectedBasis b).reindex (Equiv.sigmaFiberEquiv deg)), Fintype.card_fun,
    Fintype.card_bool]

/-- **The operators of the ends lower the degree by two.** -/
theorem endDot_mem_stateDegreePart {D : TangleDiagram [] []} {X : RowCategory w N 0}
    (st : (toPD D.toSliced).State) (p : ℕ × ℕ) (q : ℤ) (u : stateSpace (layerFunctors w hN) D X st)
    (hu : u ∈ stateDegreePart w hN D X st q) :
    endDot (layerFunctors w hN) D (stateBit st) X p u ∈ stateDegreePart w hN D X st (q - 2) :=
  StepFunctors.dotAt_mem_alongPart (F := layerFunctors w hN) (part := rowPart w hN)
    (map_mem_rowPart hN) (e := fun q => q - 2) (valueShift_mem_rowPart hN) _ 0 _
    (by rw [length_stateWord]; exact Nat.sub_le _ _) q X u hu

end CautisKamnitzer

end
