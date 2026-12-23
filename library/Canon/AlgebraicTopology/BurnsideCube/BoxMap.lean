import Mathlib.Topology.CompactOpen
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

namespace CategoryTheory.BurnsideCube
open Set Topology

/-- The wedge `⋁_{x ∈ X} S^k` with `S^k = [0,1]^k/∂` (Definition 5.5): the quotient of the disjoint
sum of `X × [0,1]^k` (as `Σ _ : X, Fin k → I`) and one adjoined point, collapsing every
`(x, v)` with `v ∈ ∂[0,1]^k` together with the adjoined point, which is the basepoint. At `k = 0`
the boundary is empty and the result is `X` with a disjoint basepoint, so `S^0` has two points
(a bare `[0,1]^0/∂` would be one point and make `Φ` trivial). `X` is finite, following the
source's setup of the Burnside category (pdf p. 26).
See more: Lawson–Lipshitz–Sarkar, Khovanov homotopy type, Burnside category, and products, §5.1,
Definitions 5.2, 5.3, 5.5 and 5.8 (pdf pp. 42–43).
Catalogue: qt-def-disjoint-box-map. -/
abbrev BoxWedge (X : Type) [Finite X] (k : ℕ) : Type :=
  Quot fun p q : (Σ _ : X, Fin k → unitInterval) ⊕ Unit =>
    Sum.elim (fun z : Σ _ : X, Fin k → unitInterval => ∃ i, (z.2 i : ℝ) = 0 ∨ (z.2 i : ℝ) = 1)
        (fun _ => True) p ∧
      Sum.elim (fun z : Σ _ : X, Fin k → unitInterval => ∃ i, (z.2 i : ℝ) = 0 ∨ (z.2 i : ℝ) = 1)
        (fun _ => True) q

/-- The space `E({B_x}, s)`: families `e a = (l, u)` of corners in `ℝ^k`, one box
`B_a = [l_1, u_1] × ⋯ × [l_k, u_k] ⊂ B_{s a} = [0,1]^k` per `a`, sides strict (`l_i < u_i`,
Definition 5.2), the closed boxes `B_a`, `B_a'` disjoint whenever `a ≠ a'` and `s a = s a'`;
`B_a = B_x` is allowed. Topology: subspace of `(ℝ^k × ℝ^k)^A = (ℝ^{2k})^A` (Definition 5.3).
The boxes are labelled by the elements of `A`, as in the source (pdf p. 44). `A`, `X` finite
(pdf p. 26).
See more: Lawson–Lipshitz–Sarkar, Khovanov homotopy type, Burnside category, and products, §5.1,
Definitions 5.2, 5.3, 5.5 and 5.8 (pdf pp. 42–43).
Catalogue: qt-def-disjoint-box-map. -/
abbrev DisjointBoxes (k : ℕ) {A X : Type} [Finite A] [Finite X] (s : A → X) : Type :=
  {e : A → (Fin k → ℝ) × (Fin k → ℝ) // (∀ a, 0 ≤ (e a).1 ∧ (e a).2 ≤ 1) ∧
    (∀ a i, (e a).1 i < (e a).2 i) ∧
    ∀ a a', a ≠ a' → s a = s a' → Disjoint (Icc (e a).1 (e a).2) (Icc (e a').1 (e a').2)}

open scoped Classical in
/-- The box map `Φ(e, A) : ⋁_X S^k → ⋁_Y S^k` of (5.10), pointed: a point `(x, v)` goes to the
basepoint unless `v` lies in the interior of some `B_a` with `s a = x` (then `a` is unique by
disjointness), and then to `(t a, (v - l)/(u - l))`, the standard affine homeomorphism
`B_a ≅ [0,1]^k` of Definition 5.5 (clamped to `[0,1]`, which changes nothing on `B_a`). It is
built jointly continuous on `E({B_x}, s) × ⋁_X S^k` (the continuity of `Φ(·, A)`, Definition 5.8).
See more: Lawson–Lipshitz–Sarkar, Khovanov homotopy type, Burnside category, and products, §5.1,
Definitions 5.2, 5.3, 5.5 and 5.8 (pdf pp. 42–43).
Catalogue: qt-def-disjoint-box-map. -/
noncomputable def boxMap {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] {s : A → X}
    (e : DisjointBoxes k s) (t : A → Y) : C(BoxWedge X k, BoxWedge Y k) :=
  (ContinuousMap.curry ({
    toFun := fun q : DisjointBoxes k s × BoxWedge X k => Quot.lift
      (Sum.elim (fun z : Σ _ : X, Fin k → unitInterval =>
        if h : ∃ a, s a = z.1 ∧ ∀ i, (q.1.1 a).1 i < (z.2 i : ℝ) ∧ (z.2 i : ℝ) < (q.1.1 a).2 i then
          (Quot.mk _ (Sum.inl ⟨t h.choose, fun i => projIcc (0 : ℝ) 1 zero_le_one
            (((z.2 i : ℝ) - (q.1.1 h.choose).1 i) /
              ((q.1.1 h.choose).2 i - (q.1.1 h.choose).1 i))⟩) :
            BoxWedge Y k)
        else Quot.mk _ (Sum.inr ())) fun _ => Quot.mk _ (Sum.inr ()))
      (by
        have key : ∀ (x : X) (w : Fin k → unitInterval), (∃ i, (w i : ℝ) = 0 ∨ (w i : ℝ) = 1) →
            ¬ ∃ a, s a = x ∧ ∀ i, (q.1.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (q.1.1 a).2 i := by
          rintro x w ⟨i, hi⟩ ⟨a, -, ha⟩
          have h0 : 0 ≤ (q.1.1 a).1 i := (q.1.2.1 a).1 i
          have h1 : (q.1.1 a).2 i ≤ 1 := (q.1.2.1 a).2 i
          rcases hi with hi | hi <;> linarith [(ha i).1, (ha i).2]
        rintro (⟨x, w⟩ | ⟨⟩) (⟨x', w'⟩ | ⟨⟩) ⟨h, h'⟩
        · exact Eq.trans (dif_neg (key x w h)) (Eq.symm (dif_neg (key x' w' h')))
        · exact dif_neg (key x w h)
        · exact Eq.symm (dif_neg (key x' w' h'))
        · rfl) q.2
    continuous_toFun := by
      have hf : ∀ a, Continuous fun e : A → (Fin k → ℝ) × (Fin k → ℝ) => e a := continuous_apply
      have hlc : IsLocallyClosed {e : A → (Fin k → ℝ) × (Fin k → ℝ) |
          (∀ a, 0 ≤ (e a).1 ∧ (e a).2 ≤ 1) ∧ (∀ a i, (e a).1 i < (e a).2 i) ∧
          ∀ a a', a ≠ a' → s a = s a' →
            Disjoint (Icc (e a).1 (e a).2) (Icc (e a').1 (e a').2)} := by
        rw [ofPred_and, ofPred_and]
        refine IsLocallyClosed.inter (IsClosed.isLocallyClosed ?_)
          (IsOpen.isLocallyClosed ((?_ : IsOpen _).inter ?_))
        · simp only [ofPred_forall, ofPred_and]
          exact isClosed_iInter fun a =>
            (isClosed_le continuous_const (hf a).fst).inter
              (isClosed_le (hf a).snd continuous_const)
        · simp only [ofPred_forall]
          exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i =>
            isOpen_lt ((continuous_apply i).comp (hf a).fst)
              ((continuous_apply i).comp (hf a).snd)
        · have hD : ∀ a a', IsOpen {e : A → (Fin k → ℝ) × (Fin k → ℝ) |
              Disjoint (Icc (e a).1 (e a).2) (Icc (e a').1 (e a').2)} := by
            intro a a'
            have hc : IsClosed {e : A → (Fin k → ℝ) × (Fin k → ℝ) |
                ∀ i, max ((e a).1 i) ((e a').1 i) ≤ min ((e a).2 i) ((e a').2 i)} := by
              simp only [ofPred_forall]
              exact isClosed_iInter fun i => isClosed_le
                (((continuous_apply i).comp (hf a).fst).max ((continuous_apply i).comp (hf a').fst))
                (((continuous_apply i).comp (hf a).snd).min ((continuous_apply i).comp (hf a').snd))
            convert hc.isOpen_compl using 1
            ext e
            simp only [mem_ofPred_eq, mem_compl_iff, disjoint_iff_inter_eq_empty, Icc_inter_Icc,
              Icc_eq_empty_iff, Pi.le_def, Pi.sup_apply, Pi.inf_apply]
          have H : IsOpen (⋂ a, ⋂ a', {e : A → (Fin k → ℝ) × (Fin k → ℝ) | a ≠ a' → s a = s a' →
              Disjoint (Icc (e a).1 (e a).2) (Icc (e a').1 (e a').2)}) := by
            refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun a' => ?_
            by_cases h : a ≠ a' ∧ s a = s a'
            · convert hD a a' using 1; ext e; exact ⟨fun H => H h.1 h.2, fun H _ _ => H⟩
            · convert isOpen_univ using 1; ext e
              exact ⟨fun _ => trivial, fun _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
          convert H using 1; ext e; simp only [mem_ofPred_eq, mem_iInter]
      have : LocallyCompactSpace (DisjointBoxes k s) := hlc.locallyCompactSpace
      refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
      let v : (Σ _ : X, Fin k → unitInterval) ⊕ Unit → Fin k → ℝ :=
        Sum.elim (fun z i => (z.2 i : ℝ)) fun _ _ => 0
      have hv : Continuous v := Continuous.sumElim (continuous_sigma fun _ =>
        continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) continuous_const
      let S : X → Set ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) :=
        fun x => Sum.inl '' range (Sigma.mk x)
      have hSc : ∀ x, IsClosed (S x) := fun x => isClosedMap_inl _ isClosed_range_sigmaMk
      have hSo : ∀ x, IsOpen (S x) := fun x => isOpenMap_inl _ isOpen_range_sigmaMk
      have hSm : ∀ x w, (Sum.inl ⟨x, w⟩ : (Σ _ : X, Fin k → unitInterval) ⊕ Unit) ∈ S x :=
        fun x w => ⟨⟨x, w⟩, ⟨w, rfl⟩, rfl⟩
      have hSx : ∀ {x x' : X} {w : Fin k → unitInterval},
          (Sum.inl ⟨x', w⟩ : (Σ _ : X, Fin k → unitInterval) ⊕ Unit) ∈ S x → x' = x := by
        rintro x x' w ⟨_, ⟨w', rfl⟩, h⟩; exact (congrArg Sigma.fst (Sum.inl_injective h)).symm
      have hSr : ∀ x, (Sum.inr () : (Σ _ : X, Fin k → unitInterval) ⊕ Unit) ∉ S x := by
        rintro x ⟨_, -, h⟩; exact Sum.inl_ne_inr h
      have hL : ∀ a,
          Continuous fun q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) =>
            (q.1.1 a).1 := fun a =>
        (((continuous_apply a).comp continuous_subtype_val).comp continuous_fst).fst
      have hU : ∀ a,
          Continuous fun q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) =>
            (q.1.1 a).2 := fun a =>
        (((continuous_apply a).comp continuous_subtype_val).comp continuous_fst).snd
      have hV : Continuous fun q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) =>
          v q.2 := hv.comp continuous_snd
      refine LocallyFinite.continuous (f := fun o : Option A => o.elim
          {q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) |
            ∃ a, q.2 ∈ S (s a) ∧ ∀ i, (q.1.1 a).1 i < v q.2 i ∧ v q.2 i < (q.1.1 a).2 i}ᶜ
          fun a => {q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) |
            q.2 ∈ S (s a) ∧ (q.1.1 a).1 ≤ v q.2 ∧ v q.2 ≤ (q.1.1 a).2})
        (locallyFinite_of_finite _) ?_ ?_ ?_
      · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
        by_cases h : ∃ a, q.2 ∈ S (s a) ∧ ∀ i, (q.1.1 a).1 i < v q.2 i ∧ v q.2 i < (q.1.1 a).2 i
        · obtain ⟨a, ha, hi⟩ := h; exact ⟨some a, ha, fun i => (hi i).1.le, fun i => (hi i).2.le⟩
        · exact ⟨none, h⟩
      · rintro (_ | a)
        · refine IsOpen.isClosed_compl ?_
          rw [ofPred_exists]; refine isOpen_iUnion fun a => ?_; rw [ofPred_and, ofPred_forall]
          refine ((hSo (s a)).preimage continuous_snd).inter (isOpen_iInter_of_finite fun i => ?_)
          rw [ofPred_and]
          exact (isOpen_lt ((continuous_apply i).comp (hL a)) ((continuous_apply i).comp hV)).inter
            (isOpen_lt ((continuous_apply i).comp hV) ((continuous_apply i).comp (hU a)))
        · exact ((hSc (s a)).preimage continuous_snd).inter
            ((isClosed_le (hL a) hV).inter (isClosed_le hV (hU a)))
      · rintro (_ | a)
        · refine ContinuousOn.congr (continuousOn_const :
            ContinuousOn (fun _ => (Quot.mk _ (Sum.inr ()) : BoxWedge Y k)) _) ?_
          rintro ⟨e, (⟨x, w⟩ | ⟨⟩)⟩ hq
          · exact dif_neg fun ⟨a, ha, hi⟩ => hq ⟨a, by rw [ha]; exact hSm x w, hi⟩
          · rfl
        · have hH :
              Continuous fun q : DisjointBoxes k s × ((Σ _ : X, Fin k → unitInterval) ⊕ Unit) =>
                (Quot.mk _ (Sum.inl ⟨t a, fun i => projIcc (0 : ℝ) 1 zero_le_one
                  ((v q.2 i - (q.1.1 a).1 i) / ((q.1.1 a).2 i - (q.1.1 a).1 i))⟩) : BoxWedge Y k) :=
            continuous_quot_mk.comp (continuous_inl.comp (continuous_sigmaMk.comp
              (continuous_pi fun i =>
              continuous_projIcc.comp ((((continuous_apply i).comp hV).sub
                ((continuous_apply i).comp (hL a))).div (((continuous_apply i).comp (hU a)).sub
                ((continuous_apply i).comp (hL a))) fun q => (sub_pos.2 (q.1.2.2.1 a i)).ne'))))
          refine hH.continuousOn.congr ?_
          rintro ⟨e, (⟨x, w⟩ | ⟨⟩)⟩ ⟨hS, hle, hge⟩
          · obtain rfl := hSx hS
            by_cases hc : ∃ a', s a' = s a ∧
                ∀ i, (e.1 a').1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 a').2 i
            · have hch : hc.choose = a := by
                by_contra hne; obtain ⟨hs, hi⟩ := hc.choose_spec
                exact disjoint_left.1 (e.2.2.2 _ _ hne hs) (show (fun i => (w i : ℝ)) ∈ Icc _ _ from
                  ⟨fun i => (hi i).1.le, fun i => (hi i).2.le⟩) ⟨hle, hge⟩
              refine (dif_pos hc).trans ?_; simp only [hch]; rfl
            · have hcol : ∃ j, (projIcc (0 : ℝ) 1 zero_le_one
                    (((w j : ℝ) - (e.1 a).1 j) / ((e.1 a).2 j - (e.1 a).1 j)) : ℝ) = 0 ∨
                  (projIcc (0 : ℝ) 1 zero_le_one
                    (((w j : ℝ) - (e.1 a).1 j) / ((e.1 a).2 j - (e.1 a).1 j)) : ℝ) = 1 := by
                obtain ⟨j, hj⟩ : ∃ j, ¬ ((e.1 a).1 j < (w j : ℝ) ∧ (w j : ℝ) < (e.1 a).2 j) := by
                  by_contra h'; exact hc ⟨a, rfl, fun j => not_not.1 fun hj => h' ⟨j, hj⟩⟩
                refine ⟨j, ?_⟩
                rcases not_and_or.1 hj with h | h
                · left; have hw : (w j : ℝ) = (e.1 a).1 j := le_antisymm (not_lt.1 h) (hle j)
                  rw [hw, sub_self, zero_div, projIcc_left]
                · right; have hw : (w j : ℝ) = (e.1 a).2 j := le_antisymm (hge j) (not_lt.1 h)
                  rw [hw, div_self (sub_pos.2 (e.2.2.1 a j)).ne', projIcc_right]
              exact (dif_neg hc).trans (Quot.sound ⟨trivial, hcol⟩)
          · exact absurd hS (hSr _) } :
    C(DisjointBoxes k s × BoxWedge X k, BoxWedge Y k))) e

/-- `f` is a disjoint box map refining the correspondence `(A, s, t)` (Definition 5.8): there is
a labelled family `e ∈ E({B_x}, s)` with `f = Φ(e, A)`, i.e. `f = ⇑(boxMap e t)`. The labelled
datum is `e` (`boxMap`); this predicate is derived and forgets the labels. `A : Type` is fixed by
`s`, `t`; the notion without a fixed correspondence is `∃ A s t` over this predicate.
See more: Lawson–Lipshitz–Sarkar, Khovanov homotopy type, Burnside category, and products, §5.1,
Definitions 5.2, 5.3, 5.5 and 5.8 (pdf pp. 42–43).
Catalogue: qt-def-disjoint-box-map. -/
def IsDisjointBoxMap {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] (s : A → X)
    (t : A → Y) (f : BoxWedge X k → BoxWedge Y k) : Prop :=
  ∃ e : DisjointBoxes k s, f = ⇑(boxMap e t)

end CategoryTheory.BurnsideCube
