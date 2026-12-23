/-
Interchange of stacked and horizontal gluings of representatives.
-/
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.BordismPresentation.Signature.Laws.Assoc
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Model.Good

/-!
# Stacked and horizontal gluings interchange

Four representatives in a square, glued first in the columns and then horizontally, or first in
the rows and then vertically, give bounding 4-manifolds which differ by a homeomorphism matching
the four pieces, and bordisms which differ by a diffeomorphism respecting the collars and matching
the pieces exactly.  So where signatures determine the classes the two gluings have one class.

## Main results

* `BordismPresentation.Signature.stacked_interchange`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Maps on two compact pieces covering a Hausdorff space which agree where the pieces meet glue
to a continuous map. -/
theorem exists_continuous_glue {P Q Z T : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace T]
    {e : P → Z} {e' : Q → Z} (hc : Continuous e ∧ Continuous e')
    (hi : Injective e ∧ Injective e') (hcov : range e ∪ range e' = univ) {u : P → T} {v : Q → T}
    (hu : Continuous u) (hv : Continuous v) (huv : ∀ p q, e p = e' q → u p = v q) :
    ∃ w : Z → T, Continuous w ∧ (∀ p, w (e p) = u p) ∧ ∀ q, w (e' q) = v q := by
  obtain ⟨w, hw, h₁, h₂⟩ := exists_continuous_of_images (hc.1.isClosedEmbedding hi.1)
    (hc.2.isClosedEmbedding hi.2) continuous_id (fun z => hcov.ge (mem_univ z)) hu hv huv
  exact ⟨w, hw, fun p => h₁ _ p rfl, fun q => h₂ _ q rfl⟩

section Interior

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [ChartedSpace H A] [ChartedSpace H B] [ChartedSpace H X]
  [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 X]
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {F : Type}

/-- An interior point of a piece stays off a face of the glued manifold in its boundary, so the
composite inclusion is an orientation preserving local diffeomorphism there. -/
theorem matched_comp_of_interior {j : A → B} {k : B → X}
    {c : EuclideanHalfSpace 1 × F → B} (hc : ∀ y, c (Manifold.halfLineMk 0, y) ∈ I.boundary B)
    {a : A} (ha : I.IsInteriorPoint a)
    (hj : IsLocalDiffeomorphAt I I ∞ j a ∧ oA.PreservesAt oB j a)
    (hk : ∀ b, b ∉ c '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt I I ∞ k b ∧ oB.PreservesAt oX k b) :
    IsLocalDiffeomorphAt I I ∞ (k ∘ j) a ∧ oA.PreservesAt oX (k ∘ j) a :=
  matched_comp hj (hk _ (notMem_zero_of_interior hc ((hj.1.isInteriorPoint_iff (by simp)).1 ha)))

end Interior

variable {A B C : Obj} {f f' f'' : Hom A B} {g g' g'' : Hom B C} {h h' h'' : Hom A C}

variable {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {c₁ : f''.bordism.carrier → h''.bordism.carrier}
  {c₂ : g''.bordism.carrier → h''.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {n₁ : f''.bounding.carrier → h''.bounding.carrier}
  {n₂ : g''.bounding.carrier → h''.bounding.carrier}
  {x : TwoHom f f'} {x' : TwoHom f' f''} {y : TwoHom g g'} {y' : TwoHom g' g''}
  {P : TwoHom f f''} {Q : TwoHom g g''} {S : TwoHom h h'} {T : TwoHom h' h''}
  {L R : TwoHom h h''}
  {pj : x.bordism.carrier → P.bordism.carrier} {pj' : x'.bordism.carrier → P.bordism.carrier}
  {pi : x.bounding.carrier → P.bounding.carrier} {pi' : x'.bounding.carrier → P.bounding.carrier}
  {qj : y.bordism.carrier → Q.bordism.carrier} {qj' : y'.bordism.carrier → Q.bordism.carrier}
  {qi : y.bounding.carrier → Q.bounding.carrier} {qi' : y'.bounding.carrier → Q.bounding.carrier}
  {sj : x.bordism.carrier → S.bordism.carrier} {sj' : y.bordism.carrier → S.bordism.carrier}
  {si : x.bounding.carrier → S.bounding.carrier} {si' : y.bounding.carrier → S.bounding.carrier}
  {tj : x'.bordism.carrier → T.bordism.carrier} {tj' : y'.bordism.carrier → T.bordism.carrier}
  {ti : x'.bounding.carrier → T.bounding.carrier} {ti' : y'.bounding.carrier → T.bounding.carrier}
  {uj : P.bordism.carrier → L.bordism.carrier} {uj' : Q.bordism.carrier → L.bordism.carrier}
  {ui : P.bounding.carrier → L.bounding.carrier} {ui' : Q.bounding.carrier → L.bounding.carrier}
  {rj : S.bordism.carrier → R.bordism.carrier} {rj' : T.bordism.carrier → R.bordism.carrier}
  {ri : S.bounding.carrier → R.bounding.carrier} {ri' : T.bounding.carrier → R.bounding.carrier}
  (hP : IsStackedGluing x x' P pj pj' pi pi') (hQ : IsStackedGluing y y' Q qj qj' qi qi')
  (hS : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y S sj sj' si si')
  (hT : IsCollaredHGluing b₁ b₂ c₁ c₂ l₁ l₂ n₁ n₂ x' y' T tj tj' ti ti')
  (hL : IsCollaredHGluing a₁ a₂ c₁ c₂ k₁ k₂ n₁ n₂ P Q L uj uj' ui ui')
  (hR : IsStackedGluing S T R rj rj' ri ri')

include hP hQ hS hT hL hR

/-- The bounding 4-manifolds of the two groupings of a square are homeomorphic by a map which
matches the four pieces. -/
theorem exists_homeomorph_interchange :
    ∃ Φ : L.bounding.carrier ≃ₜ R.bounding.carrier,
      (∀ a, Φ (ui (pi a)) = ri (si a)) ∧ (∀ a, Φ (ui (pi' a)) = ri' (ti a)) ∧
        (∀ a, Φ (ui' (qi a)) = ri (si' a)) ∧ ∀ a, Φ (ui' (qi' a)) = ri' (ti' a) := by
  obtain ⟨-, -, ⟨pc, pinj, ⟨pcov, piff⟩, -⟩, -, -, -, -, -, pO⟩ := hP
  obtain ⟨-, -, ⟨qc, qinj, ⟨qcov, qiff⟩, -⟩, -, -, -, -, qI, -⟩ := hQ
  obtain ⟨sc, sinj, ⟨scov, siff⟩, -⟩ := hS.bounding
  obtain ⟨tc, tinj, ⟨tcov, tiff⟩, -⟩ := hT.bounding
  obtain ⟨uc, uinj, ⟨ucov, uiff⟩, -⟩ := hL.bounding
  obtain ⟨-, -, ⟨rc, rinj, ⟨rcov, riff⟩, -⟩, -⟩ := hR
  obtain ⟨eP, ceP, eP₁, eP₂⟩ := exists_continuous_glue pc pinj pcov (rc.1.comp sc.1)
    (rc.2.comp tc.1) fun a b hab => by
      obtain ⟨w, rfl, rfl⟩ := (piff a b).1 hab
      exact (riff _ _).2 ⟨l₁ w, (hS.target_left w).symm, (hT.source_left w).symm⟩
  obtain ⟨eQ, ceQ, eQ₁, eQ₂⟩ := exists_continuous_glue qc qinj qcov (rc.1.comp sc.2)
    (rc.2.comp tc.2) fun a b hab => by
      obtain ⟨w, rfl, rfl⟩ := (qiff a b).1 hab
      exact (riff _ _).2 ⟨l₂ w, (hS.target_right w).symm, (hT.source_right w).symm⟩
  obtain ⟨Φ, cΦ, Φ₁, Φ₂⟩ := exists_continuous_glue uc uinj ucov ceP ceQ fun a b hab => by
    obtain ⟨w, rfl, rfl⟩ := (uiff a b).1 hab
    rcases (isVerticalGluing_stack B.bounding).1.1.2.2.1.1.ge (mem_univ w) with
      ⟨⟨u, p⟩, rfl⟩ | ⟨⟨u, p⟩, rfl⟩
    · exact (congrArg eP (pO u p).1).trans ((eP₁ _).trans
        ((congrArg ri ((siff _ _).2 ⟨(u, p), rfl, rfl⟩)).trans
          ((eQ₁ _).symm.trans (congrArg eQ (qI u p).1).symm)))
    · exact (congrArg eP (pO u p).2).trans ((eP₂ _).trans
        ((congrArg ri' ((tiff _ _).2 ⟨(u, p), rfl, rfl⟩)).trans
          ((eQ₂ _).symm.trans (congrArg eQ (qI u p).2).symm)))
  obtain ⟨eS, ceS, eS₁, eS₂⟩ := exists_continuous_glue sc sinj scov (uc.1.comp pc.1)
    (uc.2.comp qc.1) fun a b hab => by
      obtain ⟨⟨u, p⟩, rfl, rfl⟩ := (siff a b).1 hab
      exact (uiff _ _).2 ⟨(stackLeft u, p), (pO u p).1.symm, (qI u p).1.symm⟩
  obtain ⟨eT, ceT, eT₁, eT₂⟩ := exists_continuous_glue tc tinj tcov (uc.1.comp pc.2)
    (uc.2.comp qc.2) fun a b hab => by
      obtain ⟨⟨u, p⟩, rfl, rfl⟩ := (tiff a b).1 hab
      exact (uiff _ _).2 ⟨(stackRight u, p), (pO u p).2.symm, (qI u p).2.symm⟩
  obtain ⟨Ψ, cΨ, Ψ₁, Ψ₂⟩ := exists_continuous_glue rc rinj rcov ceS ceT fun a b hab => by
    obtain ⟨w, rfl, rfl⟩ := (riff a b).1 hab
    rcases hS.target.isGluing.2.1.2.2.1.1.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact (congrArg eS (hS.target_left v)).trans ((eS₁ _).trans
        ((congrArg ui ((piff _ _).2 ⟨v, rfl, rfl⟩)).trans
          ((eT₁ _).symm.trans (congrArg eT (hT.source_left v)).symm)))
    · exact (congrArg eS (hS.target_right v)).trans ((eS₂ _).trans
        ((congrArg ui' ((qiff _ _).2 ⟨v, rfl, rfl⟩)).trans
          ((eT₂ _).symm.trans (congrArg eT (hT.source_right v)).symm)))
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z => by
    rcases ucov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases pcov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · simp only [Φ₁, eP₁, Ψ₁, eS₁, comp_apply]
      · simp only [Φ₁, eP₂, Ψ₂, eT₁, comp_apply]
    · rcases qcov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · simp only [Φ₂, eQ₁, Ψ₁, eS₂, comp_apply]
      · simp only [Φ₂, eQ₂, Ψ₂, eT₂, comp_apply]
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z => by
    rcases rcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases scov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · simp only [Ψ₁, eS₁, Φ₁, eP₁, comp_apply]
      · simp only [Ψ₁, eS₂, Φ₂, eQ₁, comp_apply]
    · rcases tcov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · simp only [Ψ₂, eT₁, Φ₁, eP₂, comp_apply]
      · simp only [Ψ₂, eT₂, Φ₂, eQ₂, comp_apply]
  exact ⟨⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, cΦ, cΨ⟩, fun a => (Φ₁ _).trans (eP₁ a),
    fun a => (Φ₁ _).trans (eP₂ a), fun a => (Φ₂ _).trans (eQ₁ a), fun a => (Φ₂ _).trans (eQ₂ a)⟩

variable {Φ : L.bounding.carrier ≃ₜ R.bounding.carrier}
  (e₁ : ∀ a, Φ (ui (pi a)) = ri (si a)) (e₂ : ∀ a, Φ (ui (pi' a)) = ri' (ti a))
  (e₃ : ∀ a, Φ (ui' (qi a)) = ri (si' a)) (e₄ : ∀ a, Φ (ui' (qi' a)) = ri' (ti' a))
include e₁ e₂ e₃ e₄

/-- The homeomorphism carries the boundary onto the boundary. -/
theorem image_range_boundaryIncl_interchange :
    Φ '' range L.boundaryIncl = range R.boundaryIncl := by
  obtain ⟨hXb, -, -, pS, pT, pX, pX', pI, -⟩ := hP
  obtain ⟨hYb, -, -, qS, qT, qX, qX', -, qO⟩ := hQ
  rw [range_boundaryIncl_eq, hR.range_boundaryIncl, middleFaces, middleFaces, middleFaces,
    range_eq_union_image (k := L.boundaryIncl ∘ L.inclSource) (i := ui) (j := ui')
      hS.source.isGluing.2.1.2.2.1.1 hL.source_left hL.source_right,
    range_eq_union_image (k := L.boundaryIncl ∘ L.inclTarget) (i := ui) (j := ui')
      hT.target.isGluing.2.1.2.2.1.1 hL.target_left hL.target_right,
    range_eq_union_image (k := L.boundaryIncl ∘ L.inclBordism) (i := ui) (j := ui')
      hL.bordism.2.2.1.2.2.1.1 hL.bordism_left hL.bordism_right,
    show L.boundaryIncl ∘ L.inclIn = ui ∘ P.boundaryIncl ∘ P.inclIn from funext hL.side_in,
    show L.boundaryIncl ∘ L.inclOut = ui' ∘ Q.boundaryIncl ∘ Q.inclOut from funext hL.side_out,
    range_eq_union_image (k := S.boundaryIncl ∘ S.inclSource) (i := si) (j := si')
      hS.source.isGluing.2.1.2.2.1.1 hS.source_left hS.source_right,
    range_eq_union_image (k := T.boundaryIncl ∘ T.inclTarget) (i := ti) (j := ti')
      hT.target.isGluing.2.1.2.2.1.1 hT.target_left hT.target_right,
    range_eq_union_image (k := S.boundaryIncl ∘ S.inclBordism) (i := si) (j := si')
      hS.bordism.2.2.1.2.2.1.1 hS.bordism_left hS.bordism_right,
    range_eq_union_image (k := T.boundaryIncl ∘ T.inclBordism) (i := ti) (j := ti')
      hT.bordism.2.2.1.2.2.1.1 hT.bordism_left hT.bordism_right,
    show S.boundaryIncl ∘ S.inclIn = si ∘ x.boundaryIncl ∘ x.inclIn from funext hS.side_in,
    show S.boundaryIncl ∘ S.inclOut = si' ∘ y.boundaryIncl ∘ y.inclOut from funext hS.side_out,
    show T.boundaryIncl ∘ T.inclIn = ti ∘ x'.boundaryIncl ∘ x'.inclIn from funext hT.side_in,
    show T.boundaryIncl ∘ T.inclOut = ti' ∘ y'.boundaryIncl ∘ y'.inclOut from funext hT.side_out,
    range_comp ui, range_comp ui', range_comp si, range_comp si', range_comp ti, range_comp ti',
    show (fun q => P.boundaryIncl (P.inclSource q)) = pi ∘ x.boundaryIncl ∘ x.inclSource from
      funext pS,
    show (fun q => P.boundaryIncl (P.inclTarget q)) = pi' ∘ x'.boundaryIncl ∘ x'.inclTarget from
      funext pT,
    show (fun q => Q.boundaryIncl (Q.inclSource q)) = qi ∘ y.boundaryIncl ∘ y.inclSource from
      funext qS,
    show (fun q => Q.boundaryIncl (Q.inclTarget q)) = qi' ∘ y'.boundaryIncl ∘ y'.inclTarget from
      funext qT,
    range_eq_union_image (k := fun q => P.boundaryIncl (P.inclBordism q)) (i := pi) (j := pi')
      hXb.1.2.2.1.1 pX pX',
    range_eq_union_image (k := fun q => Q.boundaryIncl (Q.inclBordism q)) (i := qi) (j := qi')
      hYb.1.2.2.1.1 qX qX',
    range_eq_union_image (k := P.boundaryIncl ∘ P.inclIn) (i := pi) (j := pi')
      (isVerticalGluing_stack A.bounding).1.1.2.2.1.1
      (fun q => (pI q.1 q.2).1) (fun q => (pI q.1 q.2).2),
    range_eq_union_image (k := Q.boundaryIncl ∘ Q.inclOut) (i := qi) (j := qi')
      (isVerticalGluing_stack C.bounding.reverse).1.1.2.2.1.1
      (fun q => (qO q.1 q.2).1) (fun q => (qO q.1 q.2).2)]
  simp only [image_union, ← range_comp, Function.comp_def, e₁, e₂, e₃, e₄]
  ac_rfl

/-- The homeomorphism is an orientation preserving local diffeomorphism on a dense set. -/
theorem exists_dense_interchange :
    ∃ D : Set L.bounding.carrier, Dense D ∧ ∀ z ∈ D,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
          ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ Φ z ∧
        L.bounding.orientation.PreservesAt R.bounding.orientation Φ z := by
  obtain ⟨-, -, ⟨pc, -, ⟨pcov, -⟩, pl, pl', -⟩, -⟩ := hP
  obtain ⟨-, -, ⟨qc, -, ⟨qcov, -⟩, ql, ql', -⟩, -⟩ := hQ
  obtain ⟨-, -, -, sl, sl', -⟩ := hS.bounding
  obtain ⟨-, -, -, tl, tl', -⟩ := hT.bounding
  obtain ⟨uc, -, ⟨ucov, -⟩, ul, ul', -⟩ := hL.bounding
  obtain ⟨-, -, ⟨-, -, -, rl, rl', -⟩, -⟩ := hR
  let J := (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
  refine ⟨(ui ∘ pi) '' J.interior _ ∪ (ui ∘ pi') '' J.interior _ ∪
      ((ui' ∘ qi) '' J.interior _ ∪ (ui' ∘ qi') '' J.interior _), fun z => ?_, ?_⟩
  · rcases ucov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases pcov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact closure_mono (subset_union_left.trans subset_union_left)
          (image_closure_subset_closure_image (uc.1.comp pc.1) ⟨w, J.dense_interior w, rfl⟩)
      · exact closure_mono (subset_union_right.trans subset_union_left)
          (image_closure_subset_closure_image (uc.1.comp pc.2) ⟨w, J.dense_interior w, rfl⟩)
    · rcases qcov.ge (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact closure_mono (subset_union_left.trans subset_union_right)
          (image_closure_subset_closure_image (uc.2.comp qc.1) ⟨w, J.dense_interior w, rfl⟩)
      · exact closure_mono (subset_union_right.trans subset_union_right)
          (image_closure_subset_closure_image (uc.2.comp qc.2) ⟨w, J.dense_interior w, rfl⟩)
  rintro _ ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact matched_of_comp (j := ui ∘ pi) e₁
      (matched_comp_of_interior (c := P.collarOut) (fun _ => boundaryIncl_mem_boundary P _) ha
        (pl a (notMem_zero_of_interior (c := x.collarTarget)
          (fun _ => boundaryIncl_mem_boundary x _) ha)) ul)
      (matched_comp_of_interior (c := S.collarTarget) (fun _ => boundaryIncl_mem_boundary S _) ha
        (sl a (notMem_zero_of_interior (c := x.collarOut)
          (fun _ => boundaryIncl_mem_boundary x _) ha)) rl)
  · exact matched_of_comp (j := ui ∘ pi') e₂
      (matched_comp_of_interior (c := P.collarOut) (fun _ => boundaryIncl_mem_boundary P _) ha
        (pl' a (notMem_zero_of_interior (c := x'.collarSource)
          (fun _ => boundaryIncl_mem_boundary x' _) ha)) ul)
      (matched_comp_of_interior (c := T.collarSource) (fun _ => boundaryIncl_mem_boundary T _) ha
        (tl a (notMem_zero_of_interior (c := x'.collarOut)
          (fun _ => boundaryIncl_mem_boundary x' _) ha)) rl')
  · exact matched_of_comp (j := ui' ∘ qi) e₃
      (matched_comp_of_interior (c := Q.collarIn) (fun _ => boundaryIncl_mem_boundary Q _) ha
        (ql a (notMem_zero_of_interior (c := y.collarTarget)
          (fun _ => boundaryIncl_mem_boundary y _) ha)) ul')
      (matched_comp_of_interior (c := S.collarTarget) (fun _ => boundaryIncl_mem_boundary S _) ha
        (sl' a (notMem_zero_of_interior (c := y.collarIn)
          (fun _ => boundaryIncl_mem_boundary y _) ha)) rl)
  · exact matched_of_comp (j := ui' ∘ qi') e₄
      (matched_comp_of_interior (c := Q.collarIn) (fun _ => boundaryIncl_mem_boundary Q _) ha
        (ql' a (notMem_zero_of_interior (c := y'.collarSource)
          (fun _ => boundaryIncl_mem_boundary y' _) ha)) ul')
      (matched_comp_of_interior (c := T.collarSource) (fun _ => boundaryIncl_mem_boundary T _) ha
        (tl' a (notMem_zero_of_interior (c := y'.collarIn)
          (fun _ => boundaryIncl_mem_boundary y' _) ha)) rl')

omit e₁ e₂ e₃ e₄

/-- **Stacked and horizontal gluings interchange**, where signatures determine the classes. -/
theorem stacked_interchange (hdet : WeightsDetermine A C) : TwoClass.mk L = TwoClass.mk R := by
  obtain ⟨e, e', he₁, he₂, he₁', he₂', hH⟩ := hP.1.exists_isHorizontalGluing hS.bordism
    hT.bordism hQ.1 hR.1 hP.2.1 hQ.2.1 hR.2.1
  obtain ⟨ψ, hψ, hψ₁, hψ₂, δ, hδ, hs, ht, hin, hout⟩ :=
    exists_diffeomorph_of_isHorizontalGluing hL.bordism hH (Diffeomorph.refl _ _ _)
      (Diffeomorph.refl _ _ _) (Manifold.Orientation.preserves_diffeomorph_refl _)
      (Manifold.Orientation.preserves_diffeomorph_refl _) one_pos
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨Φ, e₁, e₂, e₃, e₄⟩ := exists_homeomorph_interchange hP hQ hS hT hL hR
  obtain ⟨D, hD, hΦ⟩ := exists_dense_interchange hP hQ hS hT hL hR e₁ e₂ e₃ e₄
  have hbd := image_range_boundaryIncl_interchange hP hQ hS hT hL hR e₁ e₂ e₃ e₄
  have key : ∀ p, Φ (L.boundaryIncl (L.inclBordism p)) = R.boundaryIncl (R.inclBordism (ψ p)) := by
    obtain ⟨hXb, -, -, -, -, pX, pX', -, -⟩ := hP
    obtain ⟨hYb, -, -, -, -, qX, qX', -, -⟩ := hQ
    obtain ⟨-, -, -, -, -, rX, rX', -, -⟩ := hR
    intro p
    rcases hL.bordism.2.2.1.2.2.1.1.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases hXb.1.2.2.1.1.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [hL.bordism_left, pX, e₁, hψ₁, Diffeomorph.coe_refl, id_eq, he₁, rX, hS.bordism_left]
      · rw [hL.bordism_left, pX', e₂, hψ₁, Diffeomorph.coe_refl, id_eq, he₂, rX', hT.bordism_left]
    · rcases hYb.1.2.2.1.1.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [hL.bordism_right, qX, e₃, hψ₂, Diffeomorph.coe_refl, id_eq, he₁', rX, hS.bordism_right]
      · rw [hL.bordism_right, qX', e₄, hψ₂, Diffeomorph.coe_refl, id_eq, he₂', rX',
          hT.bordism_right]
  refine IsRelated.mk_eq_mk hdet ⟨ψ, ⟨hψ, δ, hδ, hs, ht, hin, hout⟩,
    fun U U' hU hU' hUU' s => ?_⟩
  refine L.bounding.isSignature_iff_of_homeomorph finrank_closedModel finrank_closedModel Φ
    (fun z => ?_) hD (fun z hz _ => hΦ z hz) hU (fun z => ?_) s
  · rw [boundary_eq_range, boundary_eq_range, ← hbd, Φ.injective.mem_set_image]
  · obtain rfl : (⟨Φ ⁻¹' U', U'.2.preimage Φ.continuous⟩ : Opens L.bounding.carrier) = U :=
      eq_of_inclBordism_mem_iff L (hU'.preimage Φ.continuous) hU fun p => by
        show Φ _ ∈ U' ↔ _
        rw [key]
        exact (hUU' p).symm
    rfl

end BordismPresentation.Signature

end
