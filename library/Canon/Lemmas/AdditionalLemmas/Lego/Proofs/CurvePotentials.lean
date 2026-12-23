/-
The labels of the moves of a surface whose markings have two curves, from labels of its curves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurveCocycle
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurvePlaces

/-!
# From labels of curves to labels of moves

Flat labels of the moves of a surface whose markings have two curves give a cocycle on its essential
curves, and for each essential curve a function on the standard markings with this curve.  If the
cocycle is the difference of a function on the pairs of curves of one marking, then the labels are the
differences of a function on the classes of standard markings: every move keeps a curve, and so do the
steps with the label `1` which join the markings of one class.

## Main definitions

* `AdditionalLemmas.Lego.IsEssentialLabel θ e L G`: the cocycle and the functions.

## Main results

* `AdditionalLemmas.Lego.IsFlat.exists_essentialLabel`: their existence.
* `AdditionalLemmas.Lego.IsEssentialLabel.exists_potential`: the function on the classes.
* `AdditionalLemmas.Lego.IsEssentialLabel.eq_nearLabel_mul`: the functions on markings of one class.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

/-- A homeomorphism pulls labels which cancel round triangles back to such labels. -/
theorem isCocycle_comp {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : T ≃ₜ S)
    {Γ : Type*} [Group Γ] {L : {C : Set S // IsEssentialCurve C} →
      {C : Set S // IsEssentialCurve C} → Γ} (h : IsCocycle (curveComplex S) L) :
    IsCocycle (curveComplex T) fun C D => L (literalGraphCongr e C) (literalGraphCongr e D) := by
  have hadj : ∀ {C D}, (literalGraph T).Adj C D →
      (literalGraph S).Adj (literalGraphCongr e C) (literalGraphCongr e D) :=
    fun h => (literalGraphCongr e).map_adj_iff.2 h
  refine ⟨fun C D h' => h.mul_symm _ _ (hadj h'), fun C p hp => ?_⟩
  match p, hp with
  | .cons h1 (.cons h2 (.cons h3 .nil)), _ =>
    exact h.cell _ (.cons (hadj h1) (.cons (hadj h2) (.cons (hadj h3) .nil))) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-- A pointed curve which does not lie in the place of a step is kept. -/
theorem carries_of_agreeOutside {M N : Marking X} {U V : Set S} {q : Set S × S}
    (h : Marking.AgreeOutside V M N) (hq : Carries U M q) (hqV : ¬ q.1 ⊆ V) : Carries U N q :=
  ⟨(h.2.2.1.subset ⟨hq.1, hqV⟩).1, hq.2.1, hq.2.2.1, (h.2.2.2.1.subset ⟨hq.2.2.2, disjoint_left.1
    ((curve_subset_or_disjoint h.1 hq.1).resolve_left hqV) hq.2.2.1⟩).1⟩

/-- Every place of moves misses a curve of a marking with two curves. -/
theorem exists_curve_of_isMovePiece (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) {M : Marking X}
    {V : Set S} (hV : Marking.IsMovePiece V) (hM : M.IsAdapted V) : ∃ c ∈ M.curves, ¬ c ⊆ V := by
  by_contra! h
  have h1 := ((isPieceCount X).movePiece_iff M V hM).1 hV
  have h2 := ncard_inner_interior hS M
  rw [show inner M (I.interior S) = inner M V from Set.ext fun c =>
    ⟨fun hc => ⟨hc.1, h c hc.1⟩, fun hc => ⟨hc.1, curve_subset_interior M hc.1⟩⟩] at h2
  omega

variable [FiniteDimensional ℝ E] [T2Space S] {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {T : Type*} [TopologicalSpace T] {e : T ≃ₜ ↥(I.interior S)}

/-- **Markings of one class** are joined by steps with the label `1`. -/
theorem exists_chain_step (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0)
    {A B : StandardMarking X} (h : cls A = cls B) :
    Relation.ReflTransGen (fun A B : StandardMarking X => cls A = cls B ∧ ∃ V,
      Marking.IsMovePiece V ∧ Marking.AgreeOutside V A.1 B.1 ∧ stepLabel θ A B = 1) A B := by
  refine Relation.ReflTransGen.mono ?_ _ _ (exists_chain_insideWalk hS h)
  rintro A B ⟨e, V, hV, hag, hp⟩
  refine ⟨e, V, hV, hag, ?_⟩
  rw [← hθ.walkLabel_eq_stepLabel h4 hS hV hag hp, walkLabel_copy]
  rfl

/-- `L` is a cocycle on the essential curves of a copy of the interior of the surface.  For each
essential curve `C` the labels of the steps which keep its place are the differences of the function
`G C` on the standard markings, and `L C D` is the constant by which `G C` and `G D` differ. -/
structure IsEssentialLabel (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    (e : T ≃ₜ ↥(I.interior S)) (L : {C : Set T // IsEssentialCurve C} →
      {C : Set T // IsEssentialCurve C} → Γ)
    (G : {C : Set T // IsEssentialCurve C} → StandardMarking X → Γ) : Prop where
  /-- Triangles of disjoint curves. -/
  isCocycle : IsCocycle (curveComplex T) L
  /-- Steps which keep a curve. -/
  step : ∀ {C M N V}, place e C.1 ∈ M.1.curves → Marking.IsMovePiece V → ¬ place e C.1 ⊆ V →
    Marking.AgreeOutside V M.1 N.1 → G C N = G C M * stepLabel θ M N
  /-- Two curves of one marking. -/
  transition : ∀ {C D M}, place e C.1 ∈ M.1.curves → place e D.1 ∈ M.1.curves →
    G C M = L C D * G D M

/-- **Labels of essential curves.**  Flat labels of the moves of a surface whose markings have two
curves are given by a cocycle on the essential curves and by functions for these curves. -/
theorem IsFlat.exists_essentialLabel (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4)
    (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) (e : T ≃ₜ ↥(I.interior S)) :
    ∃ L G, IsEssentialLabel θ e L G := by
  classical
  obtain ⟨F, t, hF⟩ := hθ.exists_curveLabel h4 hS hk
  let w : {C : Set T // IsEssentialCurve C} → Set S × S := fun C => pointed (literalGraphCongr e C)
  have hw : ∀ C, IsPointedCurve I (w C) := fun C => isPointedCurve_pointed _
  have hw' : ∀ C, (w C).1 = place e C.1 := fun C => image_image _ _ _
  have hM : ∀ {M : StandardMarking X} {q : Set S × S}, Carries (I.interior S) M.1 q →
      IsPointedCurve I q := fun {M q} hq =>
    ⟨⟨hq.2.1, isEssentialCurve_of_mem_inner (isAdapted_interior (isConnected_interior X hS) M.1)
      ⟨hq.1, hq.2.1⟩⟩, hq.2.2.1⟩
  let G : {C : Set T // IsEssentialCurve C} → StandardMarking X → Γ := fun C M =>
    if h : ∃ p, Carries (I.interior S) M.1 (place e C.1, p) then
      pairLabel I t (w C) (place e C.1, h.choose) * F (place e C.1, h.choose) M else 1
  have hG : ∀ {C M p}, Carries (I.interior S) M.1 (place e C.1, p) →
      G C M = pairLabel I t (w C) (place e C.1, p) * F (place e C.1, p) M := fun {C M p} hp => by
    have hex : ∃ p, Carries (I.interior S) M.1 (place e C.1, p) := ⟨p, hp⟩
    have : hex.choose = p := (M.1.existsUnique_point _ hp.1).unique
      ⟨hex.choose_spec.2.2.2, hex.choose_spec.2.2.1⟩ ⟨hp.2.2.2, hp.2.2.1⟩
    simp only [G, dif_pos hex, this]
  refine ⟨fun C D => pairLabel I t (w C) (w D), G, isCocycle_comp e (hF.isCocycle hS hk),
    fun {C M N V} hC hV hCV h => ?_, fun {C D M} hC hD => ?_⟩
  · obtain ⟨p, hp⟩ := exists_carries hC (curve_subset_interior M.1 hC)
    rw [hG hp, hG (carries_of_agreeOutside h hp hCV), hF.step _ hp hV hCV h, mul_assoc]
  · obtain ⟨p, hp⟩ := exists_carries hC (curve_subset_interior M.1 hC)
    obtain ⟨q, hq⟩ := exists_carries hD (curve_subset_interior M.1 hD)
    have hp' := hM hp
    have hq' := hM hq
    have hCD : place e C.1 = place e D.1 ∨ Disjoint (place e C.1) (place e D.1) :=
      or_iff_not_imp_left.2 (M.1.pairwise_disjoint hC hD)
    have key : F (place e C.1, p) M =
        pairLabel I t (place e C.1, p) (place e D.1, q) * F (place e D.1, q) M := by
      by_cases h : place e C.1 = place e D.1
      · have : (place e C.1, p) = (place e D.1, q) := Prod.ext h
          ((M.1.existsUnique_point _ hp.1).unique ⟨hp.2.2.2, hp.2.2.1⟩ ⟨hq.2.2.2, h ▸ hq.2.2.1⟩)
        rw [this, hF.pairLabel_self hS hk hq', one_mul]
      · rw [hF.transition hp hq]
        exact congrArg (· * _) (if_pos (compat_of_mem_inner (isAdapted_interior
          (isConnected_interior X hS) M.1) ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ h)).symm
    rw [hG hp, hG hq, key, ← mul_assoc, ← mul_assoc,
      hF.pairLabel_mul hS hk (hw C) hp' hq' (.inl (hw' C)) hCD (by rw [hw' C]; exact hCD),
      hF.pairLabel_mul hS hk (hw C) (hw D) hq' (by rw [hw' C, hw' D]; exact hCD) (.inl (hw' D))
        (by rw [hw' C]; exact hCD)]

namespace IsEssentialLabel

/-- **From curves to moves.**  Flat labels of the moves of a surface whose markings have two curves
are the differences of a function on the classes, if the labels of the two curves of each marking are
the differences of a function. -/
theorem exists_potential {L : {C : Set T // IsEssentialCurve C} →
      {C : Set T // IsEssentialCurve C} → Γ}
    {G : {C : Set T // IsEssentialCurve C} → StandardMarking X → Γ}
    (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4)
    (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) {ψ : {C : Set T // IsEssentialCurve C} → Γ}
    (hψ : ∀ {C D} {M : StandardMarking X}, place e C.1 ∈ M.1.curves → place e D.1 ∈ M.1.curves →
      Disjoint C.1 D.1 → L C D = (ψ C)⁻¹ * ψ D) :
    ∃ f : StandardMarkingClass X → Γ, ∀ a b, (Surface.legoGraph X).Adj a b →
      θ a b = (f a)⁻¹ * f b := by
  classical
  -- the function on the markings
  obtain ⟨f, hf⟩ : ∃ f : StandardMarking X → Γ, ∀ M (C : {C : Set T // IsEssentialCurve C}),
      place e C.1 ∈ M.1.curves → f M = ψ C * G C M := by
    refine ⟨fun M => if h : ∃ C : {C : Set T // IsEssentialCurve C}, place e C.1 ∈ M.1.curves then
      ψ h.choose * G h.choose M else 1, fun M C hC => ?_⟩
    have hex : ∃ C : {C : Set T // IsEssentialCurve C}, place e C.1 ∈ M.1.curves := ⟨C, hC⟩
    simp only [dif_pos hex]
    have hD := hex.choose_spec
    by_cases h : place e hex.choose.1 = place e C.1
    · rw [Subtype.ext (place_injective h)]
    · rw [hG.transition hD hC, hψ hD hC (disjoint_place.1 (M.1.pairwise_disjoint hD hC h))]
      group
  have hstep : ∀ {M N : StandardMarking X} {V : Set S}, Marking.IsMovePiece V →
      Marking.AgreeOutside V M.1 N.1 → f N = f M * stepLabel θ M N := by
    intro M N V hV h
    obtain ⟨c, hc, hcV⟩ := exists_curve_of_isMovePiece hS hk hV h.1
    obtain ⟨C, rfl⟩ := exists_place (e := e) hS hc
    rw [hf M C hc, hf N C (h.2.2.1.subset ⟨hc, hcV⟩).1, hG.step hc hV hcV h, mul_assoc]
  -- it is constant on the classes
  have hcls : ∀ {M N : StandardMarking X}, cls M = cls N → f M = f N := by
    intro M N h
    have hc := exists_chain_step hθ h4 hS h
    clear h
    induction hc with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨-, V, hV, hag, h1⟩ := h
      rw [hstep hV hag, ih, h1, mul_one]
  have hsur : ∀ a : StandardMarkingClass X, ∃ M : StandardMarking X, cls M = a :=
    fun ⟨_, A, hA, hA'⟩ => ⟨⟨A, hA'⟩, Subtype.ext hA⟩
  choose s hs using hsur
  refine ⟨f ∘ s, fun a b h => ?_⟩
  obtain ⟨A, B, hA, hB, V, p, hV, hag, hp, e⟩ := exists_insideWalk_of_adj hS h
  rw [Function.comp_apply, Function.comp_apply, hcls ((hs a).trans hA.symm),
    hcls ((hs b).trans hB.symm), hstep hV hag, inv_mul_cancel_left,
    ← hθ.walkLabel_eq_stepLabel h4 hS hV hag hp, ← walkLabel_copy p hA hB, e]
  exact (mul_one _).symm

/-- **Markings of one class.**  On markings of one class the functions of two curves differ by the
label of these curves. -/
theorem eq_nearLabel_mul {k : ℕ} {U : TopologicalSpace.Opens (standard k)}
    [CompactSpace (standard k)] [ConnectedSpace U] {e : U ≃ₜ ↥(I.interior S)}
    {L : {C : Set U // IsEssentialCurve C} → {C : Set U // IsEssentialCurve C} → Γ}
    {G : {C : Set U // IsEssentialCurve C} → StandardMarking X → Γ}
    (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4)
    (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) {A B : StandardMarking X} (h : cls A = cls B)
    {C D : {C : Set U // IsEssentialCurve C}} (hC : place e C.1 ∈ A.1.curves)
    (hD : place e D.1 ∈ B.1.curves) : G C A = nearLabel L C D * G D B := by
  have hL : ∀ {M : StandardMarking X} {C D : {C : Set U // IsEssentialCurve C}},
      place e C.1 ∈ M.1.curves → place e D.1 ∈ M.1.curves → G C M = nearLabel L C D * G D M :=
    fun {M C D} hC hD => by
      by_cases h : place e C.1 = place e D.1
      · rw [Subtype.ext (place_injective h), nearLabel_self hG.isCocycle, one_mul]
      · rw [nearLabel_eq hG.isCocycle (disjoint_place.1 (M.1.pairwise_disjoint hC hD h)),
          hG.transition hC hD]
  have hc := exists_chain_step hθ h4 hS h
  clear h
  induction hc generalizing D with
  | refl => exact hL hC hD
  | @tail B B' h' h ih =>
    obtain ⟨hBB', V, hV, hag, h1⟩ := h
    have hAB : cls A = cls B := by
      clear ih h1 hag hV V hBB' hD
      induction h' with
      | refl => rfl
      | tail _ h ih => exact ih.trans h.1
    obtain ⟨c, hc, hcV⟩ := exists_curve_of_isMovePiece hS hk hV hag.1
    obtain ⟨Z, rfl⟩ := exists_place (e := e) hS hc
    have hc' := (hag.2.2.1.subset ⟨hc, hcV⟩).1
    rw [ih hc, ← nearLabel_mul hG.isCocycle (near_of_toClass_eq hS (congrArg Subtype.val hAB) hC hc)
      (near_of_toClass_eq hS rfl hc' hD)
      (near_of_toClass_eq hS (congrArg Subtype.val (hAB.trans hBB')) hC hD), mul_assoc,
      ← hL hc' hD, hG.step hc hV hcV hag, h1, mul_one]

end IsEssentialLabel

end AdditionalLemmas.Lego
