/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.DropLayers
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Presentation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Erasing the further part of a refinement

A presentation of a refinement without link components gives a presentation of the filling with
the same value: the further strands are coloured by the unit object, of degree `1`, and their
coupons carry identities, so they cross the others freely.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_of_refinement`: the presentation.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  (V : ι → C)

/-- A row of unit colours in other names. -/
theorem rowUnitIso_map (e : ι' → ι) : ∀ (r : List (G × ι'))
    (h : ∀ a ∈ r.map (Prod.map id e), V a.2 = 𝟙_ C) (h' : ∀ a ∈ r, V (e a.2) = 𝟙_ C),
    (rowUnitIso S V (r.map (Prod.map id e)) h).hom =
      eqToHom (rowObj_map S V e r) ≫ (rowUnitIso S (fun a => V (e a)) r h').hom
  | [], _, _ => (Category.id_comp _).symm
  | a :: r, h, h' => by
    have ih := rowUnitIso_map e r (fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun b hb => h' b (List.mem_cons_of_mem a hb)
    have key : ∀ {A B B' : C} (u : A ⟶ 𝟙_ C) (hB : B = B') (y : B ⟶ 𝟙_ C) (y' : B' ⟶ 𝟙_ C),
        y = eqToHom hB ≫ y' →
        (u ⊗ₘ y) ≫ (λ_ (𝟙_ C)).hom =
          eqToHom (congrArg (A ⊗ ·) hB) ≫ (u ⊗ₘ y') ≫ (λ_ (𝟙_ C)).hom := by
      rintro A B _ u rfl y y' rfl
      simp
    exact key _ (rowObj_map S V e r) _ _ ih

end Rows

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Labels

variable {P Pu : Filling S φ} {j : P.bare.W → Pu.bare.W} (I : P.GraphImage Pu j) {l : ℕ}

/-- A kept label, in the labels of the part. -/
def partLabel : Pu.graph.Arc ⊕ Fin l → Option (P.graph.Arc ⊕ Fin l) :=
  open Classical in
  Sum.elim (fun a => if h : ∃ a', arcImage I a' = a then some (.inl h.choose) else none)
    fun i => some (.inr i)

/-- The labels of the part keep their names. -/
theorem partLabel_liftLabel (b : P.graph.Arc ⊕ Fin l) :
    partLabel I (liftLabel I b) = some b := by
  rcases b with a | i
  · have h : ∃ a', arcImage I a' = arcImage I a := ⟨a, rfl⟩
    simp only [liftLabel, Sum.map_inl, partLabel, Sum.elim_inl, dif_pos h,
      arcImage_injective I h.choose_spec]
  · rfl

/-- The kept labels are those with names in the part. -/
theorem isSome_partLabel (b : Pu.graph.Arc ⊕ Fin l) :
    (partLabel I b).isSome = keptLabel I b := by
  rcases b with a | i
  · by_cases h : ∃ a', arcImage I a' = a
    · obtain ⟨a', rfl⟩ := h
      have e := partLabel_liftLabel I (l := l) (.inl a')
      simp only [liftLabel, Sum.map_inl] at e
      rw [e, (keptLabel_inl_iff I (arcImage I a')).2 ⟨a', rfl⟩]
      rfl
    · simp only [partLabel, Sum.elim_inl, dif_neg h]
      exact (Bool.eq_false_iff.2 fun e => h ((keptLabel_inl_iff I a).1 e)).symm
  · rfl

/-- A kept passing strand keeps its element and label. -/
theorem keptSegment_inr (g : G) (b : Pu.graph.Arc ⊕ Fin l) :
    keptSegment I (.inr (g, b)) = (partLabel I b).map fun b' => .inr (g, b') := by
  rcases b with a | i
  · by_cases h : ∃ a', arcImage I a' = a
    · obtain ⟨a', rfl⟩ := h
      have e := partLabel_liftLabel I (l := l) (.inl a')
      simp only [liftLabel, Sum.map_inl] at e
      rw [keptSegment_arcImage, e]
      rfl
    · rw [keptSegment_inr_none I g h]
      simp only [partLabel, Sum.elim_inl, dif_neg h]
      rfl
  · rfl

/-- A coupon is kept as a coupon, if at all. -/
theorem keptSegment_inl_eq_some {c : Fin Pu.graph.coupons}
    {o : Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l))}
    (h : keptSegment I (.inl c) = some o) : ∃ c', I.index c' = c ∧ o = .inl c' := by
  simp only [keptSegment, Sum.elim_inl] at h
  split at h
  · rename_i hc
    exact ⟨hc.choose, hc.choose_spec, (Option.some_injective _ h).symm⟩
  · simp at h

end Labels

variable [RightRigidCategory C] [PivotalCategoryB C] {P : Filling S φ} {ρ : Refinement P}
  (Q : SurgeryPresentation ρ.toFilling)

/-- The invariant of a drawing of a refinement is that of the drawing of its kept strands. -/
theorem trace_eq_of_erased {n' : ℕ} (w' : List (Fin (n' - 1) × Bool))
    (segs' : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin Q.components))))
    (shift' : Fin P.graph.coupons → G)
    (hn : slotRank (keptStrands ρ.image Q) Q.slots = n')
    (hw : w' = dropWord n' Q.word (keptStrands ρ.image Q))
    (hsegs : segs' = keptSegments ρ.image Q.segments)
    (hshift : ∀ c, shift' c = Q.shift (ρ.image.index c))
    (h' : wordRow (Sum.elim P.colouring.degree Q.linkDegree) w'
      (layerBottom P.drawnOutputs shift' segs') = layerTop P.drawnInputs shift' segs')
    (B : Fin Q.components → C) (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c)) :
    Q.drawnTrace ρ.colouring.colour_mem hB ρ.colouring.hom =
      couponBraidTrace S (Sum.elim P.colouring.colour B) P.drawnInputs P.drawnOutputs shift'
        (fun c => eqToHom (rowObj_map S (Sum.elim P.colouring.colour B) Sum.inl
          (P.colouring.inputs c)) ≫ P.colouring.hom c ≫
            eqToHom (rowObj_map S (Sum.elim P.colouring.colour B) Sum.inl
              (P.colouring.outputs c)).symm)
        (Sum.elim P.colouring.degree Q.linkDegree) (Sum.rec P.colouring.colour_mem hB)
        w' segs' h' := by
  set I := ρ.image
  have hcol : ∀ b : ρ.graph.Arc ⊕ Fin Q.components, Sum.elim ρ.colouring.colour B b =
      (partLabel I b).elim (𝟙_ C) (Sum.elim P.colouring.colour B) := fun b => by
    rcases b with a | i
    · by_cases h : ∃ a', arcImage I a' = a
      · obtain ⟨a', rfl⟩ := h
        have e := partLabel_liftLabel I (l := Q.components) (.inl a')
        simp only [liftLabel, Sum.map_inl] at e
        rw [e]
        exact I.colour_eq a'
      · simp only [partLabel, Sum.elim_inl, dif_neg h, Option.elim_none]
        exact ρ.colour_eq_unit a fun ⟨c, hc⟩ => h (exists_arcImage I a ⟨c, hc⟩)
    · rfl
  have hd : ∀ b : ρ.graph.Arc ⊕ Fin Q.components, Sum.elim ρ.colouring.degree Q.linkDegree b =
      (partLabel I b).elim 1 (Sum.elim P.colouring.degree Q.linkDegree) := fun b => by
    cases hb : partLabel I b with
    | none => exact degree_of_dropped Q b (by rw [← isSome_partLabel, hb]; rfl)
    | some b' =>
      obtain ⟨b'', rfl⟩ : ∃ b'', liftLabel I b'' = b := by
        have hk : keptLabel I b = true := by rw [← isSome_partLabel, hb]; rfl
        rcases b with a | i
        · obtain ⟨a', rfl⟩ := (keptLabel_inl_iff I a).1 hk
          exact ⟨.inl a', rfl⟩
        · exact ⟨.inr i, rfl⟩
      rw [partLabel_liftLabel] at hb
      obtain rfl := Option.some_injective _ hb
      exact degree_liftLabel Q b''
  refine couponBraidTrace_drop (pre := partLabel I) (sel := keptSegment I) _ _ _ _ hd hcol
    (fun c c' hs => ?_) (fun c hs => ?_) (fun c b hs => ?_) (fun a c hs => ?_)
    (fun a b hs => ?_) (fun a hs => ?_) Q.word Q.segments Q.row_eq Q.length_eq
    (keptStrands I Q) (fun i => ?_) hn hw hsegs h'
  · obtain ⟨c'', rfl, e⟩ := keptSegment_inl_eq_some I hs
    obtain rfl := Sum.inl.inj e
    refine ⟨hshift c', ?_⟩
    have hin : ρ.toFilling.drawnInputs (l := Q.components) (I.index c') =
        (P.drawnInputs c').map (Prod.map id (liftLabel I)) := by
      simp [Filling.drawnInputs, inputs_image I c', List.map_map, Function.comp_def, liftLabel]
    have hout : ρ.toFilling.drawnOutputs (l := Q.components) (I.index c') =
        (P.drawnOutputs c').map (Prod.map id (liftLabel I)) := by
      simp [Filling.drawnOutputs, outputs_image I c', List.map_map, Function.comp_def, liftLabel]
    obtain ⟨h₁, hp⟩ := IsDrop.of_map (S := S) (liftLabel I) (partLabel_liftLabel I) hcol
      (P.drawnInputs c')
    obtain ⟨h₂, hq⟩ := IsDrop.of_map (S := S) (liftLabel I) (partLabel_liftLabel I) hcol
      (P.drawnOutputs c')
    refine ⟨_, _, hp.congr hin rfl, hq.congr hout rfl, ?_⟩
    obtain ⟨e₁, e₂, he⟩ := I.hom_eq c'
    replace he : ρ.colouring.hom (I.index c') =
        eqToHom e₁ ≫ P.colouring.hom c' ≫ eqToHom e₂ := he
    simp only [SurgeryPresentation.arcHom, Sum.elim_inl, he, eqToIso_refl, Iso.trans_refl,
      eqToIso_trans, eqToIso.hom, Category.assoc]
    have key : ∀ {A A₁ A₂ A₃ D₃ D₂ D₁ D : C} (a : A = A₁) (b : A₁ = A₃) (f : A₃ ⟶ D₃)
        (c : D₃ = D₂) (d : D₂ = D₁) (e : D₁ = D) (g : A = A₂) (h : A₂ = A₃) (i : D₃ = D),
        eqToHom a ≫ ((eqToHom b ≫ f ≫ eqToHom c) ≫ eqToHom d) ≫ eqToHom e =
          eqToHom g ≫ eqToHom h ≫ f ≫ eqToHom i := by
      intros
      subst_vars
      simp
    exact key _ _ _ _ _ _ _ _ _
  · have hnk : ¬∃ c', I.index c' = c := fun ⟨c', e⟩ => by
      rw [← e, keptSegment_index] at hs
      simp at hs
    obtain ⟨h, h', e⟩ := ρ.hom_eq_unit c hnk
    have hno : ∀ a : ρ.graph.Arc, a.1 = c →
        partLabel I (l := Q.components) (.inl a) = none := fun a ha =>
      dif_neg fun ⟨a', e⟩ => hnk ⟨a'.1, by rw [← ha, ← e]; rfl⟩
    have hni : ∀ a ∈ ρ.toFilling.drawnInputs (l := Q.components) c, partLabel I a.2 = none := by
      simp only [Filling.drawnInputs, List.mem_map]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact hno _ rfl
    have hno' : ∀ a ∈ ρ.toFilling.drawnOutputs (l := Q.components) c, partLabel I a.2 = none := by
      simp only [Filling.drawnOutputs, List.mem_map]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      refine dif_neg fun ⟨a', ea⟩ => ?_
      have hk : keptLabel I (l := Q.components) (.inl (ρ.graph.perm.symm ⟨c, i⟩)) :=
        (keptLabel_inl_iff I _).2 ⟨a', ea⟩
      rw [← keptLabel_perm I, Equiv.apply_symm_apply, keptLabel_coupon] at hk
      exact hnk (of_decide_eq_true hk)
    have hu : ∀ {r : List (G × (ρ.graph.Arc ⊕ Fin Q.components))},
        (∀ a ∈ r, partLabel I a.2 = none) → ∀ a ∈ r, Sum.elim ρ.colouring.colour B a.2 = 𝟙_ C :=
      fun hr a ha => by rw [hcol, hr a ha, Option.elim_none]
    refine ⟨_, _, IsDrop.of_forall_none _ (hu hni) hni, IsDrop.of_forall_none _ (hu hno') hno', ?_⟩
    have key : ∀ {A A' D D' : C} (h₁ : A' = A) (h₂ : D' = D) (f : A ⟶ D) (u : A ≅ 𝟙_ C)
        (v : D ≅ 𝟙_ C) (u' : A' ≅ 𝟙_ C) (v' : D' ≅ 𝟙_ C), f = u.hom ≫ v.inv →
        u'.hom = eqToHom h₁ ≫ u.hom → v'.hom = eqToHom h₂ ≫ v.hom →
        (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ v'.hom = u'.hom := by
      rintro A _ D _ rfl rfl _ u v u' v' rfl hu' hv'
      simp [hu', hv']
    exact key _ _ _ _ _ _ _ e (rowUnitIso_map S (Sum.elim ρ.colouring.colour B) Sum.inl _ _ h)
      (rowUnitIso_map S (Sum.elim ρ.colouring.colour B) Sum.inl _ _ h')
  · obtain ⟨c', -, e⟩ := keptSegment_inl_eq_some I hs
    simp at e
  · obtain ⟨g, b⟩ := a
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 ((keptSegment_inr I g b).symm.trans hs)
    exact absurd e (by simp)
  · obtain ⟨g, b₀⟩ := a
    obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 ((keptSegment_inr I g b₀).symm.trans hs)
    obtain rfl := Sum.inr.inj e
    exact ⟨rfl, hb'⟩
  · obtain ⟨g, b⟩ := a
    exact Option.map_eq_none_iff.1 ((keptSegment_inr I g b).symm.trans hs)
  · rw [List.getElem?_eq_getElem (Q.length_eq.symm ▸ i.isLt)]
    exact congrArg some (isSome_partLabel I _)

/-- A presentation with the data of the kept strands has the value of the refinement. -/
theorem value_eq_of_erased (Q' : SurgeryPresentation P) (hc : Q'.components = Q.components)
    (hn : slotRank (keptStrands ρ.image Q) Q.slots = Q'.slots)
    (hw : Q'.word = dropWord Q'.slots Q.word (keptStrands ρ.image Q))
    (hsegs : Q'.segments.map (Sum.map id (Prod.map id (Sum.map id (Fin.cast hc)))) =
      keptSegments ρ.image Q.segments)
    (hshift : ∀ c, Q'.shift c = Q.shift (ρ.image.index c))
    (hdeg : ∀ c, Q'.linkDegree c = Q.linkDegree (Fin.cast hc c))
    (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)) :
    Q'.value D N R hR = Q.value D N R hR := by
  cases Q' with
  | mk slots components word segments _ shift linkDegree _ row_eq =>
    dsimp only at hc
    subst hc
    obtain rfl : linkDegree = Q.linkDegree := funext hdeg
    simp only [Fin.cast_refl, Sum.map_id_id, Prod.map_id, List.map_id] at hsegs
    rw [Q.value_eq_sum_drawnTrace]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => congrArg (_ * ·)
      (trace_eq_of_erased Q word segments shift hn hw hsegs hshift row_eq _ _).symm)

/-- **Erasure**: a presentation of a refinement without link components gives one of the filling
with the same value. -/
theorem exists_presentation_of_refinement (hQ : Q.components = 0) :
    ∃ Q' : SurgeryPresentation P, Q'.components = 0 ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)), Q'.value D N R hR = Q.value D N R hR := by
  obtain ⟨Q', hc, hn, hw, hsegs, hshift, hdeg⟩ := exists_erasedPresentation Q hQ
  exact ⟨Q', hc.trans hQ, value_eq_of_erased Q Q' hc hn hw hsegs hshift hdeg⟩

end ShortProofs.SurgeryHQFT
