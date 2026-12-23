/-
The value of the presentation of the sphere with bands.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Strands
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandPresentation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.Retie

/-!
# The value of the sphere with bands

The bands carry identities, so the drawing with bands has the invariant of the drawing of the
presentation retied by the ties of the bands, coloured on the link by the colours of the bands.

## Main results

* `ShortProofs.SurgeryHQFT.layerHom_bandSegs`: the level with bands is the level of the strands.
* `ShortProofs.SurgeryHQFT.value_bandPresentation`: the value.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT Braid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Rename

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  (V : ι → C) {V' : ι' → C} (e : ι' → ι) (he : ∀ a, V (e a) = V' a)

include he in
/-- A row in other names has the object of the row. -/
theorem rowObj_renamed (r : List (G × ι')) :
    rowObj S V (r.map (Prod.map id e)) = rowObj S V' r :=
  (rowObj_map S V e r).trans (congrArg (rowObj S · r) (funext he))

include he in
/-- Renamed rows append alike. -/
theorem heq_rowAppendIso_map : ∀ r r' : List (G × ι'),
    HEq (rowAppendIso S V (r.map (Prod.map id e)) (r'.map (Prod.map id e))).hom
      (rowAppendIso S V' r r').hom ∧
    HEq (rowAppendIso S V (r.map (Prod.map id e)) (r'.map (Prod.map id e))).inv
      (rowAppendIso S V' r r').inv
  | [], r' => by
    have key : ∀ {A B : C}, A = B → HEq (λ_ A).symm.hom (λ_ B).symm.hom ∧
        HEq (λ_ A).symm.inv (λ_ B).symm.inv := by rintro A _ rfl; exact ⟨HEq.rfl, HEq.rfl⟩
    exact key (rowObj_renamed S V e he r')
  | a :: r, r' => by
    have key : ∀ {A A' U U' W W' Z Z' : C} (_ : A = A') (_ : U = U') (_ : W = W') (_ : Z = Z')
        (i : Z ≅ U ⊗ W) (i' : Z' ≅ U' ⊗ W'), HEq i.hom i'.hom → HEq i.inv i'.inv →
        HEq (whiskerLeftIso A i ≪≫ (α_ A U W).symm).hom
            (whiskerLeftIso A' i' ≪≫ (α_ A' U' W').symm).hom ∧
          HEq (whiskerLeftIso A i ≪≫ (α_ A U W).symm).inv
            (whiskerLeftIso A' i' ≪≫ (α_ A' U' W').symm).inv := by
      rintro A _ U _ W _ Z _ rfl rfl rfl rfl i i' hi -
      obtain rfl : i = i' := Iso.ext (eq_of_heq hi)
      exact ⟨HEq.rfl, HEq.rfl⟩
    obtain ⟨h, h'⟩ := heq_rowAppendIso_map r r'
    refine key (congrArg (S.action.F a.1).obj (he a.2)) (rowObj_renamed S V e he r)
      (rowObj_renamed S V e he r') ?_ _ _ h h'
    show rowObj S V (r.map (Prod.map id e) ++ r'.map (Prod.map id e)) = _
    rw [← List.map_append]
    exact rowObj_renamed S V e he (r ++ r')

include he in
/-- Renamed rows move alike. -/
theorem heq_rowMoveIso_map (g : G) : ∀ r : List (G × ι'),
    HEq (rowMoveIso S V g (r.map (Prod.map id e))).hom (rowMoveIso S V' g r).hom ∧
    HEq (rowMoveIso S V g (r.map (Prod.map id e))).inv (rowMoveIso S V' g r).inv
  | [] => ⟨HEq.rfl, HEq.rfl⟩
  | a :: r => by
    have key : ∀ {Y Y' U U' Z Z' : C} (_ : Y = Y') (_ : U = U') (_ : Z = Z')
        (i : Z ≅ (S.action.F g).obj U) (i' : Z' ≅ (S.action.F g).obj U'),
        HEq i.hom i'.hom → HEq i.inv i'.inv →
        HEq (tensorIso ((S.action.γ g a.1).app Y).symm i ≪≫
            Functor.Monoidal.μIso (S.action.F g) ((S.action.F a.1).obj Y) U).hom
          (tensorIso ((S.action.γ g a.1).app Y').symm i' ≪≫
            Functor.Monoidal.μIso (S.action.F g) ((S.action.F a.1).obj Y') U').hom ∧
        HEq (tensorIso ((S.action.γ g a.1).app Y).symm i ≪≫
            Functor.Monoidal.μIso (S.action.F g) ((S.action.F a.1).obj Y) U).inv
          (tensorIso ((S.action.γ g a.1).app Y').symm i' ≪≫
            Functor.Monoidal.μIso (S.action.F g) ((S.action.F a.1).obj Y') U').inv := by
      rintro Y _ U _ Z _ rfl rfl rfl i i' hi -
      obtain rfl : i = i' := Iso.ext (eq_of_heq hi)
      exact ⟨HEq.rfl, HEq.rfl⟩
    obtain ⟨h, h'⟩ := heq_rowMoveIso_map g r
    refine key (he a.2) (rowObj_renamed S V e he r) ?_ _ _ h h'
    rw [show (r.map (Prod.map id e)).map (moveLabel g) =
      (r.map (moveLabel g)).map (Prod.map id e) by simp [Function.comp_def, moveLabel]]
    exact rowObj_renamed S V e he _

include he in
/-- A moved morphism between renamed rows is the moved morphism. -/
theorem heq_movedMap (g : G) {r r' : List (G × ι)} (r₀ r₀' : List (G × ι'))
    (hr : r = r₀.map (Prod.map id e)) (hr' : r' = r₀'.map (Prod.map id e))
    (f : rowObj S V r ⟶ rowObj S V r') (f₀ : rowObj S V' r₀ ⟶ rowObj S V' r₀') (hf : HEq f f₀) :
    HEq ((rowMoveIso S V g r).hom ≫ (S.action.F g).map f ≫ (rowMoveIso S V g r').inv)
      ((rowMoveIso S V' g r₀).hom ≫ (S.action.F g).map f₀ ≫ (rowMoveIso S V' g r₀').inv) := by
  subst hr hr'
  have key : ∀ {T T' A A' B B' U U' : C} (_ : T = T') (_ : A = A') (_ : B = B') (_ : U = U')
      {a : T ⟶ (S.action.F g).obj A} {a' : T' ⟶ (S.action.F g).obj A'} {m : A ⟶ B}
      {m' : A' ⟶ B'} {b : (S.action.F g).obj B ⟶ U} {b' : (S.action.F g).obj B' ⟶ U'},
      HEq a a' → HEq m m' → HEq b b' →
      HEq (a ≫ (S.action.F g).map m ≫ b) (a' ≫ (S.action.F g).map m' ≫ b') := by
    rintro T _ A _ B _ U _ rfl rfl rfl rfl a a' m m' b b' ha hm hb
    rw [eq_of_heq ha, eq_of_heq hm, eq_of_heq hb]
  have hmv : ∀ q : List (G × ι'), rowObj S V ((q.map (Prod.map id e)).map (moveLabel g)) =
      rowObj S V' (q.map (moveLabel g)) := fun q => by
    rw [show (q.map (Prod.map id e)).map (moveLabel g) =
      (q.map (moveLabel g)).map (Prod.map id e) by simp [Function.comp_def, moveLabel]]
    exact rowObj_renamed S V e he _
  exact key (hmv r₀) (rowObj_renamed S V e he r₀) (rowObj_renamed S V e he r₀') (hmv r₀')
    (heq_rowMoveIso_map S V e he g r₀).1 hf (heq_rowMoveIso_map S V e he g r₀').2

include he in
/-- Morphisms side by side between renamed rows. -/
theorem heq_appended {A B T U : List (G × ι)} (A₀ B₀ T₀ U₀ : List (G × ι'))
    (hA : A = A₀.map (Prod.map id e)) (hB : B = B₀.map (Prod.map id e))
    (hT : T = T₀.map (Prod.map id e)) (hU : U = U₀.map (Prod.map id e))
    (p : rowObj S V A ⟶ rowObj S V B) (q : rowObj S V T ⟶ rowObj S V U)
    (p₀ : rowObj S V' A₀ ⟶ rowObj S V' B₀) (q₀ : rowObj S V' T₀ ⟶ rowObj S V' U₀)
    (hp : HEq p p₀) (hq : HEq q q₀) :
    HEq ((rowAppendIso S V A T).hom ≫ (p ⊗ₘ q) ≫ (rowAppendIso S V B U).inv)
      ((rowAppendIso S V' A₀ T₀).hom ≫ (p₀ ⊗ₘ q₀) ≫ (rowAppendIso S V' B₀ U₀).inv) := by
  subst hA hB hT hU
  have key : ∀ {Z Z' Y Y' E E' H H' M M' N N' : C} (_ : Z = Z') (_ : Y = Y') (_ : E = E')
      (_ : H = H') (_ : M = M') (_ : N = N') {i : Z ⟶ Y ⊗ E} {i' : Z' ⟶ Y' ⊗ E'} {a : Y ⟶ H}
      {a' : Y' ⟶ H'} {b : E ⟶ M} {b' : E' ⟶ M'} {o : H ⊗ M ⟶ N} {o' : H' ⊗ M' ⟶ N'},
      HEq i i' → HEq a a' → HEq b b' → HEq o o' →
      HEq (i ≫ (a ⊗ₘ b) ≫ o) (i' ≫ (a' ⊗ₘ b') ≫ o') := by
    rintro Z _ Y _ E _ H _ M _ N _ rfl rfl rfl rfl rfl rfl i i' a a' b b' o o' hi ha hb ho
    rw [eq_of_heq hi, eq_of_heq ha, eq_of_heq hb, eq_of_heq ho]
  have hap : ∀ q q' : List (G × ι'),
      rowObj S V (q.map (Prod.map id e) ++ q'.map (Prod.map id e)) = rowObj S V' (q ++ q') :=
    fun q q' => by rw [← List.map_append]; exact rowObj_renamed S V e he _
  exact key (hap A₀ T₀) (rowObj_renamed S V e he A₀) (rowObj_renamed S V e he T₀)
    (rowObj_renamed S V e he B₀) (rowObj_renamed S V e he U₀) (hap B₀ U₀)
    (heq_rowAppendIso_map S V e he A₀ T₀).1 hp hq (heq_rowAppendIso_map S V e he B₀ U₀).2

/-- A moved identity of a row is the identity. -/
theorem heq_movedMap_id (g : G) {r r' : List (G × ι)} (h : r = r')
    (f : rowObj S V r ⟶ rowObj S V r') (hf : HEq f (𝟙 (rowObj S V r))) :
    HEq ((rowMoveIso S V g r).hom ≫ (S.action.F g).map f ≫ (rowMoveIso S V g r').inv)
      (𝟙 (rowObj S V (r.map (moveLabel g)))) := by
  subst h
  rw [eq_of_heq hf]
  simp

end Rename

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)
  (τ : ∀ c : Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))
  (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) (B : Fin Q.components → C)
  (hB : ∀ c, S.grading.component
    (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c))

/-- The colours in the drawing with bands are those of the drawing, in other names. -/
theorem bandColour_bandName (Bu : Fin 0 → C) (b : P.graph.Arc ⊕ Fin Q.components) :
    Sum.elim (bandColour Q B) Bu (bandName Q b) =
      Sum.elim P.colouring.colour B b :=
  bandColour_bandArc Q B b

variable [RightRigidCategory C] [PivotalCategoryB C]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- **The level with bands is the level of the strands.** -/
theorem layerHom_bandSegs (Bu : Fin (bandPresentation Q τ γ hγ B hB).components → C) :
    ∀ segs p,
    (∀ i < (layerTop P.drawnInputs Q.shift segs).length,
      (layerTop P.drawnInputs Q.shift segs)[i]? =
        (layerTop P.drawnInputs Q.shift Q.segments)[p + i]?) →
    layerTop (bandFilling Q τ γ hγ B hB).drawnInputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) p segs) =
      (layerTop P.drawnInputs Q.shift (segs.map (Sum.map id (retieLabel Q (trackTie Q τ γ))))).map
        (Prod.map id (bandName Q)) ∧
    layerBottom (bandFilling Q τ γ hγ B hB).drawnOutputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) p segs) =
      (layerBottom P.drawnOutputs Q.shift
        (segs.map (Sum.map id (retieLabel Q (trackTie Q τ γ))))).map (Prod.map id (bandName Q)) ∧
    HEq (layerHom S (Sum.elim (bandColour Q B) Bu)
        (bandFilling Q τ γ hγ B hB).drawnInputs (bandFilling Q τ γ hγ B hB).drawnOutputs
        (bandShift Q τ γ) ((bandPresentation Q τ γ hγ B hB).arcHom Bu
          (bandFilling Q τ γ hγ B hB).colouring.hom)
        (bandSegs Q (trackTie Q τ γ) p segs))
      (layerHom S (Sum.elim P.colouring.colour B) P.drawnInputs P.drawnOutputs Q.shift
        (Q.arcHom B P.colouring.hom)
        (segs.map (Sum.map id (retieLabel Q (trackTie Q τ γ)))))
  | [], _, _ => ⟨rfl, rfl, HEq.rfl⟩
  | .inl c :: r, p, hW => by
    obtain ⟨iht, ihb, ih⟩ := layerHom_bandSegs Bu r (p + P.graph.size c) fun i hi => by
      have hl : (P.drawnInputs (l := Q.components) c).length = P.graph.size c :=
        P.length_drawnInputs c
      have h := hW (P.graph.size c + i) (by simp [layerTop, hl]; omega)
      simp only [layerTop] at h
      rw [List.getElem?_append_right (by simp [hl])] at h
      rw [add_assoc, ← h]
      simp [hl]
    have hin : (bandFilling Q τ γ hγ B hB).drawnInputs (l := 0) (Fin.castAdd Q.components c) =
        (P.drawnInputs c).map (Prod.map id (bandName Q)) := by
      show (bandInputs Q τ _).map (Prod.map id Sum.inl) = _
      rw [bandInputs_old Q τ γ hγ]
      simp [Filling.drawnInputs, bandName, Function.comp_def]
    have hout : (bandFilling Q τ γ hγ B hB).drawnOutputs (l := 0) (Fin.castAdd Q.components c) =
        (P.drawnOutputs c).map (Prod.map id (bandName Q)) := by
      show (bandOutputs Q τ _).map (Prod.map id Sum.inl) = _
      rw [bandOutputs_old Q τ γ hγ]
      simp [Filling.drawnOutputs, bandName, Function.comp_def]
    have hs : bandShift Q τ γ (Fin.castAdd Q.components c) = Q.shift c := Fin.addCases_left _
    simp only [bandSegs, List.map_cons, Sum.map_inl, layerTop, layerBottom]
    refine ⟨?_, ?_, ?_⟩
    · rw [hs, hin, iht]
      simp [Function.comp_def, moveLabel]
    · rw [hs, hout, ihb]
      simp [Function.comp_def, moveLabel]
    have hmove : ∀ l : List (G × (P.graph.Arc ⊕ Fin Q.components)),
        (l.map (Prod.map id (bandName Q))).map (moveLabel (Q.shift c)) =
          (l.map (moveLabel (Q.shift c))).map (Prod.map id (bandName Q)) := fun l => by
      simp [Function.comp_def, moveLabel]
    refine heq_appended S _ (bandName Q) (bandColour_bandName Q B Bu) _ _ _ _
      ((congrArg₂ (fun g l => List.map (moveLabel g) l) hs hin).trans (hmove _))
      ((congrArg₂ (fun g l => List.map (moveLabel g) l) hs hout).trans (hmove _)) iht ihb _ _ _ _
      ?_ ih
    have hbase := heq_movedMap S (Sum.elim (bandColour Q B) Bu) (bandName Q)
      (bandColour_bandName Q B Bu) (Q.shift c) (P.drawnInputs c) (P.drawnOutputs c) hin hout
      ((bandPresentation Q τ γ hγ B hB).arcHom Bu
        (bandFilling Q τ γ hγ B hB).colouring.hom (Fin.castAdd Q.components c))
      (Q.arcHom B P.colouring.hom c) ?_
    · rw [hs]
      exact hbase
    · have key : ∀ {A A₁ A₂ A₃ D D₁ D₂ D₃ : C} (a : A = A₁) (b : A₁ = A₂) (f : A₂ ⟶ D₂)
          (c : D₂ = D₁) (d : D₁ = D) (g : A₃ = A₂) (i : D₂ = D₃) (y : A₁ ⟶ D₁),
          y = eqToHom b ≫ f ≫ eqToHom c →
          HEq (eqToHom a ≫ y ≫ eqToHom d) (eqToHom g ≫ f ≫ eqToHom i) := by
        intros
        subst_vars
        simp
      have hh := bandHom_old Q τ γ hγ B c
      simp only [SurgeryPresentation.arcHom]
      exact key _ _ _ _ _ _ _ _ hh
  | .inr a :: r, p, hW => by
    obtain ⟨iht, ihb, ih⟩ := layerHom_bandSegs Bu r (p + 1) fun i hi => by
      have h := hW (i + 1) (by simp [layerTop]; omega)
      rw [show p + 1 + i = p + (i + 1) by omega, ← h]
      simp [layerTop]
    have hp : (layerTop P.drawnInputs Q.shift Q.segments)[p]? = some a := by
      simpa [layerTop] using (hW 0 (by simp [layerTop])).symm
    simp only [bandSegs, List.map_cons, Sum.map_inr]
    rcases hb : bandAt Q (trackTie Q τ γ) p a with d | b
    · obtain ⟨e, he, rfl⟩ : ∃ e, (Q.componentSlot e : ℕ) = p ∧
          d = Fin.natAdd P.graph.coupons e := by
        rcases a with ⟨t', b | e⟩
        · simp [bandAt] at hb
        · simp only [bandAt] at hb
          split_ifs at hb with he
          exact ⟨e, he, (Sum.inl.inj hb).symm⟩
      have ha : a = Q.topAt (Q.componentSlot e) := by
        rw [← he, List.getElem?_eq_getElem (by rw [Q.length_eq]; exact Fin.isLt _)] at hp
        exact (Option.some_injective _ hp).symm
      have hin : (bandFilling Q τ γ hγ B hB).drawnInputs (l := 0) (Fin.natAdd P.graph.coupons e) =
          [((1 : G), .inl (bandArc Q (.inr e)))] := by
        show (bandInputs Q τ _).map (Prod.map id Sum.inl) = _
        rw [bandInputs_band Q τ γ hγ]
        rfl
      have hout : (bandFilling Q τ γ hγ B hB).drawnOutputs (l := 0)
          (Fin.natAdd P.graph.coupons e) = [((1 : G), .inl (bandArc Q (.inr e)))] := by
        show (bandOutputs Q τ _).map (Prod.map id Sum.inl) = _
        rw [bandOutputs_band Q τ γ hγ]
        rfl
      have hs : bandShift Q τ γ (Fin.natAdd P.graph.coupons e) = trackShift Q τ γ e :=
        Fin.addCases_right _
      have hrow : ∀ l : List (G × ((bandGraph Q).Arc ⊕ Fin 0)),
          l = [((1 : G), .inl (bandArc Q (.inr e)))] →
          l.map (moveLabel (bandShift Q τ γ (Fin.natAdd P.graph.coupons e))) =
            [retieLabel Q (trackTie Q τ γ) a].map (Prod.map id (bandName Q)) := fun l hl => by
        rw [hl, hs]
        exact bandLabel_band Q τ γ e a ha
      simp only [layerTop, layerBottom]
      refine ⟨?_, ?_, ?_⟩
      · rw [hrow _ hin, iht]
        rfl
      · rw [hrow _ hout, ihb]
        rfl
      refine heq_appended S _ (bandName Q) (bandColour_bandName Q B Bu)
        [retieLabel Q (trackTie Q τ γ) a] [retieLabel Q (trackTie Q τ γ) a] _ _
        (hrow _ hin) (hrow _ hout) iht ihb _ _ (𝟙 _) _ ?_ ih
      have key : ∀ {A A₁ D₁ D : C} (a : A = A₁) (b : A₁ = D₁) (c : D₁ = D) (y : A₁ ⟶ D₁),
          y = eqToHom b → HEq (eqToHom a ≫ y ≫ eqToHom c) (𝟙 A) := by
        intros
        subst_vars
        simp
      have hh := bandHom_band Q τ γ hγ B e
      refine (heq_movedMap_id S _ _ (hin.trans hout.symm) _ ?_).trans ?_
      · simp only [SurgeryPresentation.arcHom]
        exact key _ _ _ _ hh
      · congr 1
        exact (congrArg (rowObj S _) (hrow _ hin)).trans
          (rowObj_renamed S _ (bandName Q) (bandColour_bandName Q B Bu)
            [retieLabel Q (trackTie Q τ γ) a])
    · obtain rfl : b = bandLabel Q (trackTie Q τ γ) a := by
        rcases a with ⟨t', b' | e⟩
        · exact (Sum.inr.inj hb).symm
        · simp only [bandAt] at hb
          split_ifs at hb
          exact (Sum.inr.inj hb).symm
      simp only [layerTop, layerBottom]
      refine ⟨?_, ?_, ?_⟩
      · rw [iht]
        rfl
      · rw [ihb]
        rfl
      refine heq_appended S _ (bandName Q) (bandColour_bandName Q B Bu)
        [retieLabel Q (trackTie Q τ γ) a] [retieLabel Q (trackTie Q τ γ) a] _ _
        rfl rfl iht ihb _ _ (𝟙 _) _ ?_ ih
      congr 1
      exact rowObj_renamed S _ (bandName Q) (bandColour_bandName Q B Bu)
        [retieLabel Q (trackTie Q τ γ) a]

/-- **The drawing with bands has the invariant of the retied drawing.** -/
theorem drawnTrace_bandPresentation
    {Bu : Fin (bandPresentation Q τ γ hγ B hB).components → C}
    (hBu : ∀ c, S.grading.component ((bandPresentation Q τ γ hγ B hB).linkDegree c) (Bu c))
    (hB' : ∀ c, S.grading.component
      ((retiedPresentation Q (trackTie Q τ γ)).linkDegree c) (B c)) :
    (bandPresentation Q τ γ hγ B hB).drawnTrace (bandFilling Q τ γ hγ B hB).colouring.colour_mem
        hBu (bandFilling Q τ γ hγ B hB).colouring.hom =
      (retiedPresentation Q (trackTie Q τ γ)).drawnTrace P.colouring.colour_mem hB'
        P.colouring.hom := by
  obtain ⟨htop, hbot, hlayer⟩ :=
    layerHom_bandSegs Q τ γ hγ B hB Bu Q.segments 0 fun i _ => by simp
  have hdeg : ∀ b, bandDegree Q τ (bandName Q b) =
      Sum.elim P.colouring.degree (retiedPresentation Q (trackTie Q τ γ)).linkDegree b := by
    rintro (a | c)
    · exact trackDegree_old Q τ γ hγ a
    · exact trackDegree_band Q τ γ hγ c
  have hword : ∀ (V : P.graph.Arc ⊕ Fin Q.components → C) (d : _ → G)
      (hV : ∀ b, S.grading.component (d b) (V b)) (r : List (G × (P.graph.Arc ⊕ Fin Q.components)))
      (hV' : ∀ b, S.grading.component (bandDegree Q τ b)
        (Sum.elim (bandColour Q B) Bu b)),
      (fun b => Sum.elim (bandColour Q B) Bu (bandName Q b)) = V →
      (fun b => bandDegree Q τ (bandName Q b)) = d →
      HEq (wordHom S (bandDegree Q τ) _ hV' Q.word (r.map (Prod.map id (bandName Q))))
        (wordHom S d V hV Q.word r) := by
    rintro _ _ hV r hV' rfl rfl
    exact wordHom_rename S (bandName Q) (bandDegree Q τ) _ hV' Q.word r
  have same : ∀ {A A' B₁ B₁' T T' : C} (_ : A = A') (_ : B₁ = B₁') (_ : T = T') {a : A ⟶ B₁}
      {a' : A' ⟶ B₁'} {l : T ⟶ A} {l' : T' ⟶ A'} (h : B₁ = T) (h' : B₁' = T'), HEq a a' →
      HEq l l' → PivotalCategoryB.scalarTrace k (a ≫ eqToHom h ≫ l) =
        PivotalCategoryB.scalarTrace k (a' ≫ eqToHom h' ≫ l') := by
    rintro A _ B₁ _ T _ rfl rfl rfl a a' l l' h h' ha hl
    rw [eq_of_heq ha, eq_of_heq hl]
  have hren : ∀ r : List (G × (P.graph.Arc ⊕ Fin Q.components)),
      rowObj S (Sum.elim (bandColour Q B) Bu)
          (r.map (Prod.map id (bandName Q))) = rowObj S (Sum.elim P.colouring.colour B) r :=
    rowObj_renamed S _ (bandName Q) (bandColour_bandName Q B Bu)
  unfold SurgeryPresentation.drawnTrace couponBraidTrace
  refine same ?_ ?_ ?_ _ _ ?_ hlayer
  · exact (congrArg (rowObj S _) hbot).trans (hren _)
  · refine (congrArg (rowObj S _) ((congrArg (wordRow (bandDegree Q τ) Q.word) hbot).trans
      (wordRow_rename (bandName Q) (bandDegree Q τ) Q.word _))).trans ?_
    rw [show (fun b => bandDegree Q τ (bandName Q b)) = _ from funext hdeg]
    exact hren _
  · exact (congrArg (rowObj S _) htop).trans (hren _)
  · show HEq (wordHom S (bandDegree Q τ) _ _ Q.word (layerBottom
      (bandFilling Q τ γ hγ B hB).drawnOutputs (bandShift Q τ γ)
      (bandSegs Q (trackTie Q τ γ) 0 Q.segments))) _
    rw [hbot]
    exact hword _ _ _ _ _ (funext (bandColour_bandName Q B Bu)) (funext hdeg)

/-- **The value of the sphere with bands.** -/
theorem value_bandPresentation (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i))
    (hB' : ∀ c, S.grading.component
      ((retiedPresentation Q (trackTie Q τ γ)).linkDegree c) (B c)) :
    (bandPresentation Q τ γ hγ B hB).value D N R hR =
      D⁻¹ * (retiedPresentation Q (trackTie Q τ γ)).drawnTrace P.colouring.colour_mem hB'
        P.colouring.hom := by
  rw [SurgeryPresentation.value_eq_sum_drawnTrace]
  have : IsEmpty (Fin (bandPresentation Q τ γ hγ B hB).components) :=
    inferInstanceAs (IsEmpty (Fin 0))
  rw [Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul]
  exact congrArg₂ (· * ·) (by simp) (drawnTrace_bandPresentation Q τ γ hγ B hB _ hB')

end ShortProofs.SurgeryHQFT

end
