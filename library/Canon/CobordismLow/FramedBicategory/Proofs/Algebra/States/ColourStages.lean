import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.BasePath
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ShuffleStep
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Stages
import Mathlib.Data.Fintype.Option

/-!
# Stages for all finite sets of colours

A stage for some colours consists of layers with a removal and insertions for these colours and
the plain one, and of a congruence of cells of their paths with the moves at the head whose members
shuffle the circles behind paths of distinct colours. Stages exist for every finite set of colours:
elbow layers are one without colours, and a stage gives one with one colour more.

## Main definitions

* `CobordismLow.ColourStage`: a stage for some colours.

## Main results

* `CobordismLow.exists_colourStage`: stages exist.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}


/-- A stage for the colours `K`, inserting `d k` for the colour `k`. -/
structure ColourStage (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {K : Type t}
    (d : K → (unit ⟶ tensorObj (obj a) (obj b))) where
  /-- The layers. -/
  Layer : List O → List O → Type t
  /-- Their 1-morphisms. -/
  hom : ∀ {L L' : List O}, Layer L L' → (nest obj L ⟶ nest obj L')
  /-- The removal. -/
  rem : ∀ L, Layer (a :: b :: L) L
  /-- The insertions, the plain one at `none`. -/
  ins : Option K → ∀ L, Layer L (a :: b :: L)
  /-- The removal names the evaluation. -/
  ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)
  /-- The insertions name their colours. -/
  η : ∀ o L, hom (ins o L) ≅ coevHead (o.elim c d) (nest obj L)
  /-- The colours of the layers. -/
  col : ∀ {L L' : List O}, Layer L L' → List (Option K)
  /-- The members. -/
  P : ∀ {L L' : List O} {p q : Layers Layer L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop
  /-- The members have the moves at the head. -/
  headMoves : HasHeadMoves (d := fun o => Option.elim o c d) ε η none φ' φ P
  /-- A removal carries no colour. -/
  col_rem : ∀ L, col (rem L) = []
  /-- An insertion carries its colour. -/
  col_ins : ∀ o L, col (ins o L) = [o]
  /-- The members shuffle the circles. -/
  shuffles : ShufflesCircles col none ε (η none) P

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The paths of circles of elbow layers are circles at the head. -/
theorem headCircles_elbow : ∀ k : ℕ,
    ∃ h : headCircles (G := ElbowLayer a b) ElbowLayer.ev ElbowLayer.coev k = circlesPath a b k,
      headCirclesIso (hom := ElbowLayer.eval obj e c) (fun _ => Iso.refl _) (fun _ => Iso.refl _)
          k =
        eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) h) ≪≫ circlesIso obj e c k
  | 0 => ⟨rfl, (Iso.refl_trans _).symm⟩
  | k + 1 => by
    obtain ⟨h, hk⟩ := headCircles_elbow k
    refine ⟨congrArg (fun p => Layers.append p (circleLayers a b [])) h, ?_⟩
    have key : ∀ {p q : Layers (ElbowLayer a b) [] []} (h : p = q)
        {E : nest obj [] ⟶ nest obj []} (i : p.eval obj (ElbowLayer.eval obj e c) ≅ E)
        (j : q.eval obj (ElbowLayer.eval obj e c) ≅ E),
        i = eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) h) ≪≫ j →
        p.evalAppend obj _ (circleLayers a b []) ≪≫ whiskerRightIso i _ ≪≫
            whiskerLeftIso E (headCircleCell (rem := ElbowLayer.ev) (ins := ElbowLayer.coev)
              (hom := ElbowLayer.eval obj e c) (fun _ => Iso.refl _) (fun _ => Iso.refl _)) =
          eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c))
            (congrArg (fun p => Layers.append p (circleLayers a b [])) h)) ≪≫
            q.evalAppend obj _ (circleLayers a b []) ≪≫ whiskerRightIso j _ ≪≫
              whiskerLeftIso E (circleCell obj e c) := by
      intro p q h E i j hij
      subst h hij
      ext
      simp [headCircleCell]
    exact key h _ _ hk

/-- Elbow layers are a stage without colours. -/
theorem nonempty_colourStage_empty (hab : a ≠ b)
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom)
    (d : PEmpty.{t + 1} → (unit ⟶ tensorObj (obj a) (obj b))) :
    Nonempty (ColourStage φ' φ d) := by
  have h := hasHeadMoves_isRobust (φ' := φ') (φ := φ) (gaugeCoherent c) hab hsw
  refine ⟨{
    Layer := ElbowLayer a b
    hom := ElbowLayer.eval obj e c
    rem := ElbowLayer.ev
    ins := fun _ => ElbowLayer.coev
    ε := fun _ => Iso.refl _
    η := fun o _ => match o with
      | none => Iso.refl _
      | some x => x.elim
    col := fun f => match f with
      | .ev _ => []
      | .coev _ => [none]
    P := fun {_ _ _ _} m => PairNormal.IsRobust φ m
    headMoves := ⟨h.congruence, h.slide, h.involution, h.braid, h.natEv, ?_, h.slideEv, ?_,
      h.zigzagFst, h.zigzagSnd⟩
    col_rem := fun _ => rfl
    col_ins := ?_
    shuffles := ?_ }⟩
  · rintro (_ | x) L L' f
    · exact h.natIns PUnit.unit f
    · exact x.elim
  · rintro (_ | x) y L
    · exact h.slideIns PUnit.unit y L
    · exact x.elim
  · rintro (_ | x) L
    · rfl
    · exact x.elim
  intro Q p hplain _ k m hm
  have hp : pathColours (G := ElbowLayer a b)
      (fun f => match f with
        | .ev _ => ([] : List (Option PEmpty.{t + 1}))
        | .coev _ => [none]) p = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun x hx => hplain (by
      match x with
      | none => exact hx
      | some y => exact y.elim)
  obtain ⟨hk, hiso⟩ := headCircles_elbow (obj := obj) (a := a) (b := b) (e := e) (c := c) k
  have key : ∀ {q : Layers (ElbowLayer a b) [] []} (h : q = circlesPath a b k)
      (i : q.eval obj (ElbowLayer.eval obj e c) ≅ endoPow (c ≫ e) k)
      (m : (p.append q).eval obj (ElbowLayer.eval obj e c) ≅
        (p.append q).eval obj (ElbowLayer.eval obj e c)),
      i = eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) h) ≪≫
        circlesIso obj e c k → PairNormal.IsRobust φ m →
      ∃ σ, IsShuffle (c ≫ e) σ ∧ m = behindIso p (i ≪≫ σ ≪≫ i.symm) := by
    intro q h i m hi hm
    subst h hi
    obtain ⟨σ, hσ, e'⟩ :=
      exists_shuffle_of_coevFree hab hsw _ (fun _ => List.cons_ne_nil _ _) k p hp m hm
    exact ⟨σ, hσ, e'.trans (by ext; simp)⟩
  exact key hk _ m hiso hm

/-- The colours of a stage renamed along a map with a retraction. -/
theorem ColourStage.reindex {K K' : Type t} {d : K → (unit ⟶ tensorObj (obj a) (obj b))}
    (S : ColourStage φ' φ d) (f : K' → K) (g : K → K') (hgf : ∀ x, g (f x) = x) :
    Nonempty (ColourStage φ' φ (fun x => d (f x))) := by
  have h := S.headMoves
  refine ⟨{
    Layer := S.Layer
    hom := S.hom
    rem := S.rem
    ins := fun o => S.ins (o.map f)
    ε := S.ε
    η := fun o L => match o with
      | none => S.η none L
      | some x => S.η (some (f x)) L
    col := fun l => (S.col l).map (Option.map g)
    P := S.P
    headMoves := ⟨h.congruence, h.slide, h.involution, h.braid, h.natEv, ?_, h.slideEv, ?_,
      h.zigzagFst, h.zigzagSnd⟩
    col_rem := fun L => by simp [S.col_rem]
    col_ins := ?_
    shuffles := ?_ }⟩
  · rintro (_ | x) L L' l
    · exact h.natIns none l
    · exact h.natIns (some (f x)) l
  · rintro (_ | x) y L
    · exact h.slideIns none y L
    · exact h.slideIns (some (f x)) y L
  · rintro (_ | x) L <;> simp [S.col_ins, hgf]
  intro Q p hplain hnodup k m hm
  rw [pathColours_map] at hplain hnodup
  exact S.shuffles Q p (fun hx => hplain (List.mem_map.2 ⟨none, hx, rfl⟩))
    (hnodup.of_map _) k m hm

/-- A stage gives one with one colour more. -/
theorem ColourStage.option {K : Type t} {d : Option K → (unit ⟶ tensorObj (obj a) (obj b))}
    (S : ColourStage φ' φ (fun x => d (some x))) : Nonempty (ColourStage φ' φ d) := by
  have h := S.headMoves.stage (d none)
  refine ⟨{
    Layer := InsertLayer a b S.Layer
    hom := InsertLayer.eval S.hom (d none)
    rem := fun L => .old (S.rem L)
    ins := fun o L => match o with
      | none => .old (S.ins none L)
      | some none => .ins L
      | some (some x) => .old (S.ins (some x) L)
    ε := fun L => S.ε L
    η := fun o L => match o with
      | none => S.η none L
      | some none => Iso.refl _
      | some (some x) => S.η (some x) L
    col := insertColours S.col (Option.map some) (some none)
    P := fun {_ _ _ _} m => Inserted (d none) S.P m
    headMoves := ⟨h.congruence, h.slide, h.involution, h.braid, h.natEv, ?_, h.slideEv, ?_,
      h.zigzagFst, h.zigzagSnd⟩
    col_rem := fun L => by simp [insertColours, S.col_rem]
    col_ins := ?_
    shuffles := S.shuffles.insert S.headMoves.congruence (d none) (Option.map some) (some none) }⟩
  · rintro (_ | _ | x) L L' l
    · exact h.natIns (some none) l
    · exact h.natIns none l
    · exact h.natIns (some (some x)) l
  · rintro (_ | _ | x) y L
    · exact h.slideIns (some none) y L
    · exact h.slideIns none y L
    · exact h.slideIns (some (some x)) y L
  · rintro (_ | _ | x) L <;> simp [insertColours, S.col_ins]

/-- When the cusps satisfy the swallowtail, stages exist for every finite set of colours. -/
theorem exists_colourStage (hab : a ≠ b)
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom)
    (K : Type t) [Finite K] :
    ∀ d : K → (unit ⟶ tensorObj (obj a) (obj b)), Nonempty (ColourStage φ' φ d) := by
  induction K using Finite.induction_empty_option with
  | of_equiv e₀ ih =>
    intro d
    obtain ⟨S⟩ := ih (d ∘ e₀)
    obtain ⟨S'⟩ := S.reindex e₀.symm e₀ (fun x => e₀.apply_symm_apply x)
    exact (funext fun x => congrArg d (e₀.apply_symm_apply x) :
      (fun x => (d ∘ e₀) (e₀.symm x)) = d) ▸ ⟨S'⟩
  | h_empty => exact nonempty_colourStage_empty hab hsw
  | h_option ih =>
    intro d
    obtain ⟨S⟩ := ih (fun x => d (some x))
    exact S.option

end CobordismLow
