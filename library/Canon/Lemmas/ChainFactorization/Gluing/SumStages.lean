/-
Gluing decompositions side by side.
-/
import Canon.Lemmas.ChainFactorization.Gluing.IntervalGluing
import Canon.BlobComplex.Configuration

/-!
# Gluing decompositions side by side

Decompositions of `W` and of `V` give one of `W ⊔ V`: first all gluings of the first, then those
of the second.  A stage of either one, next to a stage of the other, is a stage of the sum.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- Two homeomorphisms side by side. -/
def Manifold.sumMap {X W Y V : Manifold k} (e : X ≃ₜ W) (e' : Y ≃ₜ V) : X.sum Y ≃ₜ W.sum V :=
  e.sumCongr e'

/-- The gluing `g` to the right of a manifold `Z` that is left alone. -/
def Gluing.sumLeft {X W : Manifold (k + 1)} (g : Gluing X W) (Z : Manifold (k + 1)) :
    Gluing (Z.sum X) (Z.sum W) :=
  ((g.sumRight Z).precomp (Manifold.swap Z X)).postcomp (Manifold.swap W Z)

theorem Gluing.sumLeft_proj {X W : Manifold (k + 1)} (g : Gluing X W) (Z : Manifold (k + 1))
    (p : Z.sum X) : (g.sumLeft Z).proj p = Sum.map id g.proj p := by
  cases p <;> rfl

/-- A decomposition to the right of a homeomorphism. -/
def GluingSequence.besideHomeo : ∀ {k : ℕ} {X W : Manifold k} (_ : X ≃ₜ W) {Y V : Manifold k},
    GluingSequence Y V → GluingSequence (X.sum Y) (W.sum V)
  | _, X, W, e, Y, V, .homeo e' => .homeo (e.sumCongr e' : X.sum Y ≃ₜ W.sum V)
  | _, X, _, e, _, _, .glue g h => .glue (g.sumLeft X) (besideHomeo e h)

/-- Two decompositions side by side. -/
def GluingSequence.sum : ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W →
    ∀ {Y V : Manifold k}, GluingSequence Y V → GluingSequence (X.sum Y) (W.sum V)
  | _, _, _, .homeo e, _, _, h' => besideHomeo e h'
  | _, _, _, .glue g h, Y, _, h' => .glue (g.sumRight Y) (h.sum h')

theorem GluingSequence.proj_besideHomeo :
    ∀ {k : ℕ} {X W : Manifold k} (e : X ≃ₜ W) {Y V : Manifold k} (h : GluingSequence Y V)
      (p : X.sum Y), (besideHomeo e h).proj p = Sum.map e h.proj p
  | _, _, _, _, _, _, .homeo _, p => by cases p <;> rfl
  | _, X, _, e, _, _, .glue g h, p =>
    ((besideHomeo e h).proj.comp_apply (g.sumLeft X).proj p).trans
      ((proj_besideHomeo e h _).trans (by rw [g.sumLeft_proj]; cases p <;> rfl))

theorem GluingSequence.proj_sum :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) {Y V : Manifold k}
      (h' : GluingSequence Y V) (p : X.sum Y), (h.sum h').proj p = Sum.map h.proj h'.proj p
  | _, _, _, .homeo e, _, _, h', p => proj_besideHomeo e h' p
  | _, _, _, .glue g h, Y, _, h', p =>
    ((h.sum h').proj.comp_apply (g.sumRight Y).proj p).trans
      ((proj_sum h h' _).trans (by cases p <;> rfl))

namespace SystemOfFields

variable {N : ℕ} (S : SystemOfFields N)

/-- Gluing to the right of a manifold that is left alone keeps the field on it. -/
theorem glue_sumLeft {X W : Manifold (k + 1)} (g : Gluing X W) (Z : Manifold (k + 1))
    (x : S.Field X) (z : S.Field Z) :
    S.glue (g.sumLeft Z) (S.sumEquiv Z X (z, x)) =
      (S.glue g x).map fun w => S.sumEquiv Z W (z, w) := by
  rw [S.glue_sumEquiv (Gluing.trivial Z) g (g.sumLeft Z) (fun p => g.sumLeft_proj Z _)
    (fun p => g.sumLeft_proj Z _) z x, S.glue_trivial]
  rfl

theorem glueAlong_besideHomeo :
    ∀ {k : ℕ} {X W : Manifold k} (e : X ≃ₜ W) {Y V : Manifold k} (h : GluingSequence Y V)
      (x : S.Field X) (y : S.Field Y),
      S.glueAlong (GluingSequence.besideHomeo e h) (S.sumEquiv X Y (x, y)) =
        (S.glueAlong h y).map fun v => S.sumEquiv W V (S.map e x, v)
  | _, _, _, e, _, _, .homeo e', x, y => congrArg some (S.map_sumEquiv e e' x y)
  | _, X, _, e, _, _, .glue g h, x, y => by
    show (S.glue (g.sumLeft X) _).bind _ = ((S.glue g y).bind _).map _
    rw [S.glue_sumLeft g X y x]
    cases S.glue g y with
    | none => rfl
    | some w => exact glueAlong_besideHomeo e h x w

/-- Gluing along two decompositions side by side is gluing along each. -/
theorem glueAlong_sum :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) {Y V : Manifold k}
      (h' : GluingSequence Y V) (x : S.Field X) (y : S.Field Y),
      S.glueAlong (h.sum h') (S.sumEquiv X Y (x, y)) =
        (S.glueAlong h x).bind fun w => (S.glueAlong h' y).map fun v => S.sumEquiv W V (w, v)
  | _, _, _, .homeo e, _, _, h', x, y => S.glueAlong_besideHomeo e h' x y
  | _, _, _, .glue g h, Y, _, h', x, y => by
    show (S.glue (g.sumRight Y) _).bind _ = ((S.glue g x).bind _).bind _
    rw [S.glue_sumEquiv g (Gluing.trivial Y) (g.sumRight Y) (fun _ => rfl) (fun _ => rfl) x y,
      S.glue_trivial]
    cases S.glue g x with
    | none => rfl
    | some w => exact glueAlong_sum h h' w y

end SystemOfFields

namespace GluingSequence

/-- A stage of the first decomposition, next to the start of the second, is a stage of the
sum. -/
theorem IsStage.sum_left {k : ℕ} {X W Z : Manifold k} {h : GluingSequence X W}
    {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z W} (H : h.IsStage d₁ d₂)
    {Y V : Manifold k} (h' : GluingSequence Y V) :
    ∃ D₁ : GluingSequence (X.sum Y) (Z.sum Y), (h.sum h').IsStage D₁ (d₂.sum h') ∧
      ∀ {N : ℕ} (S : SystemOfFields N) (x : S.Field X) (y : S.Field Y),
        S.glueAlong D₁ (S.sumEquiv X Y (x, y)) =
          (S.glueAlong d₁ x).map fun z => S.sumEquiv Z Y (z, y) := by
  induction H with
  | here h =>
    exact ⟨_, .here _, fun S x y =>
      congrArg some ((S.map_refl _ _).trans (by rw [S.map_refl]))⟩
  | later g _ ih =>
    obtain ⟨D₁, hD, hval⟩ := ih h'
    refine ⟨.glue (g.sumRight Y) D₁, .later _ hD, fun S x y => ?_⟩
    show (S.glue (g.sumRight Y) _).bind _ = ((S.glue g x).bind _).map _
    rw [S.glue_sumEquiv g (Gluing.trivial Y) (g.sumRight Y) (fun _ => rfl) (fun _ => rfl) x y,
      S.glue_trivial]
    cases S.glue g x with
    | none => rfl
    | some w => exact hval S w y

theorem IsStage.besideHomeo {k : ℕ} {Y V Z : Manifold k} {h : GluingSequence Y V}
    {d₁ : GluingSequence Y Z} {d₂ : GluingSequence Z V} (H : h.IsStage d₁ d₂)
    {X W : Manifold k} (e : X ≃ₜ W) :
    ∃ D₁ : GluingSequence (X.sum Y) (X.sum Z),
      (GluingSequence.besideHomeo e h).IsStage D₁ (GluingSequence.besideHomeo e d₂) ∧
      ∀ {N : ℕ} (S : SystemOfFields N) (x : S.Field X) (y : S.Field Y),
        S.glueAlong D₁ (S.sumEquiv X Y (x, y)) =
          (S.glueAlong d₁ y).map fun z => S.sumEquiv X Z (x, z) := by
  induction H with
  | here h =>
    exact ⟨_, .here _, fun S x y =>
      congrArg some ((S.map_refl _ _).trans (by rw [S.map_refl]))⟩
  | later g _ ih =>
    obtain ⟨D₁, hD, hval⟩ := ih e
    refine ⟨.glue (g.sumLeft X) D₁, .later _ hD, fun S x y => ?_⟩
    show (S.glue (g.sumLeft X) _).bind _ = ((S.glue g y).bind _).map _
    rw [S.glue_sumLeft g X y x]
    cases S.glue g y with
    | none => rfl
    | some w => exact hval S x w

/-- A stage of the second decomposition, next to the end of the first, is a stage of the sum. -/
theorem IsStage.sum_right : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W)
    {Y V Z : Manifold k} {h' : GluingSequence Y V} {d₁ : GluingSequence Y Z}
    {d₂ : GluingSequence Z V}, h'.IsStage d₁ d₂ →
    ∃ (X' : Manifold k) (hX : GluingSequence X X') (e : X' ≃ₜ W)
      (D₁ : GluingSequence (X.sum Y) (X'.sum Z)),
      (h.sum h').IsStage D₁ (GluingSequence.besideHomeo e d₂) ∧
      (∀ {N : ℕ} (S : SystemOfFields N) (x : S.Field X),
        (S.glueAlong hX x).map (S.map e) = S.glueAlong h x) ∧
      ∀ {N : ℕ} (S : SystemOfFields N) (x : S.Field X) (y : S.Field Y),
        S.glueAlong D₁ (S.sumEquiv X Y (x, y)) = (S.glueAlong hX x).bind fun w =>
          (S.glueAlong d₁ y).map fun z => S.sumEquiv X' Z (w, z)
  | _, X, _, .homeo e, _, _, _, _, _, _, H => by
    obtain ⟨D₁, hD, hval⟩ := H.besideHomeo e
    refine ⟨X, .homeo (Homeomorph.refl X), e, D₁, hD, fun S x => ?_, fun S x y => ?_⟩
    · exact congrArg some (congrArg (S.map e) (S.map_refl _ _))
    · rw [hval S x y, S.glueAlong_refl]; rfl
  | _, _, _, .glue g h, Y, _, _, _, _, _, H => by
    obtain ⟨X', hX, e, D₁, hD, hval, hval'⟩ := sum_right h H
    refine ⟨X', .glue g hX, e, .glue (g.sumRight Y) D₁, .later _ hD, fun S x => ?_,
      fun S x y => ?_⟩
    · show ((S.glue g x).bind _).map _ = (S.glue g x).bind _
      cases S.glue g x with
      | none => rfl
      | some w => exact hval S w
    · show (S.glue (g.sumRight Y) _).bind _ = ((S.glue g x).bind _).bind _
      rw [S.glue_sumEquiv g (Gluing.trivial Y) (g.sumRight Y) (fun _ => rfl) (fun _ => rfl) x y,
        S.glue_trivial]
      cases S.glue g x with
      | none => rfl
      | some w => exact hval' S w y

end GluingSequence

end BlobComplex

end
