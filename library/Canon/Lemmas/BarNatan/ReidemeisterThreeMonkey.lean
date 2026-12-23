import Canon.Lemmas.BarNatan.DiskTorsion
import Canon.Lemmas.BarNatan.ReducedEntry
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction

/-!
# The entry of the third Reidemeister move between the two smoothings with a circle

For three strands at the heights `0`, `1`, `2` the chain maps of the third Reidemeister move
have, between the two smoothings with a circle, the entry that Remark 4.6 of Bar-Natan singles
out in Figure 9: a monkey saddle with a cap and a cup.

## Main results

* `BarNatan.reducedHom_capCupMat_apply_circ`: the entry of `(1 - h D) ι (1 - D' h')` from
  `circ` to `circ'`.
* `BarNatan.reducedHom_circleIdent_apply_circle`, `BarNatan.reducedHom_circleIdentInv_apply_circle`:
  that entry as a composite of five cobordisms.
* `BarNatan.triangle_circle_path`, `BarNatan.triangle'_circle_path`: the composite is made of
  disks.
* `BarNatan.eq_zero_of_zsmul_homMk_disks_triangle_circle` and its companion: these entries have
  no torsion.
-/

open CategoryTheory

namespace BarNatan

universe v u

open TangleDiagram

/-- The entry of `(1 - h D) ι (1 - D' h')` from `circ` to `circ'`, when `ι` has no entry out
of `circ` or into `circ'`: the cap, the row `bot` and column `top'` of `D ι D'`, and the cup. -/
theorem reducedHom_capCupMat_apply_circ {C : Type u} [Category.{v} C] [Preadditive C]
    {S : Type} [Fintype S] [DecidableEq S] {X : S → C} {S' : Type} [Fintype S'] [DecidableEq S']
    {Y : S' → C} (H : ∀ a b, X a ⟶ X b) (H' : ∀ a b, Y a ⟶ Y b)
    {bot circ top : S} {bot' circ' top' : S'}
    (D : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) (D' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩)
    (ι : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (hct : circ ≠ top) (hbc' : bot' ≠ circ')
    (hcb' : circ' ≠ bot') (hrow : ∀ y, ι circ y = 0) (hcol : ∀ x, ι x circ' = 0) :
    reducedHom D (capCupMat H bot circ top) D' (capCupMat H' bot' circ' top') ι circ circ' =
      H circ bot ≫ (D ≫ ι ≫ D') bot top' ≫ H' top' circ' := by
  have hrowD : (ι ≫ D') circ top' = 0 := by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [hrow, Limits.zero_comp]
  have hcolD : (D ≫ ι) bot circ' = 0 := by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [hcol, Limits.comp_zero]
  have h1 : (ι ≫ (𝟙 _ - D' ≫ capCupMat H' bot' circ' top')) circ circ' = 0 := by
    rw [comp_sub_capCupMat_apply H' D' hbc', if_neg hcb', if_pos rfl, hrow, hrowD,
      Limits.zero_comp, sub_zero]
  have h2 : (D ≫ ι ≫ (𝟙 _ - D' ≫ capCupMat H' bot' circ' top')) bot circ' =
      -((D ≫ ι ≫ D') bot top' ≫ H' top' circ') := by
    rw [← Category.assoc, comp_sub_capCupMat_apply H' D' hbc', if_neg hcb', if_pos rfl, hcolD,
      Category.assoc, zero_sub]
  unfold reducedHom
  rw [sub_capCupMat_comp_apply H D hct, if_pos rfl, h1, h2, Preadditive.comp_neg, sub_neg_eq_add,
    zero_add]

/-- Where an involution fixes the vertex with the circle, the identification of the vertices
that are not contracted has no entry into it. -/
theorem circleIdent_apply_eq_zero_of_circle {k : ℕ} {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {X Y : (ι₀ → Bool) → Smoothing k} {bot circ top : ι₀ → Bool}
    (τ : (ι₀ → Bool) → ι₀ → Bool) (ε : (ι₀ → Bool) → ℤ) (htau : ∀ a b, b = τ a → a = τ b)
    (hfix : τ circ = circ) (x : ι₀ → Bool) :
    circleIdent X Y bot circ top τ ε x circ = 0 := by
  by_cases hx : x = circ
  · exact circleIdent_apply_of_contracted τ ε circ (Or.inr (Or.inl hx))
  · exact circleIdent_apply_of_ne τ ε x fun h => hx ((htau x circ h).trans hfix)

/-- Where an involution fixes the vertex with the circle, the identification read backwards has
no entry out of it. -/
theorem circleIdentInv_apply_eq_zero_of_circle {k : ℕ} {ι₀ : Type} [Fintype ι₀]
    [DecidableEq ι₀] {X Y : (ι₀ → Bool) → Smoothing k} {bot circ top : ι₀ → Bool}
    (τ : (ι₀ → Bool) → ι₀ → Bool) (ε : (ι₀ → Bool) → ℤ) (htau : ∀ a b, b = τ a → a = τ b)
    (hfix : τ circ = circ) (x : ι₀ → Bool) :
    circleIdentInv X Y bot circ top τ ε circ x = 0 := by
  by_cases hx : x = circ
  · exact circleIdentInv_apply_of_contracted τ ε circ (Or.inr (Or.inl hx))
  · exact circleIdentInv_apply_of_ne τ ε x fun h => hx ((htau x circ h).trans hfix)

/-- Five squares in a row commute. -/
theorem comm_chain_five {C : Type u} [Category.{v} C] {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : C}
    {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {f₄ : a₃ ⟶ a₄} {f₅ : a₄ ⟶ a₅}
    {g₁ : b₀ ⟶ b₁} {g₂ : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃} {g₄ : b₃ ⟶ b₄} {g₅ : b₄ ⟶ b₅}
    {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    (h₁ : f₁ ≫ u₁ = u₀ ≫ g₁) (h₂ : f₂ ≫ u₂ = u₁ ≫ g₂) (h₃ : f₃ ≫ u₃ = u₂ ≫ g₃)
    (h₄ : f₄ ≫ u₄ = u₃ ≫ g₄) (h₅ : f₅ ≫ u₅ = u₄ ≫ g₅) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ u₅ = u₀ ≫ g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅ := by
  simp only [Category.assoc, h₅]
  rw [reassoc_of% h₄, reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- For the heights `0`, `1`, `2` a state of the triangle before the move is the state of its
model. -/
theorem triangle_one_overState' (s : Fin 3 → Bool) : (triangle 1).overState s = s := by
  change (fun c => s c == (triangle 1).oddOver c) = s
  rw [triangle_one_oddOver.1]
  funext c
  fin_cases c <;> simp

/-- For the heights `0`, `1`, `2` a state of the triangle after the move is the state of its
model. -/
theorem triangle'_one_overState' (s : Fin 3 → Bool) : (triangle' 1).overState s = s := by
  change (fun c => s c == (triangle' 1).oddOver c) = s
  rw [triangle_one_oddOver.2]
  funext c
  fin_cases c <;> simp

set_option maxRecDepth 100000 in
/-- The signs of the four edges of the path from circle to circle. -/
theorem triModel_cubeSigns :
    cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, false, false] ![false, true, false] =
        1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, false, false] ![true, false, false] =
        1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) ![true, false, false] ![true, true, false] =
        -1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, false] ![true, true, false] =
        1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the cap of the circle of the first triangle followed by the saddle from
`000` to `100` is the cobordism made of disks. -/
theorem triModelL_cap_comp_saddle :
    (Cobordism.disks (triModelL ![false, true, false])
        (triModelL ![false, false, false])).compSearch
      (Cobordism.ofPortLabel (triLabL ![false, false, false] ![true, false, false]).1
        (triLabL ![false, false, false] ![true, false, false]).2.1
        (triLabL ![false, false, false] ![true, false, false]).2.2) =
      Cobordism.disks (triModelL ![false, true, false]) (triModelL ![true, false, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the saddle from `100` to `110` of the first triangle followed by the cup
that creates the circle is the cobordism made of disks. -/
theorem triModelL_saddle_comp_cup :
    (Cobordism.ofPortLabel (triLabL ![true, false, false] ![true, true, false]).1
        (triLabL ![true, false, false] ![true, true, false]).2.1
        (triLabL ![true, false, false] ![true, true, false]).2.2).compSearch
      (Cobordism.disks (triModelL ![true, true, false]) (triModelL ![false, true, false])) =
      Cobordism.disks (triModelL ![true, false, false]) (triModelL ![false, true, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the disks from the circle of the first triangle to `100` followed by the
identification with `100` on the other side are the disks. -/
theorem triModelL_disks_comp_ident :
    (Cobordism.disks (triModelL ![false, true, false])
        (triModelL ![true, false, false])).compSearch
      (Cobordism.disks (triModelL ![true, false, false]) (triModelR ![true, false, false])) =
      Cobordism.disks (triModelL ![false, true, false]) (triModelR ![true, false, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The monkey saddle.**  From the circle of the first triangle to the circle on the other
side: the disks to `100` followed by the disks to the circle are one disk bounded by the six
ends, a cap and a cup. -/
theorem triModelL_monkeySaddle :
    (Cobordism.disks (triModelL ![false, true, false])
        (triModelR ![true, false, false])).compSearch
      (Cobordism.disks (triModelR ![true, false, false]) (triModelR ![false, true, false])) =
      Cobordism.disks (triModelL ![false, true, false]) (triModelR ![false, true, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the cap of the circle of the second triangle followed by the saddle from
`000` to `100` is the cobordism made of disks. -/
theorem triModelR_cap_comp_saddle :
    (Cobordism.disks (triModelR ![false, true, false])
        (triModelR ![false, false, false])).compSearch
      (Cobordism.ofPortLabel (triLabR ![false, false, false] ![true, false, false]).1
        (triLabR ![false, false, false] ![true, false, false]).2.1
        (triLabR ![false, false, false] ![true, false, false]).2.2) =
      Cobordism.disks (triModelR ![false, true, false]) (triModelR ![true, false, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the saddle from `100` to `110` of the second triangle followed by the cup
that creates the circle is the cobordism made of disks. -/
theorem triModelR_saddle_comp_cup :
    (Cobordism.ofPortLabel (triLabR ![true, false, false] ![true, true, false]).1
        (triLabR ![true, false, false] ![true, true, false]).2.1
        (triLabR ![true, false, false] ![true, true, false]).2.2).compSearch
      (Cobordism.disks (triModelR ![true, true, false]) (triModelR ![false, true, false])) =
      Cobordism.disks (triModelR ![true, false, false]) (triModelR ![false, true, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Between the models, the disks from the circle of the second triangle to `100` followed by the
identification with `100` on the other side are the disks. -/
theorem triModelR_disks_comp_ident :
    (Cobordism.disks (triModelR ![false, true, false])
        (triModelR ![true, false, false])).compSearch
      (Cobordism.disks (triModelR ![true, false, false]) (triModelL ![true, false, false])) =
      Cobordism.disks (triModelR ![false, true, false]) (triModelL ![true, false, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The monkey saddle.**  From the circle of the second triangle to the circle on the other
side: the disks to `100` followed by the disks to the circle are one disk bounded by the six
ends, a cap and a cup. -/
theorem triModelR_monkeySaddle :
    (Cobordism.disks (triModelR ![false, true, false])
        (triModelL ![true, false, false])).compSearch
      (Cobordism.disks (triModelL ![true, false, false]) (triModelL ![false, true, false])) =
      Cobordism.disks (triModelR ![false, true, false]) (triModelL ![false, true, false]) := by
  decide +kernel

/-- Between models in the five states of the path from circle to circle: cap, saddle,
identification, saddle and cup make the cobordism made of disks. -/
theorem triModelL_path {a b c c' b' a' : Fin 3 → Bool} (ha : a = ![false, true, false])
    (hb : b = ![false, false, false]) (hc : c = ![true, false, false])
    (hc' : c' = ![true, false, false]) (hb' : b' = ![true, true, false])
    (ha' : a' = ![false, true, false]) :
    Cob3l.homMk (Cobordism.disks (triModelL a) (triModelL b)) ≫
        Cob3l.homMk (triModelL_isTriModel.cob b c) ≫
        Cob3l.homMk (Cobordism.disks (triModelL c) (triModelR c')) ≫
        Cob3l.homMk (triModelR_isTriModel.cob c' b') ≫
        Cob3l.homMk (Cobordism.disks (triModelR b') (triModelR a')) =
      Cob3l.homMk (Cobordism.disks (triModelL a) (triModelR a')) := by
  subst ha hb hc hc' hb' ha'
  rw [triModelL_cob_eq _ _ (by decide), triModelR_cob_eq _ _ (by decide),
    ← Category.assoc, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch,
    triModelL_cap_comp_saddle, ← Category.assoc, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch, triModelL_disks_comp_ident, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch _ (Cobordism.disks (triModelR _) _),
    triModelR_saddle_comp_cup, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch,
    triModelL_monkeySaddle]

/-- Between models in the five states of the path from circle to circle: cap, saddle,
identification, saddle and cup make the cobordism made of disks. -/
theorem triModelR_path {a b c c' b' a' : Fin 3 → Bool} (ha : a = ![false, true, false])
    (hb : b = ![false, false, false]) (hc : c = ![true, false, false])
    (hc' : c' = ![true, false, false]) (hb' : b' = ![true, true, false])
    (ha' : a' = ![false, true, false]) :
    Cob3l.homMk (Cobordism.disks (triModelR a) (triModelR b)) ≫
        Cob3l.homMk (triModelR_isTriModel.cob b c) ≫
        Cob3l.homMk (Cobordism.disks (triModelR c) (triModelL c')) ≫
        Cob3l.homMk (triModelL_isTriModel.cob c' b') ≫
        Cob3l.homMk (Cobordism.disks (triModelL b') (triModelL a')) =
      Cob3l.homMk (Cobordism.disks (triModelR a) (triModelL a')) := by
  subst ha hb hc hc' hb' ha'
  rw [triModelR_cob_eq _ _ (by decide), triModelL_cob_eq _ _ (by decide),
    ← Category.assoc, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch,
    triModelR_cap_comp_saddle, ← Category.assoc, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch, triModelR_disks_comp_ident, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch _ (Cobordism.disks (triModelL _) _),
    triModelL_saddle_comp_cup, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch,
    triModelR_monkeySaddle]

/-- In the diagrams, the path from circle to circle makes the cobordism made of disks. -/
theorem triangle_circle_path :
    Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![false, true, false])
          ((triangle 1).smoothing ![false, false, false])) ≫
        (triangle 1).cubeEdgeMap ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![true, false, false])
          ((triangle' 1).smoothing ![true, false, false])) ≫
        (triangle' 1).cubeEdgeMap ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![true, true, false])
          ((triangle' 1).smoothing ![false, true, false])) =
      Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![false, true, false])
        ((triangle' 1).smoothing ![false, true, false])) := by
  have hX : (triangle 1).IsModel triModelL := triangle_isModel 1
  have hY : (triangle' 1).IsModel triModelR := triangle'_isModel 1
  refine (cancel_mono (hY.vertexIso ![false, true, false]).hom).1 ?_
  exact (comm_chain_five (hX.vertexIso_disks hX _ _) (hX.vertexIso_naturality _ _)
    (hX.vertexIso_disks hY _ _) (hY.vertexIso_naturality _ _)
    (hY.vertexIso_disks hY _ _)).trans
    ((congrArg ((hX.vertexIso ![false, true, false]).hom ≫ ·) (triModelL_path
      (triangle_one_overState' _) (triangle_one_overState' _) (triangle_one_overState' _)
      (triangle'_one_overState' _) (triangle'_one_overState' _) (triangle'_one_overState' _))).trans
      (hX.vertexIso_disks hY _ _).symm)

/-- In the diagrams, the path from circle to circle makes the cobordism made of disks. -/
theorem triangle'_circle_path :
    Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![false, true, false])
          ((triangle' 1).smoothing ![false, false, false])) ≫
        (triangle' 1).cubeEdgeMap ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![true, false, false])
          ((triangle 1).smoothing ![true, false, false])) ≫
        (triangle 1).cubeEdgeMap ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![true, true, false])
          ((triangle 1).smoothing ![false, true, false])) =
      Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![false, true, false])
        ((triangle 1).smoothing ![false, true, false])) := by
  have hX : (triangle' 1).IsModel triModelR := triangle'_isModel 1
  have hY : (triangle 1).IsModel triModelL := triangle_isModel 1
  refine (cancel_mono (hY.vertexIso ![false, true, false]).hom).1 ?_
  exact (comm_chain_five (hX.vertexIso_disks hX _ _) (hX.vertexIso_naturality _ _)
    (hX.vertexIso_disks hY _ _) (hY.vertexIso_naturality _ _)
    (hY.vertexIso_disks hY _ _)).trans
    ((congrArg ((hX.vertexIso ![false, true, false]).hom ≫ ·) (triModelR_path
      (triangle'_one_overState' _) (triangle'_one_overState' _) (triangle'_one_overState' _)
      (triangle_one_overState' _) (triangle_one_overState' _) (triangle_one_overState' _))).trans
      (hX.vertexIso_disks hY _ _).symm)

/-- The entry of `(1 - h D) ι (1 - D' h')` from `010` to `010` for two cubes with three
coordinates, the homotopies of a circle at `010` and the identification that exchanges the
first two coordinates where the third is `1`: the only path runs through `100`. -/
theorem reducedHom_circleIdent_apply_circle {k : ℕ} {X Y : (Fin 3 → Bool) → Smoothing k}
    (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')) (e' : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s'))
    {τ : (Fin 3 → Bool) → Fin 3 → Bool} {ε : (Fin 3 → Bool) → ℤ}
    (hid : ∀ a, τ a = if a 2 then ![a 1, a 0, a 2] else a)
    (hsign : ∀ a, ε a = if a = ![true, true, true] then -1 else 1) :
    reducedHom (cubeDiff e inferInstance)
        (circleHomotopy X inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        (cubeDiff e' inferInstance)
        (circleHomotopy Y inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        (circleIdent X Y ![false, false, false] ![false, true, false] ![true, true, false] τ ε)
        ![false, true, false] ![false, true, false] =
      -(Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
        e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
        e' ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks (Y ![true, true, false]) (Y ![false, true, false]))) := by
  have hout : ∀ x : Fin 3 → Bool, IsCubeEdge ![false, false, false] x →
      x = ![true, false, false] ∨ x = ![false, true, false] ∨ x = ![false, false, true] := by
    decide
  have htau : ∀ a x : Fin 3 → Bool, x = τ a → a = τ x := by
    simp only [hid]
    decide
  rw [circleHomotopy_eq_capCupMat, circleHomotopy_eq_capCupMat,
    reducedHom_capCupMat_apply_circ _ _ _ _ _ (by decide) (by decide) (by decide)
      (fun y => circleIdent_apply_of_contracted _ _ y (Or.inr (Or.inl rfl)))
      (fun x => circleIdent_apply_eq_zero_of_circle _ _ htau (by rw [hid]; rfl) x)]
  have hmid : (cubeDiff e inferInstance ≫
      circleIdent X Y ![false, false, false] ![false, true, false] ![true, true, false] τ ε ≫
      cubeDiff e' inferInstance) ![false, false, false] ![true, true, false] =
      -(e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
        e' ![true, false, false] ![true, true, false]) := by
    rw [Mat_.comp_apply, Finset.sum_eq_single (![true, false, false] : Fin 3 → Bool)]
    · rw [Mat_.comp_apply, Finset.sum_eq_single (![true, false, false] : Fin 3 → Bool)]
      · simp only [cubeDiff]
        rw [cubeEdge_eq _ _ (by decide), cubeEdge_eq _ _ (by decide),
          circleIdent_apply _ _ (by decide) (by rw [hid]; rfl), hsign, if_neg (by decide),
          triModel_cubeSigns.2.1, triModel_cubeSigns.2.2.1, one_zsmul, one_zsmul, neg_one_zsmul,
          Preadditive.comp_neg, Preadditive.comp_neg]
      · intro y _ hy
        rw [circleIdent_apply_of_ne _ _ _ (by rw [hid]; exact hy), Limits.zero_comp]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro x _ hx
      simp only [cubeDiff]
      by_cases he : IsCubeEdge (![false, false, false] : Fin 3 → Bool) x
      · rw [Mat_.comp_apply, Finset.sum_eq_zero, Limits.comp_zero]
        intro y _
        rcases hout x he with rfl | rfl | rfl
        · exact absurd rfl hx
        · rw [circleIdent_apply_of_contracted _ _ _ (Or.inr (Or.inl rfl)), Limits.zero_comp]
        · by_cases hy : y = ![false, false, true]
          · subst hy
            exact (congrArg (_ ≫ ·) (cubeEdge_eq_zero e' _ (by decide))).trans Limits.comp_zero
          · rw [circleIdent_apply_of_ne _ _ _ (by rw [hid]; exact hy), Limits.zero_comp]
      · rw [cubeEdge_eq_zero _ _ he, Limits.zero_comp]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hmid, triModel_cubeSigns.1, triModel_cubeSigns.2.2.2, one_zsmul, one_zsmul,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, Category.assoc]

/-- The entry of `(1 - h D) ι (1 - D' h')` from `010` to `010` for two cubes with three
coordinates, the homotopies of a circle at `010` and the identification, read
backwards, that exchanges the first two coordinates where the third is `1`. -/
theorem reducedHom_circleIdentInv_apply_circle {k : ℕ} {X Y : (Fin 3 → Bool) → Smoothing k}
    (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')) (e' : ∀ s s', Cob3l.of (Y s) ⟶ Cob3l.of (Y s'))
    {τ : (Fin 3 → Bool) → Fin 3 → Bool} {ε : (Fin 3 → Bool) → ℤ}
    (hid : ∀ a, τ a = if a 2 then ![a 1, a 0, a 2] else a)
    (hsign : ∀ a, ε a = if a = ![true, true, true] then -1 else 1) :
    reducedHom (cubeDiff e inferInstance)
        (circleHomotopy X inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        (cubeDiff e' inferInstance)
        (circleHomotopy Y inferInstance ![false, false, false] ![false, true, false]
          ![true, true, false])
        (circleIdentInv Y X ![false, false, false] ![false, true, false] ![true, true, false] τ ε)
        ![false, true, false] ![false, true, false] =
      -(Cob3l.homMk (Cobordism.disks (X ![false, true, false]) (X ![false, false, false])) ≫
        e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
        e' ![true, false, false] ![true, true, false] ≫
        Cob3l.homMk (Cobordism.disks (Y ![true, true, false]) (Y ![false, true, false]))) := by
  have hout : ∀ x : Fin 3 → Bool, IsCubeEdge ![false, false, false] x →
      x = ![true, false, false] ∨ x = ![false, true, false] ∨ x = ![false, false, true] := by
    decide
  have htau : ∀ a x : Fin 3 → Bool, x = τ a → a = τ x := by
    simp only [hid]
    decide
  rw [circleHomotopy_eq_capCupMat, circleHomotopy_eq_capCupMat,
    reducedHom_capCupMat_apply_circ _ _ _ _ _ (by decide) (by decide) (by decide)
      (fun x => circleIdentInv_apply_eq_zero_of_circle _ _ htau (by rw [hid]; rfl) x)
      (fun y => circleIdentInv_apply_of_contracted _ _ y (Or.inr (Or.inl rfl)))]
  have hmid : (cubeDiff e inferInstance ≫
      circleIdentInv Y X ![false, false, false] ![false, true, false] ![true, true, false] τ ε ≫
      cubeDiff e' inferInstance) ![false, false, false] ![true, true, false] =
      -(e ![false, false, false] ![true, false, false] ≫
        Cob3l.homMk (Cobordism.disks (X ![true, false, false]) (Y ![true, false, false])) ≫
        e' ![true, false, false] ![true, true, false]) := by
    rw [Mat_.comp_apply, Finset.sum_eq_single (![true, false, false] : Fin 3 → Bool)]
    · rw [Mat_.comp_apply, Finset.sum_eq_single (![true, false, false] : Fin 3 → Bool)]
      · simp only [cubeDiff]
        rw [cubeEdge_eq _ _ (by decide), cubeEdge_eq _ _ (by decide),
          circleIdentInv_apply _ _ (by decide) (by rw [hid]; rfl), hsign, if_neg (by decide),
          triModel_cubeSigns.2.1, triModel_cubeSigns.2.2.1, one_zsmul, one_zsmul, neg_one_zsmul,
          Preadditive.comp_neg, Preadditive.comp_neg]
      · intro y _ hy
        rw [circleIdentInv_apply_of_ne _ _ _ (fun h => hy (by rw [htau _ _ h, hid]; rfl)),
          Limits.zero_comp]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro x _ hx
      simp only [cubeDiff]
      by_cases he : IsCubeEdge (![false, false, false] : Fin 3 → Bool) x
      · rw [Mat_.comp_apply, Finset.sum_eq_zero, Limits.comp_zero]
        intro y _
        rcases hout x he with rfl | rfl | rfl
        · exact absurd rfl hx
        · rw [circleIdentInv_apply_eq_zero_of_circle _ _ htau (by rw [hid]; rfl) y,
            Limits.zero_comp]
        · by_cases hy : y = ![false, false, true]
          · subst hy
            exact (congrArg (_ ≫ ·) (cubeEdge_eq_zero e' _ (by decide))).trans Limits.comp_zero
          · rw [circleIdentInv_apply_of_ne _ _ _ (fun h => hy (by rw [htau _ _ h, hid]; rfl)),
              Limits.zero_comp]
      · rw [cubeEdge_eq_zero _ _ he, Limits.zero_comp]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hmid, triModel_cubeSigns.1, triModel_cubeSigns.2.2.2, one_zsmul, one_zsmul,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, Category.assoc]

/-- The planar arc diagram that closes up a disk with six marked points by three arcs: one
joining the marked points `0` and `5` of the one hole, one joining `1` and `2`, and one joining
`3` and `4`; it has no marked point on the outer circle. -/
def closeSixThree : ArcDiagram (Fin 1) (fun _ => 6) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![5, 2, 1, 4, 3, 0] y.2⟩)
  loops := 0

/-- The arc diagram `closeSixThree` is planar. -/
theorem closeSixThree_isDrawable : closeSixThree.IsDrawable := by decide

set_option maxRecDepth 100000 in
/-- Between the models, the saddle from `000` that splits the circle of the triangle before the
move off, the disks and the saddle to `110` that merges the other circle are the disks. -/
theorem triModelL_saddle_disks_saddle :
    ((Cobordism.ofPortLabel (triLabL ![false, false, false] ![false, true, false]).1
        (triLabL ![false, false, false] ![false, true, false]).2.1
        (triLabL ![false, false, false] ![false, true, false]).2.2).compSearch
      (Cobordism.disks (triModelL ![false, true, false])
        (triModelR ![false, true, false]))).compSearch
      (Cobordism.ofPortLabel (triLabR ![false, true, false] ![true, true, false]).1
        (triLabR ![false, true, false] ![true, true, false]).2.1
        (triLabR ![false, true, false] ![true, true, false]).2.2) =
      Cobordism.disks (triModelL ![false, false, false]) (triModelR ![true, true, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by `BarNatan.closeSixThree`, the disks from the model `000` of the triangle before
the move to the model `110` of the triangle after it are a saddle of four circles, with a
matrix entry `1` in Khovanov's topological field theory. -/
theorem khovanovEntry_disks_triModelL_000_110 :
    (closeSixThree.map (O := fun _ => triModelL ![false, false, false])
      (O' := fun _ => triModelR ![true, true, false])
      fun _ => Cobordism.disks (triModelL ![false, false, false])
        (triModelR ![true, true, false])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **The monkey saddle with a cap and a cup has no torsion**: no nonzero integer multiple of
the disks between the smoothings with a circle, out of the triangle before the move, is zero. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle_circle {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![false, true, false])
      ((triangle' 1).smoothing ![false, true, false])) = 0) : n = 0 := by
  have hX : (triangle 1).IsModel triModelL := triangle_isModel 1
  have hY : (triangle' 1).IsModel triModelR := triangle'_isModel 1
  have h1 : (hX.vertexIso ![false, true, false]).hom ≫
      (n • Cob3l.homMk (Cobordism.disks (triModelL ((triangle 1).overState ![false, true, false]))
        (triModelR ((triangle' 1).overState ![false, true, false])))) = 0 :=
    (Preadditive.comp_zsmul _ _ _).trans ((congrArg (n • ·) (hX.vertexIso_disks hY _ _).symm).trans
      ((Preadditive.zsmul_comp _ _ _).symm.trans ((congrArg (· ≫ _) h).trans Limits.zero_comp)))
  have h2 : n • Cob3l.homMk
      (Cobordism.disks (triModelL ((triangle 1).overState ![false, true, false]))
      (triModelR ((triangle' 1).overState ![false, true, false]))) = 0 :=
    (cancel_epi (hX.vertexIso ![false, true, false]).hom).1 (h1.trans Limits.comp_zero.symm)
  rw [triangle_one_overState' ![false, true, false], triangle'_one_overState' ![false, true,
      false]] at h2
  refine Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixThree closeSixThree_isDrawable _ _ _
    khovanovEntry_disks_triModelL_000_110 ?_
  rw [← triModelL_saddle_disks_saddle, ← Cobordism.comp_eq_compSearch,
    ← Cobordism.comp_eq_compSearch, ← Cob3l.homMk_comp, ← Cob3l.homMk_comp,
    ← Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, h2, Limits.comp_zero, Limits.zero_comp]

set_option maxRecDepth 100000 in
/-- Between the models, the saddle from `000` that splits the circle of the triangle after the
move off, the disks and the saddle to `110` that merges the other circle are the disks. -/
theorem triModelR_saddle_disks_saddle :
    ((Cobordism.ofPortLabel (triLabR ![false, false, false] ![false, true, false]).1
        (triLabR ![false, false, false] ![false, true, false]).2.1
        (triLabR ![false, false, false] ![false, true, false]).2.2).compSearch
      (Cobordism.disks (triModelR ![false, true, false])
        (triModelL ![false, true, false]))).compSearch
      (Cobordism.ofPortLabel (triLabL ![false, true, false] ![true, true, false]).1
        (triLabL ![false, true, false] ![true, true, false]).2.1
        (triLabL ![false, true, false] ![true, true, false]).2.2) =
      Cobordism.disks (triModelR ![false, false, false]) (triModelL ![true, true, false]) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by `BarNatan.closeSixThree`, the disks from the model `000` of the triangle after
the move to the model `110` of the triangle before it are a saddle of four circles, with a
matrix entry `1` in Khovanov's topological field theory. -/
theorem khovanovEntry_disks_triModelR_000_110 :
    (closeSixThree.map (O := fun _ => triModelR ![false, false, false])
      (O' := fun _ => triModelL ![true, true, false])
      fun _ => Cobordism.disks (triModelR ![false, false, false])
        (triModelL ![true, true, false])).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- **The monkey saddle with a cap and a cup has no torsion**: no nonzero integer multiple of
the disks between the smoothings with a circle, out of the triangle after the move, is zero. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle'_circle {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![false, true, false])
      ((triangle 1).smoothing ![false, true, false])) = 0) : n = 0 := by
  have hX : (triangle' 1).IsModel triModelR := triangle'_isModel 1
  have hY : (triangle 1).IsModel triModelL := triangle_isModel 1
  have h1 : (hX.vertexIso ![false, true, false]).hom ≫
      (n • Cob3l.homMk (Cobordism.disks (triModelR ((triangle' 1).overState ![false, true, false]))
        (triModelL ((triangle 1).overState ![false, true, false])))) = 0 :=
    (Preadditive.comp_zsmul _ _ _).trans ((congrArg (n • ·) (hX.vertexIso_disks hY _ _).symm).trans
      ((Preadditive.zsmul_comp _ _ _).symm.trans ((congrArg (· ≫ _) h).trans Limits.zero_comp)))
  have h2 : n • Cob3l.homMk
      (Cobordism.disks (triModelR ((triangle' 1).overState ![false, true, false]))
      (triModelL ((triangle 1).overState ![false, true, false]))) = 0 :=
    (cancel_epi (hX.vertexIso ![false, true, false]).hom).1 (h1.trans Limits.comp_zero.symm)
  rw [triangle'_one_overState' ![false, true, false], triangle_one_overState' ![false, true,
      false]] at h2
  refine Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixThree closeSixThree_isDrawable _ _ _
    khovanovEntry_disks_triModelR_000_110 ?_
  rw [← triModelR_saddle_disks_saddle, ← Cobordism.comp_eq_compSearch,
    ← Cobordism.comp_eq_compSearch, ← Cob3l.homMk_comp, ← Cob3l.homMk_comp,
    ← Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, h2, Limits.comp_zero, Limits.zero_comp]

end BarNatan
