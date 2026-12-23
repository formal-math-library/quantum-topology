/-
The fixed points of reflections of glued bordisms, and the classes which commute with reflections.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.BordismPresentation.Model.CircleClasses
import Canon.Lemmas.BordismPresentation.Model.RealCells

/-!
# Fixed points of reflections

The fixed points of a map made of reflections on the pieces of a gluing or of a disjoint union are
the real points made of those of the pieces.  A map which preserves the product structure of a
cylinder glued to a bordism with real points fixes exactly the segments over the real points of
the seam.  A class which carries one such map to another keeps the real points.

## Main results

* `fixed_glue`, `fixed_sum`, `fixed_of_isFibrewise`: the pieces.
* `fixed_sum_cylinder_glue`, `fixed_cylinder_sum_glue`, `fixed_companion_glue`: the shapes of the
  surfaces of the associator and of the unitors.
* `keeps_of_isEquivariant`, `keeps_of_isEquivariant_companion`: the classes.
-/

open scoped Manifold ContDiff
open Set Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The real points of a disjoint union of two manifolds with real points. -/
abbrev endSum {M M' : ClosedOrientedManifold m} (R : Set M.carrier) (R' : Set M'.carrier) :
    Set (M.sum M').carrier :=
  {x | Sum.elim (· ∈ R) (· ∈ R') x}

/-- A point of an embedded piece is fixed exactly when it is fixed in the piece. -/
theorem fixed_inclusion {A B : Type*} {j : A → B} (hj : Injective j) {τ : B → B} {τ₁ : A → A}
    {p : A} (e : τ (j p) = j (τ₁ p)) : τ (j p) = j p ↔ τ₁ p = p := by
  rw [e, hj.eq_iff]

section Pieces

variable {f : BordismB M N} {g : BordismB N P} {RM : Set M.carrier} {RN : Set N.carrier}
  {RP : Set P.carrier} {Rf : Set f.carrier} {Rg : Set g.carrier}
  {τ : (glue f g).carrier → (glue f g).carrier} {τ₁ : f.carrier → f.carrier}
  {τ₂ : g.carrier → g.carrier}

/-- The fixed points of a map made of maps of the two pieces of a gluing. -/
theorem fixed_glue (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RN RP g Rg)
    (e₁ : ∀ p, τ (glueL f g p) = glueL f g (τ₁ p))
    (e₂ : ∀ q, τ (glueR f g q) = glueR f g (τ₂ q)) (h₁ : ∀ p, τ₁ p = p ↔ p ∈ Rf)
    (h₂ : ∀ q, τ₂ q = q ↔ q ∈ Rg) : ∀ x, τ x = x ↔ x ∈ glueSet Rf Rg := fun x => by
  rcases glue_cases f g x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ((fixed_inclusion (injective_glueInl f g) (e₁ p)).trans (h₁ p)).trans
      (glueL_mem_glueSet hf hg p).symm
  · exact ((fixed_inclusion (injective_glueInr f g) (e₂ q)).trans (h₂ q)).trans
      (glueR_mem_glueSet hf hg q).symm

/-- At the seam of a gluing the map fixes the real points of the common end. -/
theorem fixed_seam (hg : IsRealSet RN RP g Rg) (e₂ : ∀ q, τ (glueR f g q) = glueR f g (τ₂ q))
    (h₂ : ∀ q, τ₂ q = q ↔ q ∈ Rg) (y : N.carrier) :
    τ (glueL f g (f.outCollar (halfLineMk 0, y))) = glueL f g (f.outCollar (halfLineMk 0, y)) ↔
      y ∈ RN := by
  rw [show glueL f g (f.outCollar (halfLineMk 0, y)) = glueR f g (g.inCollar (halfLineMk 0, y))
    from (glueInl_eq_glueInr_iff f g _ _).2 ⟨y, rfl, rfl⟩, e₂,
    (show Injective (glueR f g) from injective_glueInr f g).eq_iff, h₂]
  exact hg.inCollar_mem _ y

end Pieces

/-- The fixed points of a map made of maps of two summands. -/
theorem fixed_sum {M' N' : ClosedOrientedManifold m} {f : BordismB M N} {g : BordismB M' N'}
    {Rf : Set f.carrier} {Rg : Set g.carrier} {τ : (f.sum g).carrier → (f.sum g).carrier}
    {τ₁ : f.carrier → f.carrier} {τ₂ : g.carrier → g.carrier}
    (e₁ : ∀ p, τ (Sum.inl p) = Sum.inl (τ₁ p)) (e₂ : ∀ q, τ (Sum.inr q) = Sum.inr (τ₂ q))
    (h₁ : ∀ p, τ₁ p = p ↔ p ∈ Rf) (h₂ : ∀ q, τ₂ q = q ↔ q ∈ Rg) :
    ∀ x, τ x = x ↔ x ∈ sumSet Rf Rg := by
  rintro (p | q)
  · rw [e₁]; exact Sum.inl_injective.eq_iff.trans (h₁ p)
  · rw [e₂]; exact Sum.inr_injective.eq_iff.trans (h₂ q)

/-- A map which preserves a product structure fixes the segments over the points which it fixes
at the outgoing end. -/
theorem fixed_of_isFibrewise {S : BordismB M N} {f : M.carrier → N.carrier}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : BordismB.IsProduct S f c) {τ : S.carrier → S.carrier} (hτ : IsFibrewise τ)
    {RM : Set M.carrier}
    (hout : ∀ x, τ (S.outCollar (halfLineMk 0, f x)) = S.outCollar (halfLineMk 0, f x) ↔ x ∈ RM) :
    ∀ p, τ p = p ↔ (c.symm p).2 ∈ RM := by
  obtain ⟨ρ, hρ⟩ := hτ.exists_apply_eq h
  have h1 : ∀ x, S.outCollar (halfLineMk 0, f x) = c (⟨1, zero_le_one, le_rfl⟩, x) := fun x =>
    h.2.2 _ _ _ (by
      rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl,
        halfLineCoord_mk_of_nonneg le_rfl]
      norm_num)
  have key : ∀ u x, τ (c (u, x)) = c (u, x) ↔ ρ x = x := fun u x => by
    rw [hρ]
    exact c.injective.eq_iff.trans Prod.mk_right_inj
  intro p
  obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective p
  exact ((key u x).trans ((key ⟨1, zero_le_one, le_rfl⟩ x).symm.trans
    (h1 x ▸ hout x))).trans (Iff.of_eq (congrArg (fun w => Prod.snd w ∈ RM)
      (c.symm_apply_apply (u, x))).symm)

section Shapes

variable {X Y Z W : CobBicat m} {RX : Set X.as.carrier} {RY : Set Y.as.carrier}
  {RZ : Set Z.as.carrier} {RW : Set W.as.carrier} {f : X ⟶ Y} {Rf : Set (BordismB.carrier f)}
  {δ : BordismB.carrier f → BordismB.carrier f}

/-- The fixed points of the reflection of a bordism next to a cylinder glued to a bordism. -/
theorem fixed_sum_cylinder_glue {g : Y.sum W ⟶ Z} {Rg : Set (BordismB.carrier g)}
    {σ : BordismB.carrier g → BordismB.carrier g}
    {τ : BordismB.carrier (homSum f (𝟙 W) ≫ g) → BordismB.carrier (homSum f (𝟙 W) ≫ g)}
    (hf : IsRealSet RX RY f Rf) (hg : IsRealSet (endSum RY RW) RZ g Rg)
    (hδ : ∀ p, δ p = p ↔ p ∈ Rf) (hσ : ∀ q, σ q = q ↔ q ∈ Rg)
    (hτ : IsPiecewiseMap (glueL (homSum f (𝟙 W)) g) (glueR (homSum f (𝟙 W)) g)
      (IsPiecewiseMap Sum.inl Sum.inr (· = δ) IsFibrewise) (· = σ) τ) :
    ∀ x, τ x = x ↔ x ∈ glueSet (sumSet Rf (segmentSet RW)) Rg := by
  obtain ⟨τP, _, ⟨_, τc, rfl, hc, ed, ec⟩, rfl, e₁, e₂⟩ := hτ
  refine fixed_glue (hf.sum (isRealSet_segmentSet RW)) hg e₁ e₂ (fixed_sum ed ec hδ ?_) hσ
  refine fixed_of_isFibrewise (isProduct_cylinderChart W.as) hc fun y => ?_
  refine Iff.trans ?_ (fixed_seam hg e₂ hσ (Sum.inr y))
  exact ((fixed_inclusion (injective_glueInl _ _) (e₁ _)).trans
    (fixed_inclusion Sum.inr_injective (ec _))).symm

/-- The fixed points of the reflection of a cylinder next to a bordism glued to a bordism. -/
theorem fixed_cylinder_sum_glue {g : W.sum Y ⟶ Z} {Rg : Set (BordismB.carrier g)}
    {σ : BordismB.carrier g → BordismB.carrier g}
    {τ : BordismB.carrier (homSum (𝟙 W) f ≫ g) → BordismB.carrier (homSum (𝟙 W) f ≫ g)}
    (hf : IsRealSet RX RY f Rf) (hg : IsRealSet (endSum RW RY) RZ g Rg)
    (hδ : ∀ p, δ p = p ↔ p ∈ Rf) (hσ : ∀ q, σ q = q ↔ q ∈ Rg)
    (hτ : IsPiecewiseMap (glueL (homSum (𝟙 W) f) g) (glueR (homSum (𝟙 W) f) g)
      (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = δ)) (· = σ) τ) :
    ∀ x, τ x = x ↔ x ∈ glueSet (sumSet (segmentSet RW) Rf) Rg := by
  obtain ⟨τP, _, ⟨τc, _, hc, rfl, ec, ed⟩, rfl, e₁, e₂⟩ := hτ
  refine fixed_glue ((isRealSet_segmentSet RW).sum hf) hg e₁ e₂ (fixed_sum ec ed ?_ hδ) hσ
  refine fixed_of_isFibrewise (isProduct_cylinderChart W.as) hc fun y => ?_
  refine Iff.trans ?_ (fixed_seam hg e₂ hσ (Sum.inl y))
  exact ((fixed_inclusion (injective_glueInl _ _) (e₁ _)).trans
    (fixed_inclusion Sum.inl_injective (ec _))).symm

/-- The fixed points of a map which preserves a companion glued to a bordism and reflects that
bordism. -/
theorem fixed_companion_glue {φ : Tight X Y} {g : Y ⟶ Z} {Rg : Set (BordismB.carrier g)}
    {τ : BordismB.carrier (companion φ ≫ g) → BordismB.carrier (companion φ ≫ g)}
    {R₂ : (BordismB.carrier g → BordismB.carrier g) → Prop}
    (hφ : ∀ x, φ.1 x ∈ RY ↔ x ∈ RX) (hg : IsRealSet RY RZ g Rg)
    (hR₂ : ∀ σ, R₂ σ → ∀ q, σ q = q ↔ q ∈ Rg)
    (hτ : IsPiecewiseMap (glueL (companion φ) g) (glueR (companion φ) g) IsFibrewise R₂ τ) :
    ∀ x, τ x = x ↔ x ∈ glueSet (companionSet φ RX) Rg := by
  obtain ⟨τc, σ, hc, h₂, e₁, e₂⟩ := hτ
  refine fixed_glue (isRealSet_companion φ hφ) hg e₁ e₂ ?_ (hR₂ σ h₂)
  refine fixed_of_isFibrewise (isProduct_ofDiffeoChart φ.1 φ.2) hc fun x => ?_
  refine Iff.trans ?_ ((fixed_seam hg e₂ (hR₂ σ h₂) (φ.1 x)).trans (hφ x))
  exact (fixed_inclusion (injective_glueInl _ _) (e₁ _)).symm

/-- A class which carries one map to another keeps their fixed points. -/
theorem keeps_of_isEquivariant {S T : BordismB M N} {a : Class S T} {R : Set S.carrier}
    {R' : Set T.carrier} {τ : S.carrier → S.carrier} {τ' : T.carrier → T.carrier}
    (ha : a.IsEquivariant τ τ') (h : ∀ x, τ x = x ↔ x ∈ R) (h' : ∀ y, τ' y = y ↔ y ∈ R') :
    Keeps R R' a := by
  obtain ⟨p, rfl, hp⟩ := ha.exists_eq_ofDiffeo
  refine keeps_ofDiffeo p fun x => ?_
  rw [← h', ← hp]
  exact p.toDiffeomorph.injective.eq_iff.trans (h x)

/-- A class which carries a reflection to a map preserving the product structure of a companion
keeps the real points. -/
theorem keeps_of_isEquivariant_companion {φ : Tight X Y} {S : X ⟶ Y}
    {R : Set (BordismB.carrier S)} {a : Class S (companion φ)}
    {τ : BordismB.carrier S → BordismB.carrier S}
    {τ' : BordismB.carrier (companion φ) → BordismB.carrier (companion φ)}
    (ha : a.IsEquivariant τ τ') (hS : IsRealSet RX RY S R) (hφ : ∀ x, φ.1 x ∈ RY ↔ x ∈ RX)
    (h : ∀ x, τ x = x ↔ x ∈ R) (hτ' : IsFibrewise τ') :
    Keeps R (companionSet φ RX) a := by
  obtain ⟨p, rfl, hp⟩ := ha.exists_eq_ofDiffeo
  have hfix : ∀ x, τ' (p x) = p x ↔ x ∈ R := fun x => by
    rw [← hp]
    exact p.toDiffeomorph.injective.eq_iff.trans (h x)
  have h' : ∀ y, τ' y = y ↔ y ∈ companionSet φ RX := by
    refine fixed_of_isFibrewise (isProduct_ofDiffeoChart φ.1 φ.2) hτ' fun x => ?_
    obtain ⟨ε, hε, he⟩ := p.outCollar
    have e : p (S.outCollar (halfLineMk 0, φ.1 x)) =
        (companion φ).outCollar (halfLineMk 0, φ.1 x) :=
      he (halfLineMk 0, φ.1 x) (by
        rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl,
          halfLineCoord_mk_of_nonneg le_rfl]
        exact hε)
    exact (e ▸ hfix (S.outCollar (halfLineMk 0, φ.1 x))).trans
      ((hS.outCollar_mem _ _).trans (hφ x))
  exact keeps_ofDiffeo p fun x => by rw [← h', hfix]

end Shapes

end BordismPresentation.Model
