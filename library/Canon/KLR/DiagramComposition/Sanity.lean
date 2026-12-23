import Canon.KLR.DiagramComposition
import Canon.Lemmas.Stendhal.LiftedSL2
import Canon.RepresentationTheory.Categorification.KLR.Diagram.Sanity

/-!
# Tests for the composition of KL diagrams

The two components of `KLR.Diagram.compositions` are tested on their domains of definition, on
their values, on the laws that stacking and juxtaposition satisfy (units, associativity, the
interchange law, the far-right weight) and on the root data of `SL₃` and `SL₂`.
-/

noncomputable section

open CategoryTheory

namespace KLR.CompositionSanity

open KLRDiagramRouteModels

variable {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y)

/-- The KL diagram with far-left weight `L` made of the vertical strands `w` only. -/
def idDiagram (L : X) (w : Word I) : Diagram I X := ⟨L, w, w, 𝟙 _⟩

/-- The KL diagram with far-left weight `L` made of one generator. -/
def genDiagram (L : X) (g : Generator I) : Diagram I X := ⟨L, g.bottom, g.top, g.hom⟩

/-! ### The vertical product -/

/-- `ab` is a diagram exactly when the top sequence of `b` is the bottom sequence of `a` and
`L_a = L_b`. -/
theorem fst_isSome_iff (a b : Diagram I X) :
    ((Diagram.compositions D).1 a b).isSome ↔ b.top = a.bottom ∧ a.L = b.L :=
  UTildeSanity.vcomp_isSome_iff a b

/-- `ab` is `a` above `b`: its bottom is that of `b`, its top that of `a`, its far-left weight
the common one, and its blank diagram is `b` followed by `a`. -/
theorem fst_mk (L : X) {u v w : Word I} (x : DiagramCategory.mk v ⟶ DiagramCategory.mk w)
    (y : DiagramCategory.mk u ⟶ DiagramCategory.mk v) :
    (Diagram.compositions D).1 ⟨L, v, w, x⟩ ⟨L, u, v, y⟩ = some ⟨L, u, w, y ≫ x⟩ :=
  UTildeSanity.vcomp_mk L x y

/-- `ab = 0` when the far-left weights differ, whatever the sequences. -/
theorem fst_eq_none_of_L_ne (a b : Diagram I X) (h : a.L ≠ b.L) :
    (Diagram.compositions D).1 a b = none :=
  dif_neg fun h' => h h'.2

/-- `ab = 0` when the top sequence of `b` is not the bottom sequence of `a`. -/
theorem fst_eq_none_of_top_ne (a b : Diagram I X) (h : b.top ≠ a.bottom) :
    (Diagram.compositions D).1 a b = none :=
  dif_neg fun h' => h h'.1

/-- Vertical strands are units of the vertical product, below and above. -/
theorem fst_idDiagram (a : Diagram I X) :
    (Diagram.compositions D).1 a (idDiagram a.L a.bottom) = some a ∧
      (Diagram.compositions D).1 (idDiagram a.L a.top) a = some a :=
  ⟨UTildeSanity.vcomp_idDiagram a, UTildeSanity.idDiagram_vcomp a⟩

/-- The vertical product is associative, with `0` absorbing: `(ab)c = a(bc)`. -/
theorem fst_assoc (a b c : Diagram I X) :
    ((Diagram.compositions D).1 a b).bind (fun ab => (Diagram.compositions D).1 ab c) =
      ((Diagram.compositions D).1 b c).bind (fun bc => (Diagram.compositions D).1 a bc) := by
  obtain ⟨La, ua, va, x⟩ := a
  obtain ⟨Lb, ub, vb, y⟩ := b
  obtain ⟨Lc, uc, vc, z⟩ := c
  change (Diagram.vcomp _ _).bind (fun ab => Diagram.vcomp ab _) =
    (Diagram.vcomp _ _).bind (fun bc => Diagram.vcomp _ bc)
  by_cases h₁ : vb = ua ∧ La = Lb
  · obtain ⟨rfl, rfl⟩ := h₁
    by_cases h₂ : vc = ub ∧ La = Lc
    · obtain ⟨rfl, rfl⟩ := h₂
      rw [UTildeSanity.vcomp_mk, UTildeSanity.vcomp_mk, Option.bind_some, Option.bind_some,
        UTildeSanity.vcomp_mk, UTildeSanity.vcomp_mk, Category.assoc]
    · have e₁ : Diagram.vcomp (⟨La, ub, vb, y⟩ : Diagram I X) ⟨Lc, uc, vc, z⟩ = none :=
        dif_neg h₂
      rw [UTildeSanity.vcomp_mk, Option.bind_some, e₁, Option.bind_none]
      exact dif_neg h₂
  · have e₁ : Diagram.vcomp (⟨La, ua, va, x⟩ : Diagram I X) ⟨Lb, ub, vb, y⟩ = none :=
      dif_neg h₁
    rw [e₁, Option.bind_none]
    by_cases h₂ : vc = ub ∧ Lb = Lc
    · obtain ⟨rfl, rfl⟩ := h₂
      rw [UTildeSanity.vcomp_mk, Option.bind_some]
      exact (show Diagram.vcomp (⟨La, ua, va, x⟩ : Diagram I X) ⟨Lb, uc, vb, z ≫ y⟩ = none from
        dif_neg h₁).symm
    · have e₂ : Diagram.vcomp (⟨Lb, ub, vb, y⟩ : Diagram I X) ⟨Lc, uc, vc, z⟩ = none :=
        dif_neg h₂
      rw [e₂, Option.bind_none]

/-- The cap above the cup is a bubble, a diagram `∅ → ∅`. -/
theorem fst_cap_cup (L : X) (i : I) (s : ℤˣ) :
    (Diagram.compositions D).1 (genDiagram L (.cap i s)) (genDiagram L (.cup i s)) =
      some ⟨L, [], [], (Generator.cup i s).hom ≫ (Generator.cap i s).hom⟩ :=
  UTildeSanity.vcomp_cap_cup L i s

/-- The vertical product is not commutative: the cup above the cap is a diagram
`(i, -i) → (i, -i)`, not a bubble. -/
theorem fst_cup_cap (L : X) (i : I) (s : ℤˣ) :
    ((Diagram.compositions D).1 (genDiagram L (.cup i s)) (genDiagram L (.cap i s))).map
      (fun d => (d.bottom, d.top)) = some ([(i, s), (i, -s)], [(i, s), (i, -s)]) :=
  UTildeSanity.vcomp_cup_cap L i s

/-- Strands with the same label and opposite orientations do not match. -/
theorem fst_idDiagram_neg (L : X) (i : I) :
    (Diagram.compositions D).1 (idDiagram L [(i, 1)]) (idDiagram L [(i, -1)]) = none :=
  UTildeSanity.vcomp_idDiagram_neg L i

/-! ### The horizontal product -/

/-- `a ∘ b` is a diagram exactly when `L_a = R_b`, the far-right weight of `b` read along its
top or along its bottom. -/
theorem snd_isSome_iff (a b : Diagram I X) :
    (((Diagram.compositions D).2 a b).isSome ↔ a.L = KLPair.R D ⟨b.top, b.L⟩) ∧
      (((Diagram.compositions D).2 a b).isSome ↔ a.L = KLPair.R D ⟨b.bottom, b.L⟩) :=
  ⟨UTildeSanity.hcomp_isSome_iff D a b,
    (UTildeSanity.hcomp_isSome_iff D a b).trans (by rw [UTildeSanity.klPair_R_top])⟩

/-- `a ∘ b = 0` when `L_a ≠ R_b`. -/
theorem snd_eq_none (a b : Diagram I X) (h : a.L ≠ KLPair.R D ⟨b.bottom, b.L⟩) :
    (Diagram.compositions D).2 a b = none :=
  UTildeSanity.hcomp_eq_none D a b h

/-- `a ∘ b` has `b` on the left and `a` on the right: for two generators, the sequences of `b`
come first, and the far-left weight is `L_b`. -/
theorem snd_genDiagram (L : X) (g h : Generator I) :
    (Diagram.compositions D).2 (genDiagram (L + D.wordWeight h.bottom) g) (genDiagram L h) =
      some ⟨L, h.bottom ++ g.bottom, h.top ++ g.top, tensorHom h.hom g.hom⟩ :=
  UTildeSanity.hcomp_genDiagram D L g h

/-- The region labels of `a ∘ b` are consistent: its far-left weight is `L_b` and its far-right
weight is `R_a`. -/
theorem snd_L_R (a b d : Diagram I X) (h : (Diagram.compositions D).2 a b = some d) :
    d.L = b.L ∧ KLPair.R D ⟨d.bottom, d.L⟩ = KLPair.R D ⟨a.bottom, a.L⟩ := by
  change Diagram.hcomp D a b = some d at h
  unfold Diagram.hcomp at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  refine ⟨rfl, ?_⟩
  simp only [KLPair.R, Matrix.RootDatum.wordWeight, List.map_append, List.sum_append] at hc ⊢
  rw [hc, add_assoc]

/-- The bottom boundary of `a ∘ b` is the composite of the bottom KL pairs of `a` and `b`. -/
theorem snd_map_bottom (a b : Diagram I X) :
    ((Diagram.compositions D).2 a b).map (fun d => (⟨d.bottom, d.L⟩ : KLPair I X)) =
      KLPair.hcomp D ⟨a.bottom, a.L⟩ ⟨b.bottom, b.L⟩ :=
  UTildeSanity.hcomp_map_bottom D a b

variable {D} in
/-- Horizontal composition of 2-morphisms of `Ũ` is the horizontal product: for diagrams
`x : f ⇒ f'` and `y : g ⇒ g'` between composable 1-morphisms, `y ∘ x` is a diagram between the
composite 1-morphisms. -/
theorem snd_of_oneMorphism {μ ν ρ : X} (f f' : OneMorphism D μ ν) (g g' : OneMorphism D ν ρ)
    (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk f'.1)
    (y : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk g'.1) :
    (Diagram.compositions D).2 ⟨ν, g.1, g'.1, y⟩ ⟨μ, f.1, f'.1, x⟩ =
      some ⟨μ, (f.comp g).1, (f'.comp g').1, tensorHom x y⟩ :=
  UTildeSanity.hcomp_of_oneMorphism f f' g g' x y

/-- The interchange law: with `b`, `b'` on the left and `a`, `a'` on the right,
`(a' ∘ b')(a ∘ b) = (a'a) ∘ (b'b)`. -/
theorem interchange (L M : X) {u u' u'' v v' v'' : Word I} (hM : M = L + D.wordWeight u)
    (x : DiagramCategory.mk u ⟶ DiagramCategory.mk u')
    (x' : DiagramCategory.mk u' ⟶ DiagramCategory.mk u'')
    (y : DiagramCategory.mk v ⟶ DiagramCategory.mk v')
    (y' : DiagramCategory.mk v' ⟶ DiagramCategory.mk v'') :
    ((Diagram.compositions D).2 ⟨M, v', v'', y'⟩ ⟨L, u', u'', x'⟩).bind (fun t =>
      ((Diagram.compositions D).2 ⟨M, v, v', y⟩ ⟨L, u, u', x⟩).bind fun b =>
        (Diagram.compositions D).1 t b) =
      ((Diagram.compositions D).1 ⟨M, v', v'', y'⟩ ⟨M, v, v', y⟩).bind fun a =>
        ((Diagram.compositions D).1 ⟨L, u', u'', x'⟩ ⟨L, u, u', x⟩).bind fun b =>
          (Diagram.compositions D).2 a b := by
  have hu : D.wordWeight u = D.wordWeight u' := by
    have := UTildeSanity.klPair_R_top D ⟨L, u, u', x⟩
    simpa only [KLPair.R, add_right_inj] using this.symm
  have e₁ : (Diagram.compositions D).2 ⟨M, v', v'', y'⟩ ⟨L, u', u'', x'⟩ =
      some ⟨L, u' ++ v', u'' ++ v'', tensorHom x' y'⟩ := if_pos (hM.trans (congrArg (L + ·) hu))
  have e₂ : (Diagram.compositions D).2 ⟨M, v, v', y⟩ ⟨L, u, u', x⟩ =
      some ⟨L, u ++ v, u' ++ v', tensorHom x y⟩ := if_pos hM
  have e₃ : (Diagram.compositions D).2 ⟨M, v, v'', y ≫ y'⟩ ⟨L, u, u'', x ≫ x'⟩ =
      some ⟨L, u ++ v, u'' ++ v'', tensorHom (x ≫ x') (y ≫ y')⟩ := if_pos hM
  rw [e₁, e₂, Option.bind_some, Option.bind_some, fst_mk, fst_mk, fst_mk, Option.bind_some,
    Option.bind_some, e₃, KLR.Sanity.tensorHom_comp]

/-! ### The root datum of `SL₃` -/

/-- For `SL₃`, a dot on a strand `-1` to the right of a dot on a strand `-2` is a diagram on
`(-2, -1)` with far-left weight `0`; in the other order, with the same two diagrams, the
product is `0`: the horizontal product is not commutative. -/
theorem snd_sl₃_dot_dot :
    (Diagram.compositions sl₃).2 (genDiagram (0 + sl₃.wordWeight [(1, -1)]) (.dot (0, -1)))
        (genDiagram 0 (.dot (1, -1))) =
      some ⟨0, [(1, -1), (0, -1)], [(1, -1), (0, -1)],
        tensorHom (Generator.dot (1, -1)).hom (Generator.dot (0, -1)).hom⟩ ∧
    (Diagram.compositions sl₃).2 (genDiagram 0 (.dot (1, -1)))
        (genDiagram (0 + sl₃.wordWeight [(1, -1)]) (.dot (0, -1))) = none := by
  refine ⟨snd_genDiagram sl₃ 0 (.dot (0, -1)) (.dot (1, -1)), snd_eq_none sl₃ _ _ fun h => ?_⟩
  have h0 := congrFun h 0
  simp [genDiagram, KLPair.R, Generator.bottom, Matrix.RootDatum.wordWeight,
    Matrix.RootDatum.signedRoot, sl₃, cA₂] at h0

/-- The two products differ: two dots on a strand `-1` with far-left weight `0` stack to a
diagram, and their horizontal product is `0`, since `R = -α₁ ≠ 0`. -/
theorem fst_snd_sl₃_dot :
    ((Diagram.compositions sl₃).1 (genDiagram (0 : Fin 2 → ℤ) (.dot (0, -1)))
        (genDiagram 0 (.dot (0, -1)))).isSome ∧
      (Diagram.compositions sl₃).2 (genDiagram (0 : Fin 2 → ℤ) (.dot (0, -1)))
        (genDiagram 0 (.dot (0, -1))) = none := by
  refine ⟨(fst_isSome_iff sl₃ _ _).2 ⟨rfl, rfl⟩, snd_eq_none sl₃ _ _ fun h => ?_⟩
  have h0 := congrFun h 0
  simp [genDiagram, KLPair.R, Generator.bottom, Matrix.RootDatum.wordWeight,
    Matrix.RootDatum.signedRoot, sl₃, cA₂] at h0

/-! ### The root datum of `SL₂` -/

section SL₂

open Stendhal.LiftedSL2

/-- For `SL₂`, where `α = 2`: two dots on a strand `-1` with far-left weight `0` stack to the
strand with two dots; with far-left weights `-2` above and `0` below the vertical product is
`0`, although the sequences match. -/
theorem fst_sl₂_dot_dot :
    (Diagram.compositions rootDatum.{0, 0, 0}).1 (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1)))
        (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1))) =
      some ⟨⟨0⟩, [(PUnit.unit, -1)], [(PUnit.unit, -1)],
        (Generator.dot (PUnit.unit, -1)).hom ≫ (Generator.dot (PUnit.unit, -1)).hom⟩ ∧
    (Diagram.compositions rootDatum.{0, 0, 0}).1 (genDiagram ⟨-2⟩ (.dot (PUnit.unit, -1)))
        (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1))) = none := by
  refine ⟨fst_mk rootDatum.{0, 0, 0} ⟨0⟩ _ _,
    fst_eq_none_of_L_ne rootDatum.{0, 0, 0} _ _ fun h => ?_⟩
  have h0 := congrArg ULift.down h
  simp [genDiagram] at h0

/-- For `SL₂`: a dot on a strand `-1` with far-left weight `-2 = -α` sits to the right of a dot
on a strand `-1` with far-left weight `0`, and the product has far-left weight `0`; with
far-left weight `0` for both, as stacking asks, the horizontal product is `0`. -/
theorem snd_sl₂_dot_dot :
    (Diagram.compositions rootDatum.{0, 0, 0}).2 (genDiagram ⟨-2⟩ (.dot (PUnit.unit, -1)))
        (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1))) =
      some ⟨⟨0⟩, [(PUnit.unit, -1), (PUnit.unit, -1)], [(PUnit.unit, -1), (PUnit.unit, -1)],
        tensorHom (Generator.dot (PUnit.unit, -1)).hom (Generator.dot (PUnit.unit, -1)).hom⟩ ∧
    (Diagram.compositions rootDatum.{0, 0, 0}).2 (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1)))
        (genDiagram ⟨0⟩ (.dot (PUnit.unit, -1))) = none := by
  refine ⟨?_, snd_eq_none rootDatum.{0, 0, 0} _ _ fun h => ?_⟩
  · have h1 := snd_genDiagram rootDatum.{0, 0, 0} ⟨0⟩ (.dot (PUnit.unit, -1)) (.dot (PUnit.unit, -1))
    have h2 : (⟨0⟩ : ULift.{0} ℤ) +
        rootDatum.{0, 0, 0}.wordWeight (Generator.dot (PUnit.unit, -1)).bottom = ⟨-2⟩ := by
      apply ULift.ext
      simp [Generator.bottom, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot,
        rootDatum]
    rw [h2] at h1
    exact h1
  · have h0 := congrArg ULift.down h
    simp [genDiagram, KLPair.R, Generator.bottom, Matrix.RootDatum.wordWeight,
      Matrix.RootDatum.signedRoot, rootDatum] at h0

end SL₂

end KLR.CompositionSanity

end
