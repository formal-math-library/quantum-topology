/-
A loop at a pair of a component as a twist at a torus of its surface.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleTwists

/-!
# Loops at the pairs of a component

The path of a torus scans to one pair of the colour of its circle.  So an automorphism of that
pair which is the scan of a twist of the torus is, at the pair with `n` pairs of the component
before it, the twist of the torus `n + 1` on the surface of the component.

## Main definitions

* `Push.runAt`, `Push.loopsAt`: an automorphism of the pair of the newest colour at a place of
  the loops, with and without further pairs behind them.
* `Push.handlesCellAt`: a cell of the path of a torus at a place of the path of a row of handles.

## Main results

* `Push.componentState_runAt`: loops at pairs are twists at tori.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open Canon.SymmetricMonoidalComputad (LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

/-! ### Carrying along composed and whiskered isomorphisms -/

section Carry

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- Carrying along a composite carries twice. -/
theorem carryHom_trans {f g k : a ⟶ b} (i : f ≅ g) (j : g ≅ k) (x : Aut f) :
    carryHom (i ≪≫ j) x = carryHom j (carryHom i x) :=
  Iso.ext (by simp)

/-- Carrying there and back. -/
theorem carryHom_symm_carryHom {f g : a ⟶ b} (i : f ≅ g) (x : Aut f) :
    carryHom i.symm (carryHom i x) = x :=
  Iso.ext (by simp)

/-- Carrying behind a 1-cell. -/
theorem carryHom_whiskerLeft_beforeHom (f : a ⟶ b) {g g' : b ⟶ c} (i : g ≅ g') (x : Aut g) :
    carryHom (whiskerLeftIso f i) (beforeHom f g x) = beforeHom f g' (carryHom i x) :=
  Iso.ext (by simp)

/-- Carrying in front of a 1-cell. -/
theorem carryHom_whiskerRight_afterHom {f f' : a ⟶ b} (i : f ≅ f') (g : b ⟶ c) (x : Aut f) :
    carryHom (whiskerRightIso i g) (afterHom f g x) = afterHom f' g (carryHom i x) :=
  Iso.ext (by simp [comp_whiskerRight])

/-- An isomorphism in front passes what is behind. -/
theorem carryHom_whiskerRight_beforeHom {f f' : a ⟶ b} (i : f ≅ f') (g : b ⟶ c) (x : Aut g) :
    carryHom (whiskerRightIso i g) (beforeHom f g x) = beforeHom f' g x :=
  Iso.ext (by simp [← whisker_exchange_assoc])

/-- An isomorphism behind passes what is in front. -/
theorem carryHom_whiskerLeft_afterHom (f : a ⟶ b) {g g' : b ⟶ c} (i : g ≅ g') (x : Aut f) :
    carryHom (whiskerLeftIso f i) (afterHom f g x) = afterHom f g' x :=
  Iso.ext (by simp [whisker_exchange_assoc])

/-- The associator on the first of three. -/
theorem carryHom_assoc_first (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut f) :
    carryHom (α_ f g k) (afterHom (f ≫ g) k (afterHom f g x)) = afterHom f (g ≫ k) x :=
  Iso.ext (by simp)

/-- The associator on the middle of three. -/
theorem carryHom_assoc_middle (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut g) :
    carryHom (α_ f g k) (afterHom (f ≫ g) k (beforeHom f g x)) =
      beforeHom f (g ≫ k) (afterHom g k x) :=
  Iso.ext (by simp)

/-- The associator on the last of three. -/
theorem carryHom_assoc_last (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut k) :
    carryHom (α_ f g k) (beforeHom (f ≫ g) k x) = beforeHom f (g ≫ k) (beforeHom g k x) :=
  Iso.ext (by simp)

/-- The inverse associator on the first of three. -/
theorem carryHom_assoc_symm_first (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut f) :
    carryHom (α_ f g k).symm (afterHom f (g ≫ k) x) = afterHom (f ≫ g) k (afterHom f g x) :=
  Iso.ext (by simp)

/-- The inverse associator on the middle of three. -/
theorem carryHom_assoc_symm_middle (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut g) :
    carryHom (α_ f g k).symm (beforeHom f (g ≫ k) (afterHom g k x)) =
      afterHom (f ≫ g) k (beforeHom f g x) :=
  Iso.ext (by simp)

/-- The inverse associator on the last of three. -/
theorem carryHom_assoc_symm_last (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x : Aut k) :
    carryHom (α_ f g k).symm (beforeHom f (g ≫ k) (beforeHom g k x)) = beforeHom (f ≫ g) k x :=
  Iso.ext (by simp)

/-- A scan in two steps carries what is at the first. -/
theorem carryHom_step_first {P : a ⟶ a} {H : a ⟶ b} {O : b ⟶ c} {W : a ⟶ b} {O' : a ⟶ c}
    {A : c ⟶ c} {R : c ⟶ c} (E : W ≅ P ≫ H) (hs : H ≫ O ≅ O' ≫ R) (ts : P ≫ O' ≅ O' ≫ A)
    {z : Aut P} {y : Aut A} (hy : carryHom ts (afterHom P O' z) = beforeHom O' A y) :
    carryHom (whiskerRightIso E O ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P hs ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ts R ≪≫ α_ _ _ _) (afterHom W O (carryHom E.symm (afterHom P H z))) =
      beforeHom O' (A ≫ R) (afterHom A R y) := by
  have e : carryHom E (carryHom E.symm (afterHom P H z)) = afterHom P H z :=
    carryHom_symm_carryHom E.symm _
  rw [carryHom_trans, carryHom_whiskerRight_afterHom, e, carryHom_trans, carryHom_assoc_first,
    carryHom_trans, carryHom_whiskerLeft_afterHom, carryHom_trans, carryHom_assoc_symm_first,
    carryHom_trans, carryHom_whiskerRight_afterHom, hy, carryHom_assoc_middle]

/-- A scan in two steps carries what is at the second. -/
theorem carryHom_step_later {P : a ⟶ a} {H : a ⟶ b} {O : b ⟶ c} {W : a ⟶ b} {O' : a ⟶ c}
    {A : c ⟶ c} {R : c ⟶ c} (E : W ≅ P ≫ H) (hs : H ≫ O ≅ O' ≫ R) (ts : P ≫ O' ≅ O' ≫ A)
    {z : Aut H} {y : Aut R} (hy : carryHom hs (afterHom H O z) = beforeHom O' R y) :
    carryHom (whiskerRightIso E O ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P hs ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ts R ≪≫ α_ _ _ _) (afterHom W O (carryHom E.symm (beforeHom P H z))) =
      beforeHom O' (A ≫ R) (beforeHom A R y) := by
  have e : carryHom E (carryHom E.symm (beforeHom P H z)) = beforeHom P H z :=
    carryHom_symm_carryHom E.symm _
  rw [carryHom_trans, carryHom_whiskerRight_afterHom, e, carryHom_trans, carryHom_assoc_middle,
    carryHom_trans, carryHom_whiskerLeft_beforeHom, hy, carryHom_trans, carryHom_assoc_symm_last,
    carryHom_trans, carryHom_whiskerRight_beforeHom, carryHom_assoc_last]

/-- A conjugated cell along an equality. -/
theorem carryHom_eqToIso_trans {S A P : a ⟶ b} (eA : A = S) (j : A ≅ P) {x : Aut S} {m : Aut P}
    (e : eqToHom eA ≫ x.hom ≫ eqToHom eA.symm ≫ j.hom = j.hom ≫ m.hom) :
    carryHom (eqToIso eA.symm ≪≫ j) x = m := by
  subst eA
  refine Iso.ext ?_
  simp only [eqToHom_refl, Category.id_comp] at e
  simp [e]

/-- A cell in the middle of three layers. -/
theorem carryHom_layers {U : a ⟶ b} {H : b ⟶ b} {C : b ⟶ a} {S : a ⟶ a} {W : b ⟶ a}
    (j : S ≅ U ≫ W) (E : W ≅ H ≫ C ≫ 𝟙 a) {x : Aut S} {m : Aut H}
    (e : carryHom j x = beforeHom U W (carryHom E.symm (afterHom H (C ≫ 𝟙 a) m))) :
    carryHom (j ≪≫ (whiskerLeftIso U (λ_ W).symm ≪≫ (α_ U (𝟙 b) W).symm) ≪≫
        whiskerRightIso (ρ_ U) W ≪≫ whiskerLeftIso U (E ≪≫ whiskerLeftIso H (ρ_ C))) x =
      beforeHom U (H ≫ C) (afterHom H C m) := by
  have t : (whiskerLeftIso U (λ_ W).symm ≪≫ (α_ U (𝟙 b) W).symm) ≪≫ whiskerRightIso (ρ_ U) W =
      Iso.refl _ := Iso.ext (by simp)
  rw [← Iso.trans_assoc _ (whiskerRightIso _ _), t, Iso.refl_trans, carryHom_trans, e,
    carryHom_whiskerLeft_beforeHom, carryHom_trans,
    show carryHom E (carryHom E.symm (afterHom H (C ≫ 𝟙 a) m)) = afterHom H (C ≫ 𝟙 a) m from
      carryHom_symm_carryHom E.symm _, carryHom_whiskerLeft_afterHom]

/-- A cell of the middle of a scanned component. -/
theorem carryHom_scan {S : a ⟶ a} {U : a ⟶ b} {H : b ⟶ b} {C : b ⟶ a} {V : a ⟶ c} {O : b ⟶ d}
    {X : d ⟶ c} {R : d ⟶ d} {U' : a ⟶ c} {Q : c ⟶ d}
    (cp : S ≅ U ≫ H ≫ C) (cc : C ≫ V ≅ O ≫ X) (hs : H ≫ O ≅ O ≫ R) (uc : U ≫ O ≅ U' ≫ Q)
    {x : Aut S} {m : Aut H} {y : Aut R}
    (e : carryHom cp x = beforeHom U (H ≫ C) (afterHom H C m))
    (hy : carryHom hs (afterHom H O m) = beforeHom O R y) :
    carryHom (whiskerRightIso cp V ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso U (α_ _ _ _ ≪≫ whiskerLeftIso H cc ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso hs X ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso uc _ ≪≫ α_ _ _ _).symm
        (beforeHom U' _ (beforeHom Q _ (afterHom R X y))) = afterHom S V x := by
  refine (congrArg _ (Eq.symm ?_)).trans (carryHom_symm_carryHom _ _)
  simp only [carryHom_trans]
  rw [carryHom_whiskerRight_afterHom, e, carryHom_assoc_middle, carryHom_whiskerLeft_beforeHom]
  simp only [carryHom_trans]
  rw [carryHom_assoc_first, carryHom_whiskerLeft_afterHom, carryHom_assoc_symm_first,
    carryHom_whiskerRight_afterHom, hy, carryHom_assoc_middle, carryHom_assoc_symm_last,
    carryHom_whiskerRight_beforeHom, carryHom_assoc_last]

/-- A cell at the first pairs of a state is one of its first component. -/
theorem carryHom_front {A : a ⟶ c} {C : c ⟶ d} {P L P' : d ⟶ d} {X : d ⟶ c} {E : c ⟶ a}
    {R : c ⟶ c} {S : a ⟶ a} (pa : P ≅ L ≫ P') (cp : P' ≫ X ≅ X ≫ R)
    (cs : A ≫ C ≫ L ≫ X ≅ S ≫ A) {x : Aut P} {y : Aut L} {z : Aut S}
    (hx : carryHom pa x = afterHom L P' y)
    (hy : carryHom cs (beforeHom A _ (beforeHom C _ (afterHom L X y))) = afterHom S A z) :
    carryHom (α_ _ _ _ ≪≫
        whiskerLeftIso A
          (whiskerLeftIso C (whiskerRightIso pa _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso L ((α_ _ _ _).symm ≪≫ whiskerRightIso cp _ ≪≫ α_ _ _ _) ≪≫
              (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso cs _ ≪≫ α_ _ _ _)
        (beforeHom (A ≫ C) _ (afterHom P (X ≫ E) x)) = afterHom S (A ≫ R ≫ E) z := by
  simp only [carryHom_trans]
  rw [carryHom_assoc_last, carryHom_whiskerLeft_beforeHom]
  simp only [carryHom_trans]
  rw [carryHom_whiskerLeft_beforeHom]
  simp only [carryHom_trans]
  rw [carryHom_whiskerRight_afterHom, hx, carryHom_assoc_first, carryHom_whiskerLeft_afterHom,
    carryHom_assoc_symm_first, carryHom_assoc_symm_middle, carryHom_assoc_symm_middle,
    carryHom_whiskerRight_afterHom, hy, carryHom_assoc_first]

end Carry

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The pair of the newest colour. -/
abbrev newestPair (q : ℕ) : Forest.slots D.obj (q + 1) ⟶ Forest.slots D.obj (q + 1) :=
  Forest.pairAct D.mul (D.unit ≫ D.comul) 0 0

variable (D) in
/-- An automorphism of the pair of the newest colour at the pair with `n` loops before it; trivial
past them. -/
def runAt (q : ℕ) : (g : ℕ) → ℕ → (rest : List (Fin (q + 1) × Fin (q + 1))) →
    (Aut (newestPair (D := D) q) →* Aut (pairsRun D (loops q g ++ rest)))
  | 0, _, _ => 1
  | g + 1, 0, rest => afterHom (newestPair (D := D) q) (pairsRun D (loops q g ++ rest))
  | g + 1, n + 1, rest =>
    (beforeHom (newestPair (D := D) q) (pairsRun D (loops q g ++ rest))).comp (runAt q g n rest)

variable (D) in
/-- An automorphism of the pair of the newest colour among the loops alone. -/
def loopsAt (q : ℕ) : (g : ℕ) → ℕ →
    (Aut (newestPair (D := D) q) →* Aut (pairsRun D (loops q g)))
  | 0, _ => 1
  | g + 1, 0 => afterHom (newestPair (D := D) q) (pairsRun D (loops q g))
  | g + 1, n + 1 =>
    (beforeHom (newestPair (D := D) q) (pairsRun D (loops q g))).comp (loopsAt q g n)

/-- Splitting the list of pairs keeps a place among the loops. -/
theorem carryHom_pairsRunAppend (q : ℕ) (rest : List (Fin (q + 1) × Fin (q + 1)))
    (y : Aut (newestPair (D := D) q)) : ∀ g n : ℕ,
    carryHom (pairsRunAppend D (loops q g) rest) (runAt D q g n rest y) =
      afterHom _ (pairsRun D rest) (loopsAt D q g n y)
  | 0, _ => by simp [runAt, loopsAt]
  | g + 1, 0 =>
    (carryHom_trans (whiskerLeftIso _ (pairsRunAppend D (loops q g) rest)) (α_ _ _ _).symm _).trans
      ((congrArg _ (carryHom_whiskerLeft_afterHom _ _ _)).trans (carryHom_assoc_symm_first _ _ _ _))
  | g + 1, n + 1 =>
    (carryHom_trans (whiskerLeftIso _ (pairsRunAppend D (loops q g) rest)) (α_ _ _ _).symm _).trans
      ((congrArg _ ((carryHom_whiskerLeft_beforeHom _ _ _).trans
        (congrArg _ (carryHom_pairsRunAppend q rest y g n)))).trans
          (carryHom_assoc_symm_middle _ _ _ _))

variable (h : D.RigidityLaw)

/-- A cell of the path of a torus at the torus with `n` tori before it in the path of a row of
handles; trivial past them. -/
def handlesCellAt : (g : ℕ) → ℕ →
    (Aut (pathValue D (torusPath.{w, v, u₁, u} D h)) →*
      Aut (pathValue D (handlesPath.{w, v, u₁, u} D h g)))
  | 0, _ => 1
  | g + 1, 0 =>
    (carryHom (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (torusPath D h) (handlesPath D h g)).symm).comp (afterHom _ _)
  | g + 1, n + 1 =>
    (carryHom (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (torusPath D h) (handlesPath D h g)).symm).comp
      ((beforeHom _ _).comp (handlesCellAt g n))

variable {h}

/-- The scan of a row of handles carries a cell at a torus to the pair at that place. -/
theorem carryHom_handlesScan {q : ℕ} {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    {y : Aut (newestPair (D := D) q)}
    (hy : carryHom (torusScan D h q) (afterHom _ _ z) = beforeHom _ _ y) :
    ∀ g n : ℕ, carryHom (handlesScan D h q g) (afterHom _ _ (handlesCellAt h g n z)) =
      beforeHom _ (pairsRun D (loops q g)) (loopsAt D q g n y)
  | 0, _ => by simp [handlesCellAt, loopsAt]
  | g + 1, 0 => carryHom_step_first _ _ _ hy
  | g + 1, n + 1 => carryHom_step_later _ _ _ (carryHom_handlesScan hy g n)

/-- A cell matching a twist of the torus matches it at any place of a row. -/
theorem matchesRow_handlesCellAt {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    {b : Aut (torus D)}
    (hb : (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom) :
    ∀ g n : ℕ, n < g →
      MatchesRow.{w, v, u₁, u} h g (handlesCellAt h g n z).hom (torusAt D g (n + 1) b)
  | g + 1, 0, _ => by
    let T := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ)
    let S := toLayered.{u} (handles g)
    refine ⟨b.hom ▷ layeredValue D S, heq_whiskerRight_congr _ (layeredValue_handles g), ?_⟩
    have h₁ := hb.hcomp (LayerReading.Matches.refl (R := ribbonReading D h) S [])
    refine matches_congr h h₁ ?_ ?_
    · exact whiskerRight_comp_id _ _
    · exact congrArg (fun w => _ ≫ w ≫ _) (whiskerRight_comp_id _ _)
  | g + 1, n + 1, hn => by
    obtain ⟨η, hη, hm⟩ := matchesRow_handlesCellAt hb g n (by omega)
    let T := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ)
    refine ⟨layeredValue D T ◁ η, heq_whiskerLeft (torus D) (layeredValue_handles g) hη, ?_⟩
    have h₁ := (LayerReading.Matches.refl (R := ribbonReading D h) T []).hcomp hm
    refine matches_congr h h₁ ?_ ?_
    · exact id_whiskerRight_comp _ _
    · exact congrArg (fun w => _ ≫ w ≫ _) (id_whiskerRight_comp _ _)

/-- A matched cell of the row on the layers of the component. -/
theorem carryHom_componentPathIso {g : ℕ} {m : Aut (pathValue D (handlesPath.{w, v, u₁, u} D h g))}
    {a : Aut (tower D g)} (ha : MatchesRow h g m.hom a) :
    carryHom (componentPathIso.{w, v, u₁, u} D h g) (surfaceHom D g a) =
      beforeHom _ _ (afterHom _ (layerValue D (.cap ([] : List PUnit.{u + 1}))) m) := by
  exact carryHom_layers _
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (handlesPath D h g) (.cons (.of (.cap [])) (.nil _)))
    (carryHom_eqToIso_trans (sentence_closedComponent.{w, v, u₁, u} D g) _ (ha.closed h))

/-- The scan of a component, of its path. -/
theorem carryHom_componentScan {q g n : ℕ}
    {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    {y : Aut (newestPair (D := D) q)} {b : Aut (torus D)}
    (hy : carryHom (torusScan D h q) (afterHom _ _ z) = beforeHom _ _ y)
    (hb : (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom) (hn : n < g) :
    carryHom (componentScan.{w, v, u₁, u} D h q g)
        (beforeHom (Forest.addAll D.unit q) _ (beforeHom (Forest.cupHead D.unit _) _
          (afterHom _ (Forest.capHead D.counit (Forest.slots D.obj q)) (loopsAt D q g n y)))) =
      afterHom (surface D g) _ (surfaceHom D g (torusAt D g (n + 1) b)) := by
  exact carryHom_scan (componentPathIso D h g) _ (handlesScan D h q g) _
    (carryHom_componentPathIso (matchesRow_handlesCellAt hb g n hn))
    (carryHom_handlesScan hy g n)

variable (h) in
/-- **A loop at a pair of a component is a twist at a torus of its surface.** -/
theorem componentState_runAt (g : ℕ) (t : State.{u} []) {n : ℕ} (hn : n < g)
    {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    {y : Aut (newestPair (D := D) t.count)} {b : Aut (torus D)}
    (hy : carryHom (torusScan D h t.count) (afterHom _ _ z) = beforeHom _ _ y)
    (hb : (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom) :
    carryHom (componentState D h g t)
        (beforeHom
          (Forest.openForest D.mul D.unit (t.count + 1) (L := ([] : List PUnit.{u + 1})) PUnit.unit)
          _ (afterHom _ (Forest.dropAll D.counit (t.count + 1))
            (runAt D t.count g n (t.pairs.map fun x => (x.1.succ, x.2.succ)) y))) =
      afterHom (surface D g) (t.value D) (surfaceHom D g (torusAt D g (n + 1) b)) := by
  obtain ⟨q, ⟨⟩, ps⟩ := t
  exact carryHom_front (pairsRunAppend D (loops q g) _) (capPairs D ps).symm
    (componentScan D h q g) (carryHom_pairsRunAppend q _ y g n)
    (carryHom_componentScan hy hb hn)

end BordismPresentation.Push
