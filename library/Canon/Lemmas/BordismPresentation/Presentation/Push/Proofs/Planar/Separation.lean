/-
The twists of segments at a component in front of a state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Comparison
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PathEnds
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Regroup

/-!
# Components separated

Scanning a component in front of a state without letters adds a colour, and the twists of segments
of the ends are those of the row of the new colour and those carried by the scan from the state
behind.  On values the carried ones act behind the surface, so an automorphism given by twists of
segments at a component in front of a state is a product of twists of segments of the component and
of twists of segments of what stands behind.

## Main definitions

* `Push.componentFront`: the row of a component on the value in front of a state.

## Main results

* `Push.segments_componentPath_le`, `Push.componentState_conj`: the two parts.
* `Push.exists_component_separation`: the separation.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

section Row

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : Canon.SymmetricMonoidalBicategoryData.tensorObj a a ⟶ a}
  {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {n : ℕ}
  {μ : (c : Fin n) → Forest.Carries (Forest.pantsHead m (Forest.slots a n)) (Forest.act m n c)
    (Forest.act m n c)}
  {σ : (c d : Fin n) → Forest.Carries (Forest.shift (Forest.act m n c)) (Forest.act m n c)
    (Forest.act m n d)}
  {θ : Aut (𝟙 a)} {c : Fin n}

/-- The shortest initial segment is the loop of its letter. -/
theorem headSegment_zero (L : List PUnit.{u + 1}) (cs : NestColouring n L) :
    headSegment m i c μ σ θ L cs 0 = letterLoop (Forest.act m n c) _ θ := by
  rw [headSegment]

/-- A longer segment of a lone letter is trivial. -/
theorem headSegment_nil (cs : NestColouring n ([] : List PUnit.{u + 1})) (j : ℕ) :
    headSegment m i c μ σ θ [] cs (j + 1) = 1 := by
  rw [headSegment]

/-- The twists of segments of a row with a first letter are in a subgroup having the twists of
segments behind the letter and those of initial segments. -/
theorem segmentSubgroup_cons_le {L : List PUnit.{u + 1}} {cs : NestColouring n L}
    {H : Subgroup (Aut (cons (Forest.act m n c) (Forest.openForest m i n cs)))}
    (hb : ∀ g ∈ segmentSubgroup m i μ σ θ L cs, behindLetter (Forest.act m n c) _ g ∈ H)
    (hh : ∀ j, headSegment m i c μ σ θ L cs j ∈ H) :
    segmentSubgroup m i μ σ θ (PUnit.unit :: L) (c, cs) ≤ H := by
  rw [segmentSubgroup]
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact hb g hg
  · rintro _ ⟨j, rfl⟩
    exact hh j

end Row

/-- A segment over ends of other colours is trivial when it is over the letters. -/
theorem headSegment_endsColouring {q : ℕ} {c : Fin q} : ∀ (ps : List (Fin q × Fin q)),
    (∀ p ∈ ps, p.1 ≠ c ∧ p.2 ≠ c) → ∀ {L : List PUnit.{u + 1}} {cs : NestColouring q L},
      (∀ j, headSegment D.mul D.unit c (Forest.merge D.mul D.assoc q)
        (Forest.pass D.mul D.assoc D.braid q) D.twist L cs (j + 1) = 1) →
      ∀ j, headSegment D.mul D.unit c (Forest.merge D.mul D.assoc q)
        (Forest.pass D.mul D.assoc D.braid q) D.twist (endsList ps L) (endsColouring ps cs)
          (j + 1) = 1
  | [], _, _, _, h => h
  | p :: ps, hp, L, cs, h => by
    have step : ∀ {L : List PUnit.{u + 1}} {cs : NestColouring q L} (d : Fin q), d ≠ c →
        (∀ j, headSegment D.mul D.unit c (Forest.merge D.mul D.assoc q)
          (Forest.pass D.mul D.assoc D.braid q) D.twist L cs (j + 1) = 1) →
        ∀ j, headSegment D.mul D.unit c (Forest.merge D.mul D.assoc q)
          (Forest.pass D.mul D.assoc D.braid q) D.twist (PUnit.unit :: L) (d, cs) (j + 1) = 1 :=
      fun d hd h j => (headSegment_cons_ne hd _ _ _ j).trans
        ((congrArg _ ((congrArg _ (h j)).trans (map_one _))).trans (map_one _))
    have hc := hp p List.mem_cons_self
    exact headSegment_endsColouring ps (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      (step p.1 hc.1 (step p.2 hc.2 h))

/-- A letter moved behind the ends takes its loop behind them. -/
theorem endsInsert_letterLoop {q : ℕ} : ∀ (ps : List (Fin q × Fin q)) (x : Fin q)
    {L : List PUnit.{u + 1}} (cs : NestColouring q L),
    (endsInsert D ps x cs).pull
        (letterLoop (Forest.act D.mul q x) _ (D.twist : Aut (𝟙 D.obj))) =
      endsBehind D ps (L := PUnit.unit :: L) (x, cs)
        (letterLoop (Forest.act D.mul q x) (Forest.openForest D.mul D.unit q cs)
          (D.twist : Aut (𝟙 D.obj)))
  | [], x, L, cs => Move.pull_refl _ _
  | p :: ps, x, L, cs => by
    rw [endsInsert]
    refine (Move.pull_comp _ _ _).trans ((congrArg _ (endsInsert_letterLoop ps x
      (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs))).trans
      ((endsLift_endsBehind _ _ _).trans (congrArg _ ?_)))
    exact (Move.pull_comp _ _ _).trans ((congrArg _ (Move.pull_exchange_first _ _)).trans
      ((Move.pull_lift _ _).trans (congrArg _ (Move.pull_exchange_first _ _))))

/-- The move which changes nothing does so behind ends. -/
theorem agrees_endsLift_refl {q : ℕ} : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    {cs : NestColouring q L}
    {ν : Move (Forest.openForest D.mul D.unit q cs) (Forest.openForest D.mul D.unit q cs)},
    Move.Agrees ν (Move.refl _) → (endsLift D ps ν).pull = (Move.refl _).pull
  | [], _, _, _, h => h.pull_eq
  | p :: ps, L, cs, ν, h =>
    agrees_endsLift_refl ps (L := PUnit.unit :: PUnit.unit :: L) (cs := (p.1, p.2, cs))
      (ν := ν.lift.lift) <| by
        obtain ⟨θ₁, h₁⟩ := h.lift (p := Forest.act D.mul q p.2)
        obtain ⟨θ₂, h₂⟩ := Move.agrees_lift_refl (p := Forest.act D.mul q p.2)
          (Forest.openForest D.mul D.unit q cs)
        have k : Move.Agrees (ν.lift (p := Forest.act D.mul q p.2)) (Move.refl _) :=
          ⟨θ₁ ≪≫ θ₂, by rw [h₁, h₂]; ext; simp⟩
        obtain ⟨θ₃, h₃⟩ := k.lift (p := Forest.act D.mul q p.1)
        obtain ⟨θ₄, h₄⟩ := Move.agrees_lift_refl (p := Forest.act D.mul q p.1)
          (cons (Forest.act D.mul q p.2) (Forest.openForest D.mul D.unit q cs))
        exact ⟨θ₃ ≪≫ θ₄, by rw [h₃, h₄]; ext; simp⟩

variable (hl : HasLayerLaws.{w, v, u₁, u} D) (h : D.RigidityLaw)

include hl in
/-- A cap in front of a state splits the twists of segments. -/
theorem segments_cap_le (q : ℕ) (ps : List (Fin q × Fin q)) :
    segments D (endsColouring (olderPairs ps) (newestLetter.{u} q)) ≤
      frontSegments D ps 0 [letter] ⊔
        (segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)).map
          (scanEnds D (.of (.cap [])) ⟨q, PUnit.unit, ps⟩) := by
  have hne : ∀ p ∈ olderPairs ps, p.1 ≠ (0 : Fin (q + 1)) ∧ p.2 ≠ 0 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
    exact ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩
  have hon := isOnto_endsInsert (hl.colours (q + 1)) (olderPairs ps) 0 hne
    (L := ([] : List PUnit.{u + 1})) PUnit.unit
  refine hon.1.trans ?_
  refine Subgroup.map_le_iff_le_comap.2 (segmentSubgroup_cons_le (fun g hg => ?_) fun j => ?_)
  · obtain ⟨y, hy, rfl⟩ := segments_endsMapped_le (hl.add q) (Fin.succ_injective q) ps
      (L := ([] : List PUnit.{u + 1})) PUnit.unit hg
    refine Subgroup.mem_sup_right ⟨y, hy, ?_⟩
    have e := agrees_endsLift_refl (D := D) (olderPairs ps) (L := [letter.{u}])
      (cs := newestLetter q) (ν := Move.refl _) ⟨Iso.refl _, by ext; simp⟩
    exact (congrFun (congrArg DFunLike.coe e) _).trans (Move.pull_refl _ _)
  · rcases j with _ | j
    · refine Subgroup.mem_sup_left ⟨_, letterLoop_mem PUnit.unit [] PUnit.unit, ?_⟩
      exact (endsInsert_letterLoop (olderPairs ps) 0 (L := ([] : List PUnit.{u + 1}))
        PUnit.unit).symm.trans
        (congrArg _ (headSegment_zero _ _).symm)
    · refine Subgroup.mem_comap.2 ?_
      rw [headSegment_endsColouring (olderPairs ps) hne (fun _ => headSegment_nil _ _) j, map_one]
      exact one_mem _

/-- Three scans in front of a path commute with the change to an equal state. -/
theorem scanPathEnds_three {L₀ L₁ L₂ L₃ : List PUnit.{u + 1}}
    (fa : Layer RibbonLayer L₀ L₁) (fb : Layer RibbonLayer L₁ L₂) (fc : Layer RibbonLayer L₂ L₃)
    {L₄ : List PUnit.{u + 1}} {r : Layers RibbonLayer L₃ L₄} {P : Layers RibbonLayer L₀ L₄}
    (hP : P = .cons fa (.cons fb (.cons fc r))) (t : State L₄) {s : State L₃}
    (e : scanPath r t = s) {s' : State L₀} (e' : scanPath P t = s')
    (e'' : scanState fa (scanState fb (scanState fc s)) = s') (y : EndsAut D t) :
    castEnds D e' (scanPathEnds D P t y) =
      castEnds D e'' (scanEnds D fa (scanState fb (scanState fc s))
        (scanEnds D fb (scanState fc s) (scanEnds D fc s (castEnds D e (scanPathEnds D r t y))))) :=
  by
  subst hP
  subst e
  subst e''
  rfl

/-- One more torus is three layers in front. -/
theorem handlesPath_succ_cap (h : D.RigidityLaw) (g : ℕ) :
    (handlesPath.{w, v, u₁, u} D h (g + 1)).append (.cons (.of (.cap [])) (.nil _)) =
      .cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter]))
        (.cons (.of (.pants []))
          ((handlesPath.{w, v, u₁, u} D h g).append (.cons (.of (.cap [])) (.nil _))))) :=
  rfl

/-- The state of a row of handles after a cap in front of a state without letters. -/
theorem scanPath_handles_cap (q : ℕ) (ps : List (Fin q × Fin q)) (g : ℕ) :
    scanPath ((handlesPath.{w, v, u₁, u} D h g).append (.cons (.of (.cap [])) (.nil _)))
        (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
      ⟨q + 1, newestLetter q, loops q g ++ olderPairs ps⟩ :=
  (scanPath_append _ _ _).trans (scanPath_handles D h q g _)

include hl in
/-- A row of handles after a cap splits the twists of segments. -/
theorem segments_handles_le (q : ℕ) (ps : List (Fin q × Fin q)) : ∀ (g : ℕ),
    segments D (endsColouring (loops q g ++ olderPairs ps) (newestLetter.{u} q)) ≤
      frontSegments D ps g [letter] ⊔
        (segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)).map
          ((castEnds D (scanPath_handles_cap h q ps g)).comp
            (scanPathEnds D
              ((handlesPath.{w, v, u₁, u} D h g).append (.cons (.of (.cap [])) (.nil _)))
              ⟨q, PUnit.unit, ps⟩))
  | 0 => segments_cap_le hl q ps
  | g + 1 => by
    let K := fun (f : List PUnit.{u + 1}) => constNest (0 : Fin (q + 1)) f
    let rest := loops q g ++ olderPairs ps
    let fc : Layer RibbonLayer [letter.{u}, letter] [letter] := .of (.pants [])
    let fb : Layer RibbonLayer [letter.{u}, letter, letter] [letter, letter] :=
      .of (.pants [letter])
    let fa : Layer RibbonLayer [letter.{u}] [letter, letter, letter] :=
      .cons letter (.of (.pair []))
    have h₁ := segments_step (hl.colours (q + 1)) ps g (L := [letter, letter]) (L' := [letter])
      (ν := scanMove D fc (K [letter])) (isStable_scanMove hl fc (K [letter]))
      (segments_handles_le q ps g)
    have h₂ := segments_step (hl.colours (q + 1)) ps g (L := [letter, letter, letter])
      (L' := [letter, letter])
      (ν := scanMove D fb (K [letter, letter])) (isStable_scanMove hl fb (K [letter, letter])) h₁
    have h₃ := segments_step (hl.colours (q + 1)) ps g (L := [letter, letter, letter])
      (L' := [letter, letter, letter])
      (ν := scanMove D fa (K [letter, letter, letter]))
      (isStable_scanMove hl fa (K [letter, letter, letter])) h₂
    refine h₃.trans (sup_le le_sup_left (le_trans ?_ le_sup_right))
    rintro _ ⟨_, ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    exact scanPathEnds_three fa fb fc (handlesPath_succ_cap h g) ⟨q, PUnit.unit, ps⟩
      (scanPath_handles_cap h q ps g) (scanPath_handles_cap h q ps (g + 1)) rfl y

include hl in
/-- **A component in front of a state splits the twists of segments.** -/
theorem segments_componentPath_le (g q : ℕ) (ps : List (Fin q × Fin q)) :
    segments D (endsColouring (loops q g ++ olderPairs ps) (L := ([] : List PUnit.{u + 1}))
        PUnit.unit) ≤
      frontSegments D ps g [] ⊔
        (segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)).map
          ((castEnds D (scanPath_closedComponent D h g ⟨q, PUnit.unit, ps⟩)).comp
            (scanPathEnds D (componentPath.{w, v, u₁, u} h g) ⟨q, PUnit.unit, ps⟩)) := by
  let fd : Layer RibbonLayer ([] : List PUnit.{u + 1}) [letter] := .of (.cup [])
  have h₁ := segments_step (hl.colours (q + 1)) ps g (L := []) (L' := [letter])
    (ν := scanMove D fd (constNest (0 : Fin (q + 1)) [letter]))
    (isStable_scanMove hl fd (constNest (0 : Fin (q + 1)) [letter]))
    (segments_handles_le hl h q ps g)
  refine h₁.trans (sup_le le_sup_left (le_trans ?_ le_sup_right))
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy, (scanEnds_castEnds fd (scanPath_handles_cap h q ps g) _).symm⟩

/-- The row of a component on the value in front of a state. -/
def componentFront (q g : ℕ) (ps : List (Fin q × Fin q)) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1}))) →*
      Aut (surface D g ≫ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D) :=
  (carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)).comp
    ((endsHom D (loops q g ++ olderPairs ps) (L := ([] : List PUnit.{u + 1})) PUnit.unit).comp
      ((regroup D ps g []).comp (endsBehind D (olderPairs ps) _)))

variable (he : HasEndsLaws.{w, v, u₁, u} D)

include he in
/-- What the scan of a closed path carries acts behind the value of the path. -/
theorem conj_scanPathEnds {p : Layers RibbonLayer ([] : List PUnit.{u + 1}) []} {t s : State.{u} []}
    (e : scanPath p t = s) {S A : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
    (j : A ≅ pathValue D p) (C : s.value D ≅ S ≫ t.value D) (eA : A = S)
    (hC : j.hom ▷ t.value D ≫ (pathCell D p t).hom ≫
      eqToHom (congrArg (fun z => State.value D z) e) ≫ C.hom = eqToHom eA ▷ t.value D)
    (y : EndsAut D t) :
    C.inv ≫ (endsHom D s.pairs s.colouring (castEnds D e (scanPathEnds D p t y))).hom ≫ C.hom =
      S ◁ (endsHom D t.pairs t.colouring y).hom := by
  subst e
  subst eA
  rw [castEnds_rfl, endsHom_scanPathEnds he]
  simp only [eqToHom_refl, Category.id_comp, id_whiskerRight] at hC
  have h₁ : (pathCell D p t).hom ≫ C.hom = j.inv ▷ t.value D := by
    rw [← cancel_epi (j.hom ▷ t.value D), hC, hom_inv_whiskerRight]
  have h₂ : C.inv ≫ (pathCell D p t).inv = j.hom ▷ t.value D :=
    congrArg Iso.inv (show pathCell D p t ≪≫ C = (whiskerRightIso j (t.value D)).symm from
      Iso.ext h₁)
  simp only [Category.assoc]
  rw [reassoc_of% h₂, h₁, ← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]

include he in
/-- **What the scan of a component carries acts behind its surface.** -/
theorem componentState_conj (g q : ℕ) (ps : List (Fin q × Fin q))
    (y : EndsAut D (⟨q, PUnit.unit, ps⟩ : State.{u} [])) :
    carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)
        (endsHom D (loops q g ++ olderPairs ps) (L := ([] : List PUnit.{u + 1})) PUnit.unit
          (castEnds D (scanPath_closedComponent D h g ⟨q, PUnit.unit, ps⟩)
            (scanPathEnds D (componentPath.{w, v, u₁, u} h g) ⟨q, PUnit.unit, ps⟩ y))) =
      beforeHom (surface D g) _ (endsHom D ps (L := ([] : List PUnit.{u + 1})) PUnit.unit y) :=
  Iso.ext (conj_scanPathEnds he (scanPath_closedComponent D h g ⟨q, PUnit.unit, ps⟩)
    (closedPathIso h (closedComponentSentence g)) (componentState D h g ⟨q, PUnit.unit, ps⟩)
    (sentence_closedComponent.{w, v, u₁, u} D g) (componentState_scan h g ⟨q, PUnit.unit, ps⟩) y)

include hl he in
/-- **Twists of segments at a component in front of a state separate.** -/
theorem exists_component_separation (g q : ℕ) (ps : List (Fin q × Fin q))
    {x : EndsAut D (⟨q + 1, PUnit.unit, loops q g ++ olderPairs ps⟩ : State.{u} [])}
    (hx : x ∈ segments D (endsColouring (loops q g ++ olderPairs ps)
      (L := ([] : List PUnit.{u + 1})) PUnit.unit)) :
    carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)
        (endsHom D (loops q g ++ olderPairs ps) (L := ([] : List PUnit.{u + 1})) PUnit.unit x) ∈
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g []))).map
          (componentFront h q g ps) ⊔
        (segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)).map
          ((beforeHom (surface D g) _).comp
            (endsHom D ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)) := by
  have hx' := segments_componentPath_le hl h g q ps hx
  let φ := (carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)).comp
    (endsHom D (loops q g ++ olderPairs ps) (L := ([] : List PUnit.{u + 1})) PUnit.unit)
  refine (show _ ≤ Subgroup.comap φ
    ((segments D (constNest (0 : Fin (q + 1)) (newestEnds q g []))).map
        (componentFront h q g ps) ⊔
      (segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)).map
        ((beforeHom (surface D g) _).comp
          (endsHom D ps (L := ([] : List PUnit.{u + 1})) PUnit.unit)))
    from sup_le ?_ ?_) hx'
  · rintro _ ⟨y, hy, rfl⟩
    exact Subgroup.mem_sup_left ⟨y, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Subgroup.mem_sup_right ⟨y, hy, (componentState_conj h he g q ps y).symm⟩

end BordismPresentation.Push
