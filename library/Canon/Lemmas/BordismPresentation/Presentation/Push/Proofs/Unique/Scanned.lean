/-
Maps with one function push alike up to planar loops.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Unique.Capped
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Unique.Forward

/-!
# Uniqueness of forward composites

Two good maps with one function agree at a state when their pushes there differ by a planar loop.
They agree at distinct colours without pairs, agreeing is kept by scans of layers which keep the
colours or add a pair, and these lead from there to every state.  So forward composites with one
function differ by planar loops.

## Main definitions

* `Push.Agree`: two maps with one function push alike up to a planar loop.
* `Push.Reach`: colourings reached by scans of layers which keep the slots.

## Main results

* `Push.reach_distinct`: every colouring is reached from that of distinct colours.
* `Push.Forward.exists_planar`: forward composites with one function differ by a planar loop.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- Colourings reached by scans of layers which keep the slots. -/
inductive Reach {q : ℕ} : ∀ {L L' : List PUnit.{u + 1}},
    NestColouring q L' → NestColouring q L → Prop
  /-- Itself. -/
  | refl {L : List PUnit.{u + 1}} (c : NestColouring q L) : Reach c c
  /-- A further scan. -/
  | scan {L L' L'' : List PUnit.{u + 1}} {c₀ : NestColouring q L''} {c : NestColouring q L'}
      (f : Layer RibbonLayer L L') {col : NestColouring q L} :
      scanAct f c = ⟨q, .keep, col⟩ → Reach c₀ c → Reach c₀ col

/-- A colour among those of a colouring. -/
def NestColouring.Has {q : ℕ} (x : Fin q) :
    {L : List PUnit.{u + 1}} → NestColouring q L → Prop
  | [], _ => False
  | _ :: _, c => c.1 = x ∨ NestColouring.Has x c.2

/-- Reaching is transitive. -/
theorem Reach.trans {q : ℕ} {L L' L'' : List PUnit.{u + 1}} {c : NestColouring q L''}
    {c' : NestColouring q L'} {c'' : NestColouring q L} (h : Reach c c') (h' : Reach c' c'') :
    Reach c c'' := by
  induction h' with
  | refl => exact h
  | scan f e _ ih => exact .scan f e (ih h)

/-- Reaching goes on behind a further letter. -/
theorem Reach.cons {q : ℕ} {L L' : List PUnit.{u + 1}} {c : NestColouring q L'}
    {c' : NestColouring q L} (x : Fin q) (h : Reach c c') :
    Reach (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (x, c) (x, c') := by
  induction h with
  | refl => exact .refl _
  | scan f e _ ih =>
    refine Reach.scan (.cons PUnit.unit f) ?_ ih
    simp only [scanAct]
    rw [e]
    rfl

/-- A colour of a colouring is reached once more in front. -/
theorem reach_double {q : ℕ} (x : Fin q) :
    ∀ {L : List PUnit.{u + 1}} (c : NestColouring q L), NestColouring.Has x c →
      Reach c (L := PUnit.unit :: L) (x, c)
  | [], _, h => h.elim
  | _ :: L, c, h => by
    by_cases e : c.1 = x
    · subst e
      exact .scan (.of (.pants L)) rfl (.refl c)
    · exact .scan (.swap PUnit.unit PUnit.unit L) rfl
        ((reach_double x c.2 (h.resolve_left e)).cons c.1)

/-- All letters are forgotten by cups. -/
theorem reach_nil {q : ℕ} :
    ∀ {L : List PUnit.{u + 1}} (c : NestColouring q L),
      Reach c (L := ([] : List PUnit.{u + 1})) PUnit.unit
  | [], _ => .refl _
  | _ :: L, c => (Reach.scan (.of (.cup L)) rfl (.refl c)).trans (reach_nil c.2)

/-- The distinct colouring has every colour. -/
theorem has_distinct : ∀ {q : ℕ} (x : Fin q), NestColouring.Has x (distinct.{u} q) := by
  have lift : ∀ {q : ℕ} (x : Fin q) {L : List PUnit.{u + 1}} (c : NestColouring q L),
      NestColouring.Has x c → NestColouring.Has x.succ (c.map Fin.succ) := by
    intro q x L c h
    induction L with
    | nil => exact h
    | cons _ L ih => exact h.imp (congrArg Fin.succ) (ih c.2)
  intro q
  induction q with
  | zero => exact fun x => x.elim0
  | succ q ih =>
    intro x
    cases x using Fin.cases with
    | zero => exact .inl rfl
    | succ x => exact .inr (lift x _ (ih x))

/-- **Every colouring is reached from that of distinct colours.** -/
theorem reach_distinct {q : ℕ} :
    ∀ {L : List PUnit.{u + 1}} (c : NestColouring q L), Reach (distinct.{u} q) c
  | [], _ => reach_nil _
  | _ :: _, c => (reach_double c.1 _ (has_distinct c.1)).trans ((reach_distinct c.2).cons c.1)

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ} {f : Fin q → Fin r}
  {F G : Forest.slots D.obj q ⟶ Forest.slots D.obj r}
  {cF : ∀ c, Forest.Carries (Forest.act D.mul q c) (Forest.act D.mul r (f c)) F}
  {cG : ∀ c, Forest.Carries (Forest.act D.mul q c) (Forest.act D.mul r (f c)) G}
  {hF : Forest.addAll D.unit q ≫ F ≅ Forest.addAll D.unit r}
  {hG : Forest.addAll D.unit q ≫ G ≅ Forest.addAll D.unit r}
  {dF : Forest.dropAll D.counit q ⟶ F ≫ Forest.dropAll D.counit r}
  {dG : Forest.dropAll D.counit q ⟶ G ≫ Forest.dropAll D.counit r}

variable (cF cG hF hG dF dG) in
/-- Two maps with one function push alike up to a planar loop. -/
def Agree {L : List PUnit.{u + 1}} (c : NestColouring q L) (ps : List (Fin q × Fin q)) : Prop :=
  ∃ w, IsPlanar D (ColourMap.mapState (⟨f, F, cF⟩ : ColourMap D q r) c ps) w ∧
    (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).push c ps =
      (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).push c ps ≫ w

section Cells

variable {B : Type*} [Category B] {X Y Z P Q : B}

/-- Two pushes conjugated, given that the second is the first and a loop. -/
theorem conj_loop {pF pG : X ⟶ Y} {w : Y ⟶ Y} {a : P ⟶ X} (b : Y ≅ Q) {mF mG : P ⟶ Q}
    {zF : Q ⟶ Q} (i : Z ≅ Q) (z : Z ≅ Z) (eF : a ≫ pF ≫ b.hom = mF ≫ zF)
    (eG : a ≫ pG ≫ b.hom = mG ≫ i.inv ≫ z.hom ≫ i.hom) (h : pG = pF ≫ w) :
    mG = mF ≫ zF ≫ (b.inv ≫ w ≫ b.hom) ≫ i.inv ≫ z.inv ≫ i.hom := by
  calc
    mG = (mG ≫ i.inv ≫ z.hom ≫ i.hom) ≫ i.inv ≫ z.inv ≫ i.hom := by simp
    _ = (a ≫ pF ≫ b.hom) ≫ (b.inv ≫ w ≫ b.hom) ≫ i.inv ≫ z.inv ≫ i.hom := by
      rw [← eG, h]; simp
    _ = _ := by rw [eF, Category.assoc]

end Cells

variable (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (nF : (⟨f, F, cF⟩ : ColourMap D q r).IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
  (nG : (⟨f, G, cG⟩ : ColourMap D q r).IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
  (bF : Nonempty (F ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q))
  (bG : Nonempty (G ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q))

include hb nF nG bF bG

/-- A layer whose effect both maps carry to one effect keeps agreement. -/
theorem Agree.scanned {L L' : List PUnit.{u + 1}} {g : Layer RibbonLayer L L'}
    {c : NestColouring q L'} {col : NestColouring q L} (e : Effect q q) (e' : Effect r r)
    {sqF : e.hom D ≫ F ≅ F ≫ e'.hom D} {sqG : e.hom D ≫ G ≅ G ≫ e'.hom D}
    (mF : e.moved D ⟨f, F, cF⟩ hF = ⟨r, e', ⟨f, F, cF⟩, hF, sqF⟩)
    (mG : e.moved D ⟨f, G, cG⟩ hG = ⟨r, e', ⟨f, G, cG⟩, hG, sqG⟩)
    (hs : scanAct g c = ⟨q, e, col⟩) {ps : List (Fin q × Fin q)}
    (h : Agree cF cG hF hG dF dG c ps)
    {xF : tail D (e.pairs ps) ⟶
      F ≫ tail D (e'.pairs (ColourMap.mapPairs (⟨f, F, cF⟩ : ColourMap D q r) ps))}
    {xG : tail D (e.pairs ps) ⟶
      G ≫ tail D (e'.pairs (ColourMap.mapPairs (⟨f, F, cF⟩ : ColourMap D q r) ps))}
    (hxF : ∀ dF', xF = (e.dropIso D ps).inv ≫
      e.hom D ◁ (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF dF' ps).hom ≫ (α_ _ _ _).inv ≫
      sqF.hom ▷ _ ≫ (α_ _ _ _).hom ≫ F ◁ (e'.dropIso D _).hom)
    (hxG : ∀ dG', xG = (e.dropIso D ps).inv ≫
      e.hom D ◁ (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG dG' ps).hom ≫ (α_ _ _ _).inv ≫
      sqG.hom ▷ _ ≫ (α_ _ _ _).hom ≫ G ◁ (e'.dropIso D _).hom) :
    ∃ w, IsPlanar D
        ⟨r, col.map f, e'.pairs (ColourMap.mapPairs (⟨f, F, cF⟩ : ColourMap D q r) ps)⟩ w ∧
      Forest.openForest D.mul D.unit q col ◁ xG ≫ (α_ _ _ _).inv ≫
          (Forest.mapCell (⟨f, G, cG⟩ : ColourMap D q r) hG col).hom ▷ _ =
        (Forest.openForest D.mul D.unit q col ◁ xF ≫ (α_ _ _ _).inv ≫
          (Forest.mapCell (⟨f, F, cF⟩ : ColourMap D q r) hF col).hom ▷ _) ≫ w := by
  obtain ⟨S, hS⟩ : ∃ S, (⟨scanAct g c, scanActCell D g c⟩ : Σ s : NestScanned q L,
      g.eval (letterValue D) (fun g => layerValue D g) ≫ Forest.openForest D.mul D.unit q c ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) =
      ⟨⟨q, e, col⟩, S⟩ := by
    generalize scanActCell D g c = S₀
    revert S₀
    rw [hs]
    exact fun S => ⟨S, rfl⟩
  let scans (K : ColourMap D q r)
      (hK : Forest.addAll D.unit q ≫ K.hom ≅ Forest.addAll D.unit r)
      (σ : Σ s : NestScanned q L, g.eval (letterValue D) (fun g => layerValue D g) ≫
        Forest.openForest D.mul D.unit q c ≅
          Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
      (M : MovedEffect D K σ.1.effect) : Prop :=
    ∃ z, IsPlanarEffect D ⟨M.count, M.effect, σ.1.colouring.map M.map.toFun⟩ z ∧
      (⟨scanAct g (c.map K.toFun), scanActCell D g (c.map K.toFun)⟩ :
          Σ s : NestScanned r L, g.eval (letterValue D) (fun g => layerValue D g) ≫
            Forest.openForest D.mul D.unit r (c.map K.toFun) ≅
              Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) =
        ⟨⟨M.count, M.effect, σ.1.colouring.map M.map.toFun⟩,
          (whiskerLeftIso _ (Forest.mapCell K hK c).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso σ.2 _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ M.square ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (Forest.mapCell M.map M.cups σ.1.colouring) _) ≪≫ z⟩
  obtain ⟨zF, pF, eF⟩ :=
    (congrArg (scans ⟨f, F, cF⟩ hF ⟨⟨q, e, col⟩, S⟩) mF).mp
      ((congrArg (fun σ => scans ⟨f, F, cF⟩ hF σ (σ.1.effect.moved D ⟨f, F, cF⟩ hF)) hS).mp
        (isScanNatural_of_isBraidNatural _ hF hb nF g c))
  obtain ⟨zG, pG, eG⟩ :=
    (congrArg (scans ⟨f, G, cG⟩ hG ⟨⟨q, e, col⟩, S⟩) mG).mp
      ((congrArg (fun σ => scans ⟨f, G, cG⟩ hG σ (σ.1.effect.moved D ⟨f, G, cG⟩ hG)) hS).mp
        (isScanNatural_of_isBraidNatural _ hG hb nG g c))
  obtain ⟨dF'⟩ := bF
  obtain ⟨dG'⟩ := bG
  obtain ⟨w, hw, he⟩ := h
  let ps' := ColourMap.mapPairs (⟨f, F, cF⟩ : ColourMap D q r) ps
  let scanned (A : Σ s : NestScanned r L, g.eval (letterValue D) (fun g => layerValue D g) ≫
      Forest.openForest D.mul D.unit r (c.map f) ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) : Prop :=
    IsPlanar D ⟨A.1.count, A.1.colouring, A.1.effect.pairs ps'⟩
      (((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 (tail D ps') ≪≫ scanValue D A.1 ps').inv ≫
        g.eval (letterValue D) (fun g => layerValue D g) ◁ w ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso A.2 (tail D ps') ≪≫ scanValue D A.1 ps').hom)
  have hwA : scanned _ := (congrArg scanned eF).mp (IsPlanar.scan g hw)
  have hA := eq_of_heq (Sigma.mk.inj (eF.symm.trans eG)).2
  refine ⟨_, (pF ps').1.comp (hwA.comp (pG ps').2), ?_⟩
  have kF := layer_push_eq S (Forest.mapCell (⟨f, F, cF⟩ : ColourMap D q r) hF c)
    sqF (Forest.mapCell (⟨f, F, cF⟩ : ColourMap D q r) hF col) zF
    (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF dF' ps).hom
    (e.dropIso D ps) (e'.dropIso D ps')
  have kG := layer_push_eq S (Forest.mapCell (⟨f, G, cG⟩ : ColourMap D q r) hG c)
    sqG (Forest.mapCell (⟨f, G, cG⟩ : ColourMap D q r) hG col) zG
    (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG dG' ps).hom
    (e.dropIso D ps) (e'.dropIso D ps')
  have tF : (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF dF' ps).push c =
      (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).push c ps :=
    ofDrop_push (⟨f, F, cF⟩ : ColourMap D q r) hF dF dF' ps c
  have tG : (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG dG' ps).push c =
      (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).push c ps :=
    ofDrop_push (⟨f, G, cG⟩ : ColourMap D q r) hG dG dG' ps c
  rw [hxF dF', hxG dG']
  refine conj_loop (pF := g.eval (letterValue D) (fun g => layerValue D g) ◁
      (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).push c ps)
    (pG := g.eval (letterValue D) (fun g => layerValue D g) ◁
      (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).push c ps)
    (w := g.eval (letterValue D) (fun g => layerValue D g) ◁ w) (a := ?a) _
    (scanValue D _ ps') (whiskerRightIso zG (tail D ps')) ?eF ?eG
    ((congrArg (_ ◁ ·) he).trans (Bicategory.whiskerLeft_comp _ _ _))
  case eF => rw [← tF]; exact kF
  case eG => rw [← tG, hA]; exact kG

/-- A layer which keeps the colours keeps agreement. -/
theorem Agree.keep {L L' : List PUnit.{u + 1}} {g : Layer RibbonLayer L L'}
    {c : NestColouring q L'} {col : NestColouring q L}
    (hs : scanAct g c = ⟨q, .keep, col⟩) {ps : List (Fin q × Fin q)}
    (h : Agree cF cG hF hG dF dG c ps) : Agree cF cG hF hG dF dG col ps := by
  obtain ⟨w, hw, e⟩ := Agree.scanned hb nF nG bF bG .keep .keep rfl rfl hs h
    (xF := (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF bF.some ps).hom)
    (xG := (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG bG.some ps).hom)
    (fun d => by
      have h := congr_arg_heq TailMove.hom (moved_keep (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF d ps))
      exact (eq_of_heq h).symm)
    (fun d => by
      have h := congr_arg_heq TailMove.hom (moved_keep (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG d ps))
      exact (eq_of_heq h).symm)
  refine ⟨w, hw, ?_⟩
  exact ((ofDrop_push (⟨f, G, cG⟩ : ColourMap D q r) hG dG bG.some ps col).symm.trans e).trans
    (congrArg (· ≫ w) (ofDrop_push (⟨f, F, cF⟩ : ColourMap D q r) hF dF bF.some ps col))

/-- A layer which adds a pair keeps agreement. -/
theorem Agree.pair (a b : Fin q) {L : List PUnit.{u + 1}} {col : NestColouring q L}
    {ps : List (Fin q × Fin q)}
    (h : Agree cF cG hF hG dF dG (L := PUnit.unit :: PUnit.unit :: L) (a, b, col) ps) :
    Agree cF cG hF hG dF dG col ((a, b) :: ps) := by
  obtain ⟨w, hw, e⟩ := Agree.scanned hb nF nG bF bG (g := .of (.pair L))
    (.pair a b) (.pair (f a) (f b)) rfl rfl rfl h
    (xF := (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF bF.some ((a, b) :: ps)).hom)
    (xG := (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG bG.some ((a, b) :: ps)).hom)
    (fun d => by
      have h := congr_arg_heq TailMove.hom
        ((moved_pair (TailMove.ofDrop D ⟨f, F, cF⟩ hF dF d ps) a b).trans
          (TailMove.ofDrop_cons D _ hF dF d ps a b))
      exact (eq_of_heq h).symm)
    (fun d => by
      have h := congr_arg_heq TailMove.hom
        ((moved_pair (TailMove.ofDrop D ⟨f, G, cG⟩ hG dG d ps) a b).trans
          (TailMove.ofDrop_cons D _ hG dG d ps a b))
      exact (eq_of_heq h).symm)
  refine ⟨w, hw, ?_⟩
  exact ((ofDrop_push (⟨f, G, cG⟩ : ColourMap D q r) hG dG bG.some _ col).symm.trans e).trans
    (congrArg (· ≫ w) (ofDrop_push (⟨f, F, cF⟩ : ColourMap D q r) hF dF bF.some _ col))

/-- Reached colourings keep agreement. -/
theorem Agree.reach {L L' : List PUnit.{u + 1}} {c₀ : NestColouring q L'}
    {c : NestColouring q L} (hc : Reach c₀ c) {ps : List (Fin q × Fin q)}
    (h : Agree cF cG hF hG dF dG c₀ ps) : Agree cF cG hF hG dF dG c ps := by
  induction hc with
  | refl => exact h
  | scan g hg _ ih => exact Agree.keep hb nF nG bF bG hg (ih h)

variable (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
  (kF : (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).KeepsBirths)
  (kG : (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).KeepsBirths)

include hB hu ha kF kG

/-- **Good maps with one function agree at every state.** -/
theorem agree : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (c : NestColouring q L), Agree cF cG hF hG dF dG c ps
  | [], L, c => by
    have h₀ : Agree cF cG hF hG dF dG (distinct.{u} q) [] :=
      ⟨𝟙 _, IsPlanar.id _, ((DropMove.push_distinct_eq hB hu ha kG kF nG.toIsNatural
        nF.toIsNatural)).trans (Category.comp_id _).symm⟩
    exact Agree.reach hb nF nG bF bG (reach_distinct c) h₀
  | (a, b) :: ps, L, c =>
    Agree.pair hb nF nG bF bG a b (agree ps (L := PUnit.unit :: PUnit.unit :: L) (a, b, c))

omit hb nF nG bF bG hB hu ha kF kG

/-- **Forward composites with one function differ by a planar loop.** -/
theorem Forward.exists_planar
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
    (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
    (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
      D.leftUnit)
    (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
    {s t : State.{u} []} {φ : Fin s.count → Fin t.count} {y z : s.value D ⟶ t.value D}
    (hy : Forward D s t φ y) (hz : Forward D s t φ z) :
    ∃ w, IsPlanar D t w ∧ z = y ≫ w := by
  obtain ⟨q, ⟨⟩, ps⟩ := s
  obtain ⟨r, ⟨⟩, ps'⟩ := t
  have good : ∀ {x}, Forward D ⟨q, PUnit.unit, ps⟩ ⟨r, PUnit.unit, ps'⟩ φ x →
      ∃ M : DropMove D q r, M.IsGood ∧ M.map.toFun = φ ∧
        (⟨ps', x⟩ : Σ l : List (Fin r × Fin r), (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
            (⟨r, PUnit.unit, l⟩ : State.{u} []).value D) =
          ⟨M.map.mapPairs ps, M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps⟩ :=
    fun hx => hx.exists_isGood hB hu ht hj ha
  obtain ⟨⟨⟨f₁, F₁, c₁⟩, h₁, d₁⟩, g₁, rfl, e₁⟩ := good hy
  obtain ⟨⟨⟨f₂, F₂, c₂⟩, h₂, d₂⟩, g₂, e, e₂⟩ := good hz
  clear hy hz good
  obtain rfl : f₂ = f₁ := e
  obtain ⟨ht₁, e₁'⟩ := Sigma.mk.inj e₁
  subst ht₁
  obtain rfl := eq_of_heq e₁'
  obtain rfl := eq_of_heq (Sigma.mk.inj e₂).2
  exact agree hb g₁.natural g₂.natural g₁.back g₂.back hB hu ha g₁.births g₂.births ps
    (L := ([] : List PUnit.{u + 1})) PUnit.unit

end BordismPresentation.Push
