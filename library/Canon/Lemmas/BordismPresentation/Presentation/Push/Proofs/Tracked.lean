/-
Cells of paths tracked by steps between the scanned states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StateScan

/-!
# Tracked cells

For a class of steps between states a cell between two paths is tracked when, in front of every
list of letters and for every state at the end, its conjugate by the two scans is a step.  If the
steps contain the identities, compose and are carried along layers, the tracked cells form a
congruence of cells of paths.

## Main definitions

* `Push.conjugateCell`: a cell between paths read between the values of the scanned states.
* `Push.IsScanStable`: identities, composites and layers for a class of steps.
* `Push.liftAllPath`, `Push.liftAllCell`: letters in front of a path and of a cell.
* `Push.Tracked`: the tracked cells.

## Main results

* `Push.isCellCongruence_tracked`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell between paths between the values of the states that they pull back. -/
def conjugateCell {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D q) (t : State L') :
    (scanPath p t).value D ⟶ (scanPath q t).value D :=
  (pathCell D p t).inv ≫ m ▷ t.value D ≫ (pathCell D q t).hom

/-- A class of steps with identities and composites, carried along layers. -/
structure IsScanStable (S : StepClass.{w, v, u₁, u} D) : Prop where
  /-- Identities. -/
  id {L : List PUnit.{u + 1}} (s : State L) : S s s (𝟙 _)
  /-- Composites. -/
  comp {L : List PUnit.{u + 1}} {r s t : State L} {y : r.value D ⟶ s.value D}
    {z : s.value D ⟶ t.value D} : S r s y → S s t z → S r t (y ≫ z)
  /-- A layer in front. -/
  layer {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') {s t : State L'}
    {z : s.value D ⟶ t.value D} : S s t z →
      S (scanState f s) (scanState f t) ((stateCell D f s).inv ≫
        f.eval (letterValue D) (fun g => layerValue D g) ◁ z ≫ (stateCell D f t).hom)

/-- A list with further letters put in front, the last of them first. -/
abbrev liftAllList : List PUnit.{u + 1} → List PUnit.{u + 1} → List PUnit.{u + 1}
  | [], L => L
  | x :: K, L => liftAllList K (x :: L)

/-- A path with further letters put in front. -/
abbrev liftAllPath : (K : List PUnit.{u + 1}) → {L L' : List PUnit.{u + 1}} →
    Layers RibbonLayer L L' → Layers RibbonLayer (liftAllList K L) (liftAllList K L')
  | [], _, _, p => p
  | x :: K, _, _, p => liftAllPath K (p.lift x)

/-- A cell of paths with one letter put in front. -/
abbrev liftOneCell (x : PUnit.{u + 1}) {L L' : List PUnit.{u + 1}}
    {p q : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D q) :
    pathValue D (p.lift x) ⟶ pathValue D (q.lift x) :=
  (p.evalLift _ _ x).hom ≫
    SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) m ≫
      (q.evalLift _ _ x).inv

/-- A cell of paths with further letters put in front. -/
def liftAllCell : (K : List PUnit.{u + 1}) → {L L' : List PUnit.{u + 1}} →
    {p q : Layers RibbonLayer L L'} → (pathValue D p ⟶ pathValue D q) →
      (pathValue D (liftAllPath K p) ⟶ pathValue D (liftAllPath K q))
  | [], _, _, _, _, m => m
  | x :: K, _, _, _, _, m => liftAllCell K (liftOneCell x m)

variable (S : StepClass.{w, v, u₁, u} D)

/-- The cells whose conjugates by the scans are steps. -/
def ScansToSteps {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D q) : Prop :=
  ∀ t : State L', S (scanPath p t) (scanPath q t) (conjugateCell m t)

/-- The cells whose conjugates by the scans are steps in front of every list. -/
def Tracked : CellClass.{w, v, u₁, u} D :=
  fun _ _ _ _ m => ∀ K, ScansToSteps S (liftAllCell K m)

variable {S}

/-- Letters in front of an identity. -/
theorem liftAllCell_id : ∀ (K : List PUnit.{u + 1}) {L L' : List PUnit.{u + 1}}
    (p : Layers RibbonLayer L L'), liftAllCell (D := D) K (𝟙 (pathValue D p)) = 𝟙 _
  | [], _, _, _ => rfl
  | x :: K, _, _, p => by
    have h : liftOneCell (D := D) x (𝟙 (pathValue D p)) = 𝟙 _ := by
      simp [liftOneCell, Canon.HomFunctor.tensorHom₂_id]
    rw [liftAllCell, h]
    exact liftAllCell_id K (p.lift x)

/-- Letters in front of a composite. -/
theorem liftAllCell_comp : ∀ (K : List PUnit.{u + 1}) {L L' : List PUnit.{u + 1}}
    {p q r : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D q)
    (n : pathValue D q ⟶ pathValue D r),
    liftAllCell K (m ≫ n) = liftAllCell K m ≫ liftAllCell K n
  | [], _, _, _, _, _, _, _ => rfl
  | x :: K, _, _, p, q, r, m, n => by
    have h : liftOneCell x (m ≫ n) = liftOneCell x m ≫ liftOneCell x n := by
      simp only [liftOneCell, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← reassoc_of% Canon.HomFunctor.tensorHom₂_comp, Category.comp_id]
    rw [liftAllCell, h]
    exact liftAllCell_comp K _ _

/-- Conjugates of composites compose. -/
theorem conjugateCell_comp {L L' : List PUnit.{u + 1}} {p q r : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D q) (n : pathValue D q ⟶ pathValue D r) (t : State L') :
    conjugateCell (m ≫ n) t = conjugateCell m t ≫ conjugateCell n t := by
  simp [conjugateCell]

/-- The conjugate of an identity is an identity. -/
theorem conjugateCell_id {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (t : State L') : conjugateCell (𝟙 (pathValue D p)) t = 𝟙 _ := by
  simp [conjugateCell]

/-- The conjugate of a cell behind a layer. -/
theorem conjugateCell_cons {L L' L'' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {p q : Layers RibbonLayer L' L''} (m : pathValue D p ⟶ pathValue D q) (t : State L'') :
    conjugateCell (p := .cons f p) (q := .cons f q)
        (f.eval (letterValue D) (fun g => layerValue D g) ◁ m) t =
      (stateCell D f (scanPath p t)).inv ≫
        f.eval (letterValue D) (fun g => layerValue D g) ◁ conjugateCell m t ≫
          (stateCell D f (scanPath q t)).hom := by
  simp [conjugateCell, pathCell, scanPath]

/-- A letter in front of a cell behind a layer. -/
theorem liftOneCell_cons (x : PUnit.{u + 1}) {L L' L'' : List PUnit.{u + 1}}
    (f : Layer RibbonLayer L L') {p q : Layers RibbonLayer L' L''}
    (m : pathValue D p ⟶ pathValue D q) :
    liftOneCell x (p := .cons f p) (q := .cons f q)
        (f.eval (letterValue D) (fun g => layerValue D g) ◁ m) =
      (Layer.cons x f).eval (letterValue D) (fun g => layerValue D g) ◁ liftOneCell x m := by
  let y := f.eval (letterValue D) fun g => layerValue D g
  let c := fun l : Layers RibbonLayer L' L'' =>
    SymmetricMonoidalBicategoryData.compTensorLeft (letterValue D x) y (pathValue D l)
  change (_ ◁ (p.evalLift _ _ x).hom ≫ (c p).hom) ≫
      SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) (y ◁ m) ≫
        ((c q).inv ≫ _ ◁ (q.evalLift _ _ x).inv) = _
  have hn : _ ◁ SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) m ≫
      (c q).hom = (c p).hom ≫ _ :=
    Canon.HomFunctor.compTensorLeft_natural_right (letterValue D x) y m
  rw [Category.assoc, ← reassoc_of% hn, Iso.hom_inv_id_assoc]
  simp [liftOneCell, Bicategory.whiskerLeft_comp, y]

/-- Behind a layer a cell scans to steps in front of the lists in front of which it does. -/
theorem scansToSteps_cons (hS : IsScanStable S) : ∀ (K : List PUnit.{u + 1})
    {L L' L'' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {p q : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D q},
    ScansToSteps S (liftAllCell K m) → ScansToSteps S (liftAllCell K (p := .cons f p)
      (q := .cons f q) (f.eval (letterValue D) (fun g => layerValue D g) ◁ m))
  | [], _, _, _, f, p, q, m, hm => fun t => by
    change S (scanState f (scanPath p t)) (scanState f (scanPath q t)) _
    rw [liftAllCell, conjugateCell_cons]
    exact hS.layer f (hm t)
  | x :: K, _, _, _, f, p, q, m, hm => by
    rw [liftAllCell, liftOneCell_cons]
    exact scansToSteps_cons hS K (.cons x f) hm

/-- The scan of a concatenation scans the last part first. -/
theorem scanPath_append : ∀ {L L' L'' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (r : Layers RibbonLayer L' L'') (t : State L''),
    scanPath (p.append r) t = scanPath p (scanPath r t)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons f p, r, t => congrArg (scanState f) (scanPath_append p r t)

/-- The cell of the scan of a concatenation. -/
theorem pathCell_append : ∀ {L L' L'' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (r : Layers RibbonLayer L' L'') (t : State L''),
    (pathCell D (p.append r) t).hom ≫
        eqToHom (congrArg (fun s => State.value D s) (scanPath_append p r t)) =
      (p.evalAppend _ _ r).hom ▷ t.value D ≫ (α_ _ _ _).hom ≫
        pathValue D p ◁ (pathCell D r t).hom ≫ (pathCell D p (scanPath r t)).hom
  | _, _, _, .nil _, r, t => by
    simp [pathCell, Layers.evalAppend, scanPath]
  | _, _, _, .cons f p, r, t => by
    have ih := pathCell_append p r t
    have hf : ∀ {s s' : State _} (h : s = s'),
        (stateCell D f s).hom ≫ eqToHom (congrArg (fun z => State.value D (scanState f z)) h) =
          f.eval (letterValue D) (fun g => layerValue D g) ◁
              eqToHom (congrArg (fun z => State.value D z) h) ≫ (stateCell D f s').hom := by
      rintro s s' rfl
      simp
    simp only [pathCell, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
      Layers.evalAppend, Iso.symm_hom, scanPath]
    rw [hf (scanPath_append p r t), ← Bicategory.whiskerLeft_comp_assoc, ih]
    simp

/-- A cell in front of a further path scans to steps. -/
theorem scansToSteps_append_nil {L L' L'' : List PUnit.{u + 1}}
    {p q : Layers RibbonLayer L L'} {m : pathValue D p ⟶ pathValue D q}
    (r : Layers RibbonLayer L' L'') (hm : ScansToSteps S m) :
    ScansToSteps S (p := p.append r) (q := q.append r)
      ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (q.evalAppend _ _ r).inv) := by
  intro t
  have cast : ∀ {L : List PUnit.{u + 1}} {s s' u u' : State L} (h : s = s') (k : u = u')
      (z : s.value D ⟶ u.value D) {z' : s'.value D ⟶ u'.value D},
      S s' u' z' → z ≫ eqToHom (congrArg (fun w => State.value D w) k) =
        eqToHom (congrArg (fun w => State.value D w) h) ≫ z' → S s u z := by
    intro L s s' u u' h k z z' hz e
    subst h k
    obtain rfl : z = z' := by simpa using e
    exact hz
  refine cast (scanPath_append p r t) (scanPath_append q r t) _ (hm (scanPath r t)) ?_
  rw [← cancel_epi (pathCell D (p.append r) t).hom, reassoc_of% (pathCell_append p r t)]
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pathCell_append q r t]
  simp only [inv_hom_whiskerRight_assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc]

/-- A letter in front of a cell in front of a path. -/
theorem liftOneCell_append (x : PUnit.{u + 1}) {L L' L'' : List PUnit.{u + 1}}
    {p q : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D q)
    (r : Layers RibbonLayer L' L'') :
    liftOneCell x (p := p.append r) (q := q.append r)
        ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (q.evalAppend _ _ r).inv) =
      eqToHom (congrArg (pathValue D) (Layers.lift_append x p r)) ≫
        (((p.lift x).evalAppend _ _ (r.lift x)).hom ≫ liftOneCell x m ▷ pathValue D (r.lift x) ≫
          ((q.lift x).evalAppend _ _ (r.lift x)).inv) ≫
        eqToHom (congrArg (pathValue D) (Layers.lift_append x q r).symm) := by
  have hp := Layers.evalLift_append (obj := letterValue D)
    (hom := fun {_ _} g => layerValue D g) x p r
  have hq := Layers.evalLift_append (obj := letterValue D)
    (hom := fun {_ _} g => layerValue D g) x q r
  let T := fun {a b : N.carrier} {g g' : a ⟶ b} (η : g ⟶ g') =>
    SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) η
  let c := fun l : Layers RibbonLayer L L' =>
    SymmetricMonoidalBicategoryData.compTensorLeft (letterValue D x) (pathValue D l)
      (pathValue D r)
  have hq' : T (q.evalAppend (letterValue D) (fun g => layerValue D g) r).inv ≫
      ((q.append r).evalLift (letterValue D) (fun g => layerValue D g) x).inv =
      (c q).inv ≫ (_ ◁ (r.evalLift _ _ x).inv ≫ (q.evalLift _ _ x).inv ▷ _) ≫
        ((q.lift x).evalAppend _ _ (r.lift x)).inv ≫
          eqToHom (congrArg (pathValue D) (Layers.lift_append x q r)).symm := by
    have h := congrArg Iso.inv (Iso.ext
      (α := (q.append r).evalLift (letterValue D) (fun g => layerValue D g) x ≪≫
        SymmetricMonoidalBicategoryData.tensorIso (Iso.refl _) (q.evalAppend _ _ r))
      (β := eqToIso (congrArg (pathValue D) (Layers.lift_append x q r)) ≪≫
        (q.lift x).evalAppend _ _ (r.lift x) ≪≫
        (whiskerRightIso (q.evalLift _ _ x) _ ≪≫ whiskerLeftIso _ (r.evalLift _ _ x)) ≪≫ c q)
      hq.symm)
    simp only [Iso.trans_inv, Category.assoc] at h ⊢
    exact h
  change ((p.append r).evalLift _ _ x).hom ≫ T (_ ≫ m ▷ pathValue D r ≫ _) ≫ _ = _
  simp only [T]
  rw [← Category.comp_id (𝟙 (𝟙 (letterValue D x))), Canon.HomFunctor.tensorHom₂_comp,
    ← Category.comp_id (𝟙 (𝟙 (letterValue D x))), Canon.HomFunctor.tensorHom₂_comp]
  simp only [Category.comp_id, Category.assoc]
  rw [← reassoc_of% hp, hq']
  have hn : SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) m ▷ _ ≫
      (c q).hom = (c p).hom ≫ _ :=
    Canon.HomFunctor.compTensorLeft_natural_left (letterValue D x) m (pathValue D r)
  rw [← reassoc_of% hn, Iso.hom_inv_id_assoc]
  simp only [liftOneCell, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc (SymmetricMonoidalBicategoryData.tensorHom₂
    (𝟙 (𝟙 (letterValue D x))) m)]
  simp

/-- In front of a further path a cell scans to steps in front of the lists in front of which it
does. -/
theorem scansToSteps_append : ∀ (K : List PUnit.{u + 1})
    {L L' L'' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D q} (r : Layers RibbonLayer L' L''),
    ScansToSteps S (liftAllCell K m) →
      ScansToSteps S (liftAllCell K (p := p.append r) (q := q.append r)
      ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (q.evalAppend _ _ r).inv))
  | [], _, _, _, p, q, m, r, hm => scansToSteps_append_nil r hm
  | x :: K, _, _, _, p, q, m, r, hm => by
    have hcast : ∀ {L L' : List PUnit.{u + 1}} {a b a' b' : Layers RibbonLayer L L'}
        (ha : a' = a) (hb : b' = b) (z : pathValue D a ⟶ pathValue D b),
        ScansToSteps S (liftAllCell K z) → ScansToSteps S (liftAllCell K
          (eqToHom (congrArg (pathValue D) ha) ≫ z ≫
            eqToHom (congrArg (pathValue D) hb.symm))) := by
      intro L L' a b a' b' ha hb z hz
      subst ha hb
      simpa using hz
    rw [liftAllCell, liftOneCell_append]
    exact hcast (Layers.lift_append x p r) (Layers.lift_append x q r) _
      (scansToSteps_append K (r.lift x) hm)

/-- The tracked cells form a congruence. -/
theorem isCellCongruence_tracked (hS : IsScanStable S) :
    IsCellCongruence D (Tracked.{w, v, u₁, u} S) where
  id p K t := by
    rw [liftAllCell_id, conjugateCell_id]
    exact hS.id _
  comp hm hn K t := by
    rw [liftAllCell_comp, conjugateCell_comp]
    exact hS.comp (hm K t) (hn K t)
  prepend f _ _ _ hm K := scansToSteps_cons hS K f (hm K)
  append r hm K := scansToSteps_append K r (hm K)
  lift x _ _ _ _ _ hm K := hm (x :: K)

end BordismPresentation.Push
