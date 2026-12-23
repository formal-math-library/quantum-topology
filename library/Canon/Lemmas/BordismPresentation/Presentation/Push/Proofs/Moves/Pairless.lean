/-
Matched cells scan to steps once they do at states without pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Spread

/-!
# Pairs of states put behind matched cells

A state with pairs is the scan of a pair layer in a state with fewer pairs, and a matched cell
passes such a layer by the slides of its sentences.  So when these are tracked, a family of cells
of paths matching a cell between sentences scans to steps as soon as it does at the states without
pairs.

## Main results

* `Push.exchange_natural`: exchanges are natural in matched cells.
* `Push.scansToSteps_of_pairless`, `Push.tracked_of_pairless`: the criteria.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (Layers tensorHom tensorHom₂ tensorComp interchange)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The interchange of 1-morphisms in different factors is natural in the first. -/
theorem interchange_natural_left {M : Type u₁} [Bicategory.{w, v} M]
    [Canon.SymmetricMonoidalBicategory M] {a a' b b' : M} {f f' : a ⟶ a'} (η : f ⟶ f')
    (g : b ⟶ b') :
    tensorHom₂ η (𝟙 (𝟙 b)) ▷ tensorHom (𝟙 a') g ≫ (interchange f' g).hom =
      (interchange f g).hom ≫ tensorHom (𝟙 a) g ◁ tensorHom₂ η (𝟙 (𝟙 b')) := by
  have h₁ := Canon.HomFunctor.tensorComp_natural η (𝟙 (𝟙 b)) (𝟙 (𝟙 a')) (𝟙 g)
  have h₂ := Canon.HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) (𝟙 g) η (𝟙 (𝟙 b'))
  simp only [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id, Category.id_comp] at h₁ h₂
  change _ ≫ (tensorComp f' (𝟙 b) (𝟙 a') g).hom ≫
      tensorHom₂ ((ρ_ f').hom ≫ (λ_ f').inv) ((λ_ g).hom ≫ (ρ_ g).inv) ≫
        (tensorComp (𝟙 a) g f' (𝟙 b')).inv =
    ((tensorComp f (𝟙 b) (𝟙 a') g).hom ≫
      tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ g).hom ≫ (ρ_ g).inv) ≫
      (tensorComp (𝟙 a) g f (𝟙 b')).inv) ≫ _
  have h₂' : (tensorComp (𝟙 a) g f (𝟙 b')).inv ≫ tensorHom (𝟙 a) g ◁ tensorHom₂ η (𝟙 (𝟙 b')) =
      tensorHom₂ (𝟙 a ◁ η) (𝟙 (g ≫ 𝟙 b')) ≫ (tensorComp (𝟙 a) g f' (𝟙 b')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₂
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, h₂', ← Category.assoc (tensorHom₂ _ _),
    ← Category.assoc (tensorHom₂ _ _), ← Canon.HomFunctor.tensorHom₂_comp,
    ← Canon.HomFunctor.tensorHom₂_comp]
  simp

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {h : D.RigidityLaw}

/-- A cell conjugated by exchanges is the exchanged cell. -/
theorem exchanged_eq {C : Type*} [Category C] {X Y X' Y' P Q P' Q' : C} (A : X ≅ P) (B : X' ≅ P')
    (A' : Y ≅ Q) (B' : Y' ≅ Q') (F : P ≅ P') (G : Q ≅ Q') {z : P ⟶ Q} {z' : P' ⟶ Q'}
    (e : z ≫ G.hom = F.hom ≫ z') :
    (A ≪≫ F ≪≫ B.symm).hom ≫ (B.hom ≫ z' ≫ B'.inv) ≫ (A' ≪≫ G ≪≫ B'.symm).inv =
      A.hom ≫ z ≫ A'.inv := by
  simp [← reassoc_of% e]

/-- The exchange of a path past matched cells is natural in them. -/
theorem exchange_natural {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom g} {k k' : List PUnit.{u + 1}}
    {m : pathValue D ((ribbonReading D h).layers f k) ⟶
      pathValue D ((ribbonReading D h).layers g k)}
    {m' : pathValue D ((ribbonReading D h).layers f k') ⟶
      pathValue D ((ribbonReading D h).layers g k')}
    (hm : (ribbonReading D h).Matches η k m) (hm' : (ribbonReading D h).Matches η k' m')
    (r : Layers RibbonLayer k k') :
    m ▷ pathValue D (y.liftLayers r) ≫
        (LayerReading.exchange ((ribbonReading D h).square g k)
          ((ribbonReading D h).square g k') r).hom =
      (LayerReading.exchange ((ribbonReading D h).square f k)
          ((ribbonReading D h).square f k') r).hom ≫
        pathValue D (x.liftLayers r) ◁ m' := by
  have h₁ := (BicatSquare.IsNatural.comp hm
      (BicatSquare.isNatural_refl (y.slide (letterValue D) (fun f => layerValue D f) r))).trans
    (LayerReading.isNatural_exchange ((ribbonReading D h).square g k)
      ((ribbonReading D h).square g k') r)
  have h₂ := (LayerReading.isNatural_exchange ((ribbonReading D h).square f k)
      ((ribbonReading D h).square f k') r).trans
    ((BicatSquare.isNatural_refl (x.slide (letterValue D) (fun f => layerValue D f) r)).comp hm')
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    interchange_natural_left] at h₁ h₂
  rw [BicatSquare.IsNatural] at h₁ h₂
  refine Canon.whiskerLeft_injective_of_iso (x.readingInverse (letterValue D) k).counit ?_
  rw [← cancel_epi (BicatSquare.comp ((ribbonReading D h).square f k)
    (y.slide (letterValue D) (fun f => layerValue D f) r)).hom]
  exact h₁.symm.trans h₂

variable {S : StepClass.{w, v, u₁, u} D}

/-- A cell in front of a further path which scans to a step gives one at the scanned state. -/
theorem step_of_append {L L' L'' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D q) (r : Layers RibbonLayer L' L'') (t : State L'')
    (hm : S _ _ (conjugateCell (p := p.append r) (q := q.append r)
      ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (q.evalAppend _ _ r).inv) t)) :
    S _ _ (conjugateCell m (scanPath r t)) := by
  have cast : ∀ {L : List PUnit.{u + 1}} {s s' u u' : State L} (h : s = s') (k : u = u')
      {z : s.value D ⟶ u.value D} (z' : s'.value D ⟶ u'.value D),
      S s u z → z ≫ eqToHom (congrArg (fun w => State.value D w) k) =
        eqToHom (congrArg (fun w => State.value D w) h) ≫ z' → S s' u' z' := by
    intro L s s' u u' h k z z' hz e
    subst h k
    obtain rfl : z = z' := by simpa using e
    exact hz
  refine cast (scanPath_append p r t) (scanPath_append q r t) _ hm ?_
  rw [← cancel_epi (pathCell D (p.append r) t).hom, reassoc_of% (pathCell_append p r t)]
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pathCell_append q r t]
  simp only [inv_hom_whiskerRight_assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc]

/-- Behind the letters of a word a layer which puts in a given pair puts in that pair. -/
theorem exists_liftLayers_pair {q : ℕ} (a b : Fin q) : ∀ (x : Word PUnit.{u + 1})
    {l l' : List PUnit.{u + 1}} (f : Canon.SymmetricMonoidalBicategoryData.Layer RibbonLayer l l'),
    (∀ c, ∃ c' : NestColouring q l', scanAct f c' = ⟨q, .pair a b, c⟩) →
      ∃ f', x.liftLayers (.cons f (.nil _) : Layers RibbonLayer l l') = .cons f' (.nil _) ∧
        ∀ c, ∃ c' : NestColouring q (x.flatten l'), scanAct f' c' = ⟨q, .pair a b, c⟩
  | .unit, _, _, f, hf => ⟨f, rfl, hf⟩
  | .of z, _, _, f, hf => ⟨.cons z f, rfl, fun (d, c) =>
    let ⟨c', hc⟩ := hf c
    ⟨(d, c'), congrArg (fun s : NestScanned q _ =>
      (⟨s.count, s.effect, (s.effect.shift d, s.colouring)⟩ : NestScanned q (z :: _))) hc⟩⟩
  | .tensor x y, _, _, f, hf =>
    let ⟨g, hg, hg'⟩ := exists_liftLayers_pair a b y f hf
    let ⟨k, hk, hk'⟩ := exists_liftLayers_pair a b x g hg'
    ⟨k, (congrArg x.liftLayers hg).trans hk, hk'⟩

/-- Behind a path a cell gives a step at the states at which it does. -/
theorem step_prependPath (hS : IsScanStable S) :
    ∀ {L L' L'' : List PUnit.{u + 1}} (r : Layers RibbonLayer L L')
      {p q : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D q} {t : State L''},
      S _ _ (conjugateCell m t) →
      S _ _ (conjugateCell (p := r.append p) (q := r.append q)
        ((r.evalAppend _ _ p).hom ≫ pathValue D r ◁ m ≫ (r.evalAppend _ _ q).inv) t)
  | _, _, _, .nil _, p, q, m, t, hm => by
    convert hm using 2
    simp [Layers.evalAppend]
  | _, _, _, .cons f r, p, q, m, t, hm => by
    have k := hS.layer f (step_prependPath hS r hm)
    rw [← conjugateCell_cons] at k
    refine (congrArg (fun z => S _ _ (conjugateCell z t)) ?_).mp k
    simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    bicategory

/-- Matched cells scan to steps once they do at the states without pairs. -/
theorem scansToSteps_of_pairless (hS : IsScanStable S)
    (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} S) h)
    {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom g}
    {m : ∀ l, pathValue D ((ribbonReading D h).layers f l) ⟶
      pathValue D ((ribbonReading D h).layers g l)}
    (hl : ∀ l, (ribbonReading D h).Matches η l (m l))
    (hm : ∀ l (q : ℕ) (c : NestColouring q (y.flatten l)),
      S _ _ (conjugateCell (m l) ⟨q, c, []⟩))
    (l : List PUnit.{u + 1}) : ScansToSteps S (m l) := by
  rintro ⟨q, c, ps⟩
  induction ps generalizing l with
  | nil => exact hm l q c
  | cons ab ps ih =>
    let r : Layers RibbonLayer l (letter :: letter :: l) := .cons (.of (.pair l)) (.nil _)
    obtain ⟨f', hf', hc'⟩ := exists_liftLayers_pair ab.1 ab.2 y (.of (.pair l))
      fun c => ⟨(ab.1, ab.2, c), rfl⟩
    obtain ⟨c', hc'⟩ := hc' c
    have hc : scanPath (y.liftLayers r) ⟨q, c', ps⟩ = ⟨q, c, ab :: ps⟩ := by
      rw [hf']
      change (⟨_, _, (scanAct f' c').effect.pairs ps⟩ : State _) = _
      exact congrArg (fun s : NestScanned q _ =>
        (⟨s.count, s.colouring, s.effect.pairs ps⟩ : State _)) hc'
    rw [← hc]
    refine step_of_append (m l) (y.liftLayers r) ⟨q, c', ps⟩ ?_
    obtain ⟨hf, -⟩ := hQ.isSlidingReading.slides f r
    obtain ⟨-, hg⟩ := hQ.isSlidingReading.slides g r
    have key := hS.comp (hf [] ⟨q, c', ps⟩) (hS.comp
      (step_prependPath hS (x.liftLayers r) (ih (letter :: letter :: l) c'))
      (hg [] ⟨q, c', ps⟩))
    simp only [liftAllCell] at key
    refine Eq.mp ?_ key
    refine congrArg _ ?_
    erw [← conjugateCell_comp, ← conjugateCell_comp]
    refine congrArg (fun k => conjugateCell k (⟨q, c', ps⟩ : State _)) ?_
    exact exchanged_eq _ _ _ _ _ _ (exchange_natural (hl l) (hl _) r)

/-- Matched cells are tracked once they give steps without letters in front at the states without
pairs. -/
theorem tracked_of_pairless (hS : IsScanStable S)
    (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} S) h)
    {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom g}
    {m : ∀ l, pathValue D ((ribbonReading D h).layers f l) ⟶
      pathValue D ((ribbonReading D h).layers g l)}
    (hl : ∀ l, (ribbonReading D h).Matches η l (m l))
    (hm : ∀ l (q : ℕ) (c : NestColouring q (y.flatten l)),
      S _ _ (conjugateCell (m l) ⟨q, c, []⟩))
    (l : List PUnit.{u + 1}) : Tracked S (m l) :=
  tracked_of_scansToSteps hS hQ hl (scansToSteps_of_pairless hS hQ hl hm) l

end BordismPresentation.Push
