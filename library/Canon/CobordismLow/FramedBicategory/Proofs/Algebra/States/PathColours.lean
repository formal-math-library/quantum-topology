import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Extract
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LayerMap
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Reading

/-!
# The colours of a path

When each kind of layer carries some colours, so does a path, layer by layer.  Exchanges carry
none, so the paths of braidings and of letters put in front add none.  A path of extended layers
whose colours are distinct inserts the further pair at most once, and its form has the other
colours.

## Main definitions

* `CobordismLow.pathColours`: the colours of a path.
* `CobordismLow.insertColours`: the colours of extended layers.

## Main results

* `CobordismLow.pathColours_extract`: the colours of the form of a path.
* `CobordismLow.FreeFramed.pathColours_layers`: those of a sentence without coevaluations.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t k

variable {O : Type t} {G G' : List O → List O → Type t} {K K' : Type k}
  (col : ∀ {L L' : List O}, G L L' → List K)

/-- The colours of a layer behind letters. -/
@[simp]
def layerColours : ∀ {L L' : List O}, Layer G L L' → List K
  | _, _, .swap _ _ _ => []
  | _, _, .of f => col f
  | _, _, .cons _ f => layerColours f

/-- The colours of a path, layer by layer. -/
@[simp]
def pathColours : ∀ {L L' : List O}, Layers G L L' → List K
  | _, _, .nil _ => []
  | _, _, .cons f p => layerColours col f ++ pathColours p

/-- The colours of a concatenation. -/
@[simp]
theorem pathColours_append : ∀ {L L' L'' : List O} (p : Layers G L L') (q : Layers G L' L''),
    pathColours col (p.append q) = pathColours col p ++ pathColours col q
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons f p, q => by simp [pathColours_append p q]

/-- A letter in front keeps the colours. -/
@[simp]
theorem pathColours_lift (x : O) : ∀ {L L' : List O} (p : Layers G L L'),
    pathColours col (p.lift x) = pathColours col p
  | _, _, .nil _ => rfl
  | _, _, .cons f p => by simp [pathColours_lift x p]

/-- The letters of a word in front keep the colours. -/
@[simp]
theorem pathColours_liftLayers : ∀ (x : Word O) {L L' : List O} (p : Layers G L L'),
    pathColours col (x.liftLayers p) = pathColours col p
  | .unit, _, _, _ => rfl
  | .of a, _, _, p => pathColours_lift col a p
  | .tensor x y, _, _, p =>
      (pathColours_liftLayers x (y.liftLayers p)).trans (pathColours_liftLayers y p)

/-- Renamed colours of the layers rename those of the paths. -/
theorem pathColours_map (g : K → K') : ∀ {L L' : List O} (p : Layers G L L'),
    pathColours (fun f => (col f).map g) p = (pathColours col p).map g := by
  intro L L' p
  induction p with
  | nil => rfl
  | @cons L L' L'' f p ih =>
    have h : layerColours (fun f => (col f).map g) f = (layerColours col f).map g := by
      clear ih p
      induction f with
      | swap => rfl
      | of => rfl
      | cons x f ih => simpa using ih
    simp [h, ih]

section Insert

variable {a b : O} (ren : K → K') (new : K')

/-- The colours of extended layers: those of a layer of `G` renamed, and the new one. -/
@[reducible]
def insertColours : ∀ {L L' : List O}, InsertLayer a b G L L' → List K'
  | _, _, .old f => (col f).map ren
  | _, _, .ins _ => [new]

/-- The colours of the two forms of a layer. -/
theorem layerColours_insertSplit : ∀ {L L' : List O} (f : Layer (InsertLayer a b G) L L'),
    match insertSplit f with
    | .base g => layerColours (insertColours col ren new) f = (layerColours col g).map ren
    | .ins post => layerColours (insertColours col ren new) f = [new] ∧ pathColours col post = []
  | _, _, .swap _ _ _ => rfl
  | _, _, .of (.old _) => rfl
  | _, _, .of (.ins _) => ⟨rfl, rfl⟩
  | _, _, .cons x f => by
    have h := layerColours_insertSplit f
    simp only [insertSplit, layerColours]
    revert h
    generalize insertSplit f = s
    intro h
    cases s with
    | base g => simpa using h
    | ins post => simpa [shiftPath, Layers.single] using h

/-- The colours of the form of a path: without insertions, and behind one, those of the path of
`G`; several insertions repeat the new colour. -/
theorem pathColours_extract : ∀ {L L' : List O} (p : Layers (InsertLayer a b G) L L'),
    match extract p with
    | .none q => pathColours (insertColours col ren new) p = (pathColours col q).map ren
    | .once q =>
        (pathColours (insertColours col ren new) p).Perm (new :: (pathColours col q).map ren)
    | .many _ => ¬ (pathColours (insertColours col ren new) p).Nodup := by
  intro L L' p
  induction p with
  | nil => rfl
  | @cons L L' L'' f p ih =>
    have hf := layerColours_insertSplit col ren new f
    simp only [extract, pathColours]
    revert hf ih
    generalize insertSplit f = s, extract p = E
    intro ih hf
    cases s with
    | base g =>
      cases E with
      | none q => simp_all
      | once q =>
        simp only [hf] at *
        refine (ih.append_left _).trans ?_
        simp [List.perm_middle]
      | many r => exact fun h => ih (List.nodup_append.1 h).2.1
    | ins post =>
      obtain ⟨hf, hpost⟩ := hf
      cases E with
      | none q => simp_all
      | once q =>
        simp only [hf, List.singleton_append, List.nodup_cons]
        exact fun h => h.1 (ih.mem_iff.2 List.mem_cons_self)
      | many r => exact fun h => ih (List.nodup_append.1 h).2.1

end Insert

section Map

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {obj : O → M}
  {hom₁ : ∀ {L L' : List O}, G' L L' → (nest obj L ⟶ nest obj L')}
  {hom₂ : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The colours of the image of a path. -/
theorem pathColours_path (Φ : LayerMap hom₁ hom₂) : ∀ {L L' : List O} (p : Layers G' L L'),
    pathColours col (Φ.path p) = pathColours (fun f => col (Φ.map f)) p := by
  intro L L' p
  induction p with
  | nil => rfl
  | @cons L L' L'' f p ih =>
    have h : layerColours col (Φ.layer f) = layerColours (fun f => col (Φ.map f)) f := by
      clear ih p
      induction f with
      | swap => rfl
      | of => rfl
      | cons x f ih => exact ih
    simp [h, ih]

end Map

section Braiding

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {obj : O → B}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The braiding of the unit with a word carries no colour. -/
theorem pathColours_unitBraidReading : ∀ (y : Word O) (l : List O),
    pathColours col ((unitBraidReading (obj := obj) (G := G) (layerHom := layerHom) y).path l) = []
  | .unit, _ => rfl
  | .of _, _ => rfl
  | .tensor y z, l => by
    simp [unitBraidReading, PathReading.splitForward, PathReading.ofIso, PathReading.comp,
      PathReading.tensor, PathReading.assocInv, PathReading.assoc, PathReading.id,
      pathColours_unitBraidReading y, pathColours_unitBraidReading z]

/-- The braiding of a letter with a word carries no colour. -/
theorem pathColours_letterBraidReading (x : O) : ∀ (y : Word O) (l : List O),
    pathColours col
      ((letterBraidReading (obj := obj) (G := G) (layerHom := layerHom) x y).path l) = []
  | .unit, _ => rfl
  | .of _, _ => rfl
  | .tensor y z, l => by
    simp [letterBraidReading, PathReading.splitForward, PathReading.ofIso, PathReading.comp,
      PathReading.tensor, PathReading.assocInv, PathReading.assoc, PathReading.id,
      pathColours_letterBraidReading x y, pathColours_letterBraidReading x z]

/-- The braiding of two words carries no colour. -/
theorem pathColours_braidReading : ∀ (x y : Word O) (l : List O),
    pathColours col ((braidReading (obj := obj) (G := G) (layerHom := layerHom) x y).path l) = []
  | .unit, y, l => pathColours_unitBraidReading col y l
  | .of x, y, l => pathColours_letterBraidReading col x y l
  | .tensor p q, y, l => by
    simp [braidReading, PathReading.splitReverse, PathReading.ofIso, PathReading.comp,
      PathReading.tensor, PathReading.assocInv, PathReading.assoc, PathReading.id,
      pathColours_braidReading p y, pathColours_braidReading q y]

end Braiding

end CobordismLow

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

universe w v u

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : (colouredCusps ι).Interpretation M)

variable (ι) in
/-- The colours of coloured layers: an insertion has its colour, the coevaluation none. -/
@[reducible]
def layerColour : ∀ {L L' : List Point}, ColouredLayer ι L L' → List (Option ι)
  | _, _, .ev _ => []
  | _, _, .ins o _ => [o]

/-- The path of a sentence without coevaluations has the colours of the sentence. -/
theorem pathColours_layers : ∀ {x y : Word Point} (g : Sentence (ColouredElbow ι) x y),
    IsCoevFree g → ∀ l, pathColours (layerColour ι) ((colouredReading I).layers g l) =
      (sentenceColours g).map some := by
  intro x y g
  induction g with
  | of f => intro hf l; cases f <;> first | exact hf.elim | rfl
  | braiding a b => intro _ l; exact pathColours_braidReading _ a b l
  | braidingInv a b => intro _ l; exact pathColours_braidReading _ b a l
  | comp f g hf hg =>
    intro h l
    simp [hf h.1 l, hg h.2 l]
  | tensor f g hf hg =>
    intro h l
    simp [hf h.1, hg h.2]
  | _ => intro _ _; rfl

end CobordismLow.FreeFramed
