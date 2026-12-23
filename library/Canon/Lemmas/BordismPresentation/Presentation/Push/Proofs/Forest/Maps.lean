/-
Maps of colours and their effect on slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Slots

/-!
# Maps of colours

A map of colours is a function with a 1-morphism of slots which carries the action of each colour
to that of its image.  A new colour, two neighbouring colours transposed or merged, a pair put
into the slots, and all of these behind older slots are maps of colours; all but the pair give
cups after cups.

## Main definitions

* `Push.Forest.ColourMap`, with `id`, `comp` and `behind`.
* `Push.Forest.ColourMap.add`, `Push.Forest.ColourMap.transpose`, `Push.Forest.ColourMap.join`.
* `Push.Forest.addBehind`, `Push.Forest.addTranspose`, `Push.Forest.addJoin`: the cups carried
  along these.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a)

/-- A map of colours. -/
structure ColourMap (q q' : ℕ) where
  /-- The colour to which a colour goes. -/
  toFun : Fin q → Fin q'
  /-- The 1-morphism of the slots. -/
  hom : slots a q ⟶ slots a q'
  /-- It carries each action to that of the image. -/
  carries (c : Fin q) : Carries (act m q c) (act m q' (toFun c)) hom

variable {m} {q q' q'' : ℕ}

/-- The identity of the colours. -/
def ColourMap.id (q : ℕ) : ColourMap m q q where
  toFun := _root_.id
  hom := 𝟙 _
  carries _ := Carries.id _

/-- One map of colours after another. -/
def ColourMap.comp (F : ColourMap m q q') (G : ColourMap m q' q'') : ColourMap m q q'' where
  toFun := G.toFun ∘ F.toFun
  hom := F.hom ≫ G.hom
  carries c := (F.carries c).comp (G.carries (F.toFun c))

/-- A function of colours extended by a newest colour, which it keeps. -/
def behindFun (f : Fin q → Fin q') : Fin (q + 1) → Fin (q' + 1) :=
  Fin.cases 0 fun c => (f c).succ

/-- A map of colours behind a further slot, which stays. -/
def ColourMap.behind (F : ColourMap m q q') : ColourMap m (q + 1) (q' + 1) where
  toFun := behindFun F.toFun
  hom := tensorHom (𝟙 a) F.hom
  carries := Fin.cases (motive := fun c => Carries (act m (q + 1) c)
      (act m (q' + 1) (behindFun F.toFun c)) (tensorHom (𝟙 a) F.hom))
    (pantsHeadNat m F.hom) (fun c => (F.carries c).shift)

variable (m) in
/-- A new colour. -/
def ColourMap.add (q : ℕ) : ColourMap m q (q + 1) where
  toFun := Fin.succ
  hom := cupHead i (slots a q)
  carries c := cupCarries i (act m q c)

/-- The two newest colours transposed. -/
def transposeFun (q : ℕ) : Fin (q + 2) → Fin (q + 2) :=
  Fin.cases (Fin.succ 0) (Fin.cases 0 fun c => c.succ.succ)

variable (m) in
/-- The exchange of the two newest slots transposes their colours. -/
def ColourMap.transpose (q : ℕ) : ColourMap m (q + 2) (q + 2) where
  toFun := transposeFun q
  hom := swapHead a a (slots a q)
  carries := Fin.cases (motive := fun c => Carries (act m (q + 2) c)
      (act m (q + 2) (transposeFun q c)) (swapHead a a (slots a q)))
    (pantsSwap m (slots a q))
    (Fin.cases (motive := fun c => Carries (act m (q + 2) c.succ)
        (act m (q + 2) (transposeFun q c.succ)) (swapHead a a (slots a q)))
      (pantsSwapBack m (slots a q)) fun c => swapCarries (act m q c))

/-- The two newest colours become one. -/
def joinFun (q : ℕ) : Fin (q + 2) → Fin (q + 1) :=
  Fin.cases 0 id

/-- The pants of the two newest slots make one colour of theirs. -/
def ColourMap.join (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (β : m ≅ braiding a a ≫ m) (q : ℕ) : ColourMap m (q + 2) (q + 1) where
  toFun := joinFun q
  hom := pantsHead m (slots a q)
  carries := Fin.cases (motive := fun c => Carries (act m (q + 2) c)
      (act m (q + 1) (joinFun q c)) (pantsHead m (slots a q)))
    (pantsAssoc α (slots a q))
    (Fin.cases (motive := fun c => Carries (act m (q + 2) c.succ)
        (act m (q + 1) (joinFun q c.succ)) (pantsHead m (slots a q)))
      (passSelf m α β (q + 1) 0) fun c => pantsCarries m (act m q c))

/-- The cups behind a further slot. -/
def addBehind {F : slots a q ⟶ slots a q'} (h : addAll i q ≫ F ≅ addAll i q') :
    addAll i (q + 1) ≫ tensorHom (𝟙 a) F ≅ addAll i (q' + 1) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (cupHeadNat i F).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h _

/-- The cups after two slots are exchanged. -/
def addTranspose (q : ℕ) :
    addAll i (q + 2) ≫ swapHead a a (slots a q) ≅ addAll i (q + 2) :=
  α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (cupSwap i (slots a q)) ≪≫ (cupHeadNat i _).symm) ≪≫
    (α_ _ _ _).symm

variable {i} in
/-- The cups after two slots are joined. -/
def addJoin (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) (q : ℕ) :
    addAll i (q + 2) ≫ pantsHead m (slots a q) ≅ addAll i (q + 1) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ ρ_ _

end BordismPresentation.Push.Forest
