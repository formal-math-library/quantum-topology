/-
The bar complexes of the turnbacks, which are categorified projectors over every ring.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.Homology.MatFamily

/-!
# Bar complexes

The saddles `1 → e_i{1}` from the identity tangle to the turnbacks give, by stacking on top, a
coaugmentation of the functor `M ↦ ⊕ i, e_i{1} ⊗ M`.  Its coresolution `1 → G 1 → G (G 1) → ⋯` is
killed by every cap, since the saddle under a cap splits off a circle and so has a natural
retraction.  Stacking below gives in the same way a complex killed by cups, and the comparison of
the two makes the first a categorified projector.  The saddles `e_i{-1} → 1` do the same for
differentials that raise the degree.

## Main results

* `BarNatan.isCategorifiedProjector_of_cap_cup`: a complex killed by caps beside one killed by
  cups is a categorified projector.
* `BarNatan.exists_isCategorifiedProjector_chain`, `BarNatan.exists_isCategorifiedProjector_cochain`:
  over every ring and for every `n` a categorified projector with one summand in degree `0` and
  all other shifts positive, respectively negative.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {n a b c : ℕ}

variable (a) in
/-- A morphism of the tangles stacked on top, as a map of the stacking functors. -/
def stackTopMapHom {X X' : ShiftedDotted R (b + c)} (f : X ⟶ X') : stackTop a X ⟶ stackTop a X' where
  app Y := stackMap f (𝟙 Y)
  naturality {Y Y'} g := by
    change stackMap (𝟙 X) g ≫ stackMap f (𝟙 Y') = stackMap f (𝟙 Y) ≫ stackMap (𝟙 X') g
    rw [stackMap_comp, stackMap_comp, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.id_comp]

variable (c) in
/-- A morphism of the tangles stacked below, as a map of the stacking functors. -/
def stackBotMapHom {Y Y' : ShiftedDotted R (a + b)} (g : Y ⟶ Y') : stackBot c Y ⟶ stackBot c Y' where
  app X := stackMap (𝟙 X) g
  naturality {X X'} f := by
    change stackMap f (𝟙 Y) ≫ stackMap (𝟙 X') g = stackMap (𝟙 X) g ≫ stackMap f (𝟙 Y')
    rw [stackMap_comp, stackMap_comp, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.id_comp]

variable (R n) in
/-- The identity tangle without shift. -/
abbrev idObj : ShiftedDotted R (n + n) :=
  ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) 0

universe v u

/-- A retraction of the image of a map gives one after an isomorphism at its source. -/
theorem map_iso_comp_retraction {C D : Type u} [Category.{v} C] [Category.{v} D] (G : C ⥤ D)
    {A B B' : C} (e : A ≅ B) (f : B ⟶ B') {r : G.obj B' ⟶ G.obj B} (h : G.map f ≫ r = 𝟙 _) :
    G.map (e.hom ≫ f) ≫ r ≫ G.map e.inv = 𝟙 _ := by
  rw [G.map_comp, Category.assoc, reassoc_of% h, ← G.map_comp, e.hom_inv_id, G.map_id]

/-- A section of the image of a map gives one after an isomorphism at its target. -/
theorem section_comp_map_iso {C D : Type u} [Category.{v} C] [Category.{v} D] (G : C ⥤ D)
    {A B B' : C} (f : B ⟶ B') (e : A ≅ B') {s : G.obj B' ⟶ G.obj B} (h : s ≫ G.map f = 𝟙 _) :
    (G.map e.hom ≫ s) ≫ G.map (f ≫ e.inv) = 𝟙 _ := by
  rw [G.map_comp, Category.assoc, reassoc_of% h, ← G.map_comp, e.hom_inv_id, G.map_id]

section Saddles

variable {i : ℕ} (h : i + 1 < n)

/-- The smoothing of a crossing into vertical strands is the identity tangle. -/
def crossingIdIso (o : Bool) (s : ℤ) (hs : s = 0) : idObj R n ≅ crossingObj R i h o o s :=
  ShiftedDotted.isoOfDiagram _ _
    ((Smoothing.toDiagram_ofDiagram _).trans
      ((toDiagram_crossingObj i h o o s).trans (by cases o <;> rfl)).symm)
    ((Smoothing.loopCount_ofDiagram _).trans (loopCount_crossingObj i h o o s).symm)
    ((shift_crossingObj i h o o s).trans hs).symm

variable (R) in
/-- The saddle from the identity tangle to the turnback shifted by `1`. -/
def turnUp : idObj R n ⟶ crossingObj R i h false true (0 + 1) :=
  (crossingIdIso h false 0 rfl).hom ≫ crossingEdge R i h false 0

variable (R) in
/-- The saddle to the identity tangle from the turnback shifted by `-1`. -/
def turnDown : crossingObj R i h true false (-1) ⟶ idObj R n :=
  crossingEdge R i h true (-1) ≫ (crossingIdIso h true (-1 + 1) (by norm_num)).inv

/-- Under a cap the saddle into the turnback has a retraction. -/
theorem exists_cap_turnUp : ∃ ρ : stackObj (capObj R i h 0) (crossingObj R i h false true (0 + 1)) ⟶
      stackObj (capObj R i h 0) (idObj R n),
    stackMap (𝟙 (capObj R i h 0)) (turnUp R h) ≫ ρ = 𝟙 _ := by
  have hd := fun b l => stackObj_of_diagrams (P := capDiagram n i h) (l := l)
    (capObj_diagram (R := R) h 0)
    (crossingObj_diagram (R := R) h false b (bif b then 0 + 1 else 0))
  have hX := hd false 0 ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
  have hZ := hd true 1 (cupCap_comp_capDiagram h)
  obtain ⟨W, hW⟩ := exists_twoSummands_inl
    ((stackTop n (capObj R i h 0)).map (crossingEdge R i h false 0))
    ((ShiftedDotted.isSaddleHom_crossingEdge i h false 0).stackRight (capObj R i h 0)
      (capObj_diagram h 0).2 (Or.inl hX.2))
    _ hX hZ (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of])
  refine ⟨W.fst ≫ (stackTop n (capObj R i h 0)).map (crossingIdIso h false 0 rfl).inv, ?_⟩
  exact map_iso_comp_retraction (stackTop n (capObj R i h 0)) (crossingIdIso h false 0 rfl) _
    (hW ▸ W.inl_fst)

/-- Over a cup the saddle into the turnback has a retraction. -/
theorem exists_cup_turnUp : ∃ ρ : stackObj (crossingObj R i h false true (0 + 1)) (cupObj R i h 0) ⟶
      stackObj (idObj R n) (cupObj R i h 0),
    stackMap (turnUp R h) (𝟙 (cupObj R i h 0)) ≫ ρ = 𝟙 _ := by
  have hd := fun b l => stackObj_of_diagrams (P := cupDiagram n i h) (l := l)
    (crossingObj_diagram (R := R) h false b (bif b then 0 + 1 else 0))
    (cupObj_diagram (R := R) h 0)
  have hX := hd false 0 ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
  have hZ := hd true 1 (cupDiagram_comp_cupCap h)
  obtain ⟨W, hW⟩ := exists_twoSummands_inl
    ((stackBot n (cupObj R i h 0)).map (crossingEdge R i h false 0))
    ((ShiftedDotted.isSaddleHom_crossingEdge i h false 0).stackLeft (cupObj R i h 0)
      (cupObj_diagram h 0).2 (Or.inl hX.2))
    _ hX hZ (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of])
  refine ⟨W.fst ≫ (stackBot n (cupObj R i h 0)).map (crossingIdIso h false 0 rfl).inv, ?_⟩
  exact map_iso_comp_retraction (stackBot n (cupObj R i h 0)) (crossingIdIso h false 0 rfl) _
    (hW ▸ W.inl_fst)

/-- Under a cap the saddle out of the turnback has a section. -/
theorem exists_cap_turnDown : ∃ σ : stackObj (capObj R i h 0) (idObj R n) ⟶
      stackObj (capObj R i h 0) (crossingObj R i h true false (-1)),
    σ ≫ stackMap (𝟙 (capObj R i h 0)) (turnDown R h) = 𝟙 _ := by
  have hd := fun b l => stackObj_of_diagrams (P := capDiagram n i h) (l := l)
    (capObj_diagram (R := R) h 0)
    (crossingObj_diagram (R := R) h true b (bif b then -1 + 1 else -1))
  have hX := hd true 0 ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
  have hZ := hd false 1 (cupCap_comp_capDiagram h)
  obtain ⟨W, hW⟩ := exists_twoSummands_snd
    ((stackTop n (capObj R i h 0)).map (crossingEdge R i h true (-1)))
    ((ShiftedDotted.isSaddleHom_crossingEdge i h true (-1)).stackRight (capObj R i h 0)
      (capObj_diagram h 0).2 (Or.inr hX.2))
    _ hX hZ (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of])
  refine ⟨(stackTop n (capObj R i h 0)).map (crossingIdIso h true (-1 + 1) (by norm_num)).hom ≫
    W.inr, ?_⟩
  exact section_comp_map_iso (stackTop n (capObj R i h 0)) _ (crossingIdIso h true (-1 + 1) (by norm_num))
    (hW ▸ W.inr_snd)

/-- Over a cup the saddle out of the turnback has a section. -/
theorem exists_cup_turnDown : ∃ σ : stackObj (idObj R n) (cupObj R i h 0) ⟶
      stackObj (crossingObj R i h true false (-1)) (cupObj R i h 0),
    σ ≫ stackMap (turnDown R h) (𝟙 (cupObj R i h 0)) = 𝟙 _ := by
  have hd := fun b l => stackObj_of_diagrams (P := cupDiagram n i h) (l := l)
    (crossingObj_diagram (R := R) h true b (bif b then -1 + 1 else -1))
    (cupObj_diagram (R := R) h 0)
  have hX := hd true 0 ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
  have hZ := hd false 1 (cupDiagram_comp_cupCap h)
  obtain ⟨W, hW⟩ := exists_twoSummands_snd
    ((stackBot n (cupObj R i h 0)).map (crossingEdge R i h true (-1)))
    ((ShiftedDotted.isSaddleHom_crossingEdge i h true (-1)).stackLeft (cupObj R i h 0)
      (cupObj_diagram h 0).2 (Or.inr hX.2))
    _ hX hZ (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of])
  refine ⟨(stackBot n (cupObj R i h 0)).map (crossingIdIso h true (-1 + 1) (by norm_num)).hom ≫
    W.inr, ?_⟩
  exact section_comp_map_iso (stackBot n (cupObj R i h 0)) _ (crossingIdIso h true (-1 + 1) (by norm_num))
    (hW ▸ W.inr_snd)

end Saddles

section Natural

variable {i : ℕ} (h : i + 1 < n)

/-- The coaugmentation by a saddle stacked on top. -/
def turnUpTop : 𝟭 (ShiftedDotted R (n + n)) ⟶ stackTop n (crossingObj R i h false true (0 + 1)) :=
  stackTopIdIso.inv ≫ stackTopMapHom n (turnUp R h)

/-- The coaugmentation by a saddle stacked below. -/
def turnUpBot : 𝟭 (ShiftedDotted R (n + n)) ⟶ stackBot n (crossingObj R i h false true (0 + 1)) :=
  stackBotIdIso.inv ≫ stackBotMapHom n (turnUp R h)

/-- The augmentation by a saddle stacked on top. -/
def turnDownTop : stackTop n (crossingObj R i h true false (-1)) ⟶ 𝟭 (ShiftedDotted R (n + n)) :=
  stackTopMapHom n (turnDown R h) ≫ stackTopIdIso.hom

/-- The augmentation by a saddle stacked below. -/
def turnDownBot : stackBot n (crossingObj R i h true false (-1)) ⟶ 𝟭 (ShiftedDotted R (n + n)) :=
  stackBotMapHom n (turnDown R h) ≫ stackBotIdIso.hom

/-- A retraction of a stacked map carries over to the stacking functors under a fixed tangle. -/
theorem exists_natural_retraction_top (P : ShiftedDotted R (n + c)) {A : ShiftedDotted R (n + n)}
    (f : idObj R n ⟶ A) (ρ : stackObj P A ⟶ stackObj P (idObj R n))
    (hρ : stackMap (𝟙 P) f ≫ ρ = 𝟙 _) :
    ∃ r : stackTop n A ⋙ stackTop n P ⟶ stackTop n P, ∀ X,
      (stackTop n P).map ((stackTopIdIso.inv ≫ stackTopMapHom n f).app X) ≫ r.app X =
        𝟙 ((stackTop n P).obj X) := by
  refine ⟨(stackTopCompIso P A).hom ≫ stackTopMapHom n ρ ≫ (stackTopCompIso P (idObj R n)).inv ≫
    Functor.whiskerRight stackTopIdIso.hom (stackTop n P), fun X => ?_⟩
  have hn : (stackTop n P).map (stackMap f (𝟙 X)) ≫ (stackAssoc P A X).hom ≫ stackMap ρ (𝟙 X) =
      (stackAssoc P (idObj R n) X).hom := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (stackAssoc_naturality (𝟙 P) f (𝟙 X))).trans ?_)
    rw [Category.assoc, stackMap_comp, hρ, Category.comp_id, stackMap_id, Category.comp_id]
  change (stackTop n P).map (stackTopIdIso.inv.app X ≫ stackMap f (𝟙 X)) ≫
    (stackAssoc P A X).hom ≫ stackMap ρ (𝟙 X) ≫ (stackAssoc P (idObj R n) X).inv ≫
      (stackTop n P).map (stackTopIdIso.hom.app X) = _
  refine ((congrArg (· ≫ _) ((stackTop n P).map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg ((stackTop n P).map (stackTopIdIso.inv.app X) ≫ ·) ?_).trans
    (((stackTop n P).map_comp _ _).symm.trans ((congrArg (stackTop n P).map
      (stackTopIdIso.inv_hom_id_app X)).trans ((stackTop n P).map_id X)))
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hn))).trans (Iso.hom_inv_id_assoc _ _)

/-- A retraction of a stacked map carries over to the stacking functors over a fixed tangle. -/
theorem exists_natural_retraction_bot (P : ShiftedDotted R (a + n)) {A : ShiftedDotted R (n + n)}
    (f : idObj R n ⟶ A) (ρ : stackObj A P ⟶ stackObj (idObj R n) P)
    (hρ : stackMap f (𝟙 P) ≫ ρ = 𝟙 _) :
    ∃ r : stackBot n A ⋙ stackBot n P ⟶ stackBot n P, ∀ X,
      (stackBot n P).map ((stackBotIdIso.inv ≫ stackBotMapHom n f).app X) ≫ r.app X =
        𝟙 ((stackBot n P).obj X) := by
  refine ⟨(stackBotCompIso A P).hom ≫ stackBotMapHom n ρ ≫ (stackBotCompIso (idObj R n) P).inv ≫
    Functor.whiskerRight stackBotIdIso.hom (stackBot n P), fun X => ?_⟩
  have hn : (stackBot n P).map (stackMap (𝟙 X) f) ≫ (stackAssoc X A P).inv ≫ stackMap (𝟙 X) ρ =
      (stackAssoc X (idObj R n) P).inv := by
    have e := stackAssoc_naturality (𝟙 X) f (𝟙 P)
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans ?_)
    rw [Category.assoc, stackMap_comp, hρ, Category.comp_id, stackMap_id, Category.comp_id]
  change (stackBot n P).map (stackBotIdIso.inv.app X ≫ stackMap (𝟙 X) f) ≫
    (stackAssoc X A P).inv ≫ stackMap (𝟙 X) ρ ≫ (stackAssoc X (idObj R n) P).hom ≫
      (stackBot n P).map (stackBotIdIso.hom.app X) = _
  refine ((congrArg (· ≫ _) ((stackBot n P).map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg ((stackBot n P).map (stackBotIdIso.inv.app X) ≫ ·) ?_).trans
    (((stackBot n P).map_comp _ _).symm.trans ((congrArg (stackBot n P).map
      (stackBotIdIso.inv_hom_id_app X)).trans ((stackBot n P).map_id X)))
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hn))).trans (Iso.inv_hom_id_assoc _ _)

/-- A section of a stacked map carries over to the stacking functors under a fixed tangle. -/
theorem exists_natural_section_top (P : ShiftedDotted R (n + c)) {A : ShiftedDotted R (n + n)}
    (f : A ⟶ idObj R n) (σ : stackObj P (idObj R n) ⟶ stackObj P A)
    (hσ : σ ≫ stackMap (𝟙 P) f = 𝟙 _) :
    ∃ t : stackTop n P ⟶ stackTop n A ⋙ stackTop n P, ∀ X,
      t.app X ≫ (stackTop n P).map ((stackTopMapHom n f ≫ stackTopIdIso.hom).app X) =
        𝟙 ((stackTop n P).obj X) := by
  refine ⟨Functor.whiskerRight stackTopIdIso.inv (stackTop n P) ≫
    (stackTopCompIso P (idObj R n)).hom ≫ stackTopMapHom n σ ≫ (stackTopCompIso P A).inv,
    fun X => ?_⟩
  have hn : stackMap σ (𝟙 X) ≫ (stackAssoc P A X).inv ≫ (stackTop n P).map (stackMap f (𝟙 X)) =
      (stackAssoc P (idObj R n) X).inv := by
    have e := stackAssoc_naturality (𝟙 P) f (𝟙 X)
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [← Category.assoc, stackMap_comp, hσ, Category.comp_id, stackMap_id, Category.id_comp]
  change ((stackTop n P).map (stackTopIdIso.inv.app X) ≫ (stackAssoc P (idObj R n) X).hom ≫
      stackMap σ (𝟙 X) ≫ (stackAssoc P A X).inv) ≫
    (stackTop n P).map (stackMap f (𝟙 X) ≫ stackTopIdIso.hom.app X) = _
  refine (congrArg (_ ≫ ·) ((stackTop n P).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg
    ((stackTop n P).map (stackTopIdIso.inv.app X) ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg ((stackAssoc P (idObj R n) X).hom ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn))))).trans
        (Iso.hom_inv_id_assoc _ _)))).trans ?_)
  exact ((stackTop n P).map_comp _ _).symm.trans ((congrArg (stackTop n P).map
      (stackTopIdIso.inv_hom_id_app X)).trans ((stackTop n P).map_id X))

/-- A section of a stacked map carries over to the stacking functors over a fixed tangle. -/
theorem exists_natural_section_bot (P : ShiftedDotted R (a + n)) {A : ShiftedDotted R (n + n)}
    (f : A ⟶ idObj R n) (σ : stackObj (idObj R n) P ⟶ stackObj A P)
    (hσ : σ ≫ stackMap f (𝟙 P) = 𝟙 _) :
    ∃ t : stackBot n P ⟶ stackBot n A ⋙ stackBot n P, ∀ X,
      t.app X ≫ (stackBot n P).map ((stackBotMapHom n f ≫ stackBotIdIso.hom).app X) =
        𝟙 ((stackBot n P).obj X) := by
  refine ⟨Functor.whiskerRight stackBotIdIso.inv (stackBot n P) ≫
    (stackBotCompIso (idObj R n) P).hom ≫ stackBotMapHom n σ ≫ (stackBotCompIso A P).inv,
    fun X => ?_⟩
  have hn : stackMap (𝟙 X) σ ≫ (stackAssoc X A P).hom ≫ (stackBot n P).map (stackMap (𝟙 X) f) =
      (stackAssoc X (idObj R n) P).hom := by
    refine (congrArg (_ ≫ ·) (stackAssoc_naturality (𝟙 X) f (𝟙 P)).symm).trans ?_
    rw [← Category.assoc, stackMap_comp, hσ, Category.comp_id, stackMap_id, Category.id_comp]
  change ((stackBot n P).map (stackBotIdIso.inv.app X) ≫ (stackAssoc X (idObj R n) P).inv ≫
      stackMap (𝟙 X) σ ≫ (stackAssoc X A P).hom) ≫
    (stackBot n P).map (stackMap (𝟙 X) f ≫ stackBotIdIso.hom.app X) = _
  refine (congrArg (_ ≫ ·) ((stackBot n P).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg
    ((stackBot n P).map (stackBotIdIso.inv.app X) ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg ((stackAssoc X (idObj R n) P).inv ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn))))).trans
        (Iso.inv_hom_id_assoc _ _)))).trans ?_)
  exact ((stackBot n P).map_comp _ _).symm.trans ((congrArg (stackBot n P).map
      (stackBotIdIso.inv_hom_id_app X)).trans ((stackBot n P).map_id X))

end Natural

section Assembly

open AugmentedResolution (degreeObj chain cochain)
open Mat_ (familyFunctor familyAug familyCoaug)

variable {o b : Bool} {s : ℤ}

/-- The other smoothing of a crossing turns back. -/
theorem hasTurnback_crossingObj {i : ℕ} (h : i + 1 < n) (hob : (o == b) = false) :
    HasTurnback (crossingObj R i h o b s).smoothing.toDiagram := by
  rw [toDiagram_crossingObj]
  refine Or.inl ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, ?_⟩
  rw [show crossingDiagram i h o b = Diagram.cupCap i h by rw [crossingDiagram, hob]; rfl]
  simp [Diagram.cupCap, TemperleyLiebB.cupCapPartner]

/-- The turnback of a crossing stacked on top turns back and adds its shift. -/
theorem crossingObj_stackTop {i : ℕ} (h : i + 1 < n) (hob : (o == b) = false)
    (X : ShiftedDotted R (n + n)) :
    ((stackTop n (crossingObj R i h o b s)).obj X).shift = s + X.shift ∧
      HasTurnback ((stackTop n (crossingObj R i h o b s)).obj X).smoothing.toDiagram := by
  refine ⟨?_, hasTurnback_stackObj_of_left _ X (hasTurnback_crossingObj h hob)⟩
  exact (shift_stackObj _ X).trans (congrArg (· + X.shift) (shift_crossingObj i h o b s))

/-- The turnback of a crossing stacked below turns back and adds its shift. -/
theorem crossingObj_stackBot {i : ℕ} (h : i + 1 < n) (hob : (o == b) = false)
    (X : ShiftedDotted R (n + n)) :
    ((stackBot n (crossingObj R i h o b s)).obj X).shift = s + X.shift ∧
      HasTurnback ((stackBot n (crossingObj R i h o b s)).obj X).smoothing.toDiagram := by
  refine ⟨?_, hasTurnback_stackObj_of_right X _ (hasTurnback_crossingObj h hob)⟩
  exact ((shift_stackObj X _).trans (congrArg (X.shift + ·) (shift_crossingObj i h o b s))).trans
    (add_comm _ _)

variable (R n) in
/-- The empty formal sum. -/
abbrev emptySum : Mat_ (ShiftedDotted R (n + n)) := ⟨Fin 0, fun i => i.elim0⟩

/-- The summands of a bar complex: the identity in degree `0`, and in degree `-k` turnbacks with
shift `k` times that of one letter. -/
theorem bar_summands {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → ShiftedDotted R (n + n) ⥤ ShiftedDotted R (n + n)) [∀ i, (F i).Additive] (e : ℤ)
    (hF : ∀ i X, ((F i).obj X).shift = e + X.shift ∧ HasTurnback ((F i).obj X).smoothing.toDiagram)
    {sh : ComplexShape ℤ} (K : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh)
    (hK : K.X = degreeObj (familyFunctor F) ((Mat_.embedding _).obj (idObj R n)) (emptySum R n)) :
    (∀ p, 0 < p → IsZero (K.X p)) ∧ Subsingleton (K.X 0).ι ∧
      (∃ z : (K.X 0).ι, ((K.X 0).X z).shift = 0 ∧ IsIdentityTangle ((K.X 0).X z) ∧
        ∀ y : Σ p, (K.X p).ι, y ≠ ⟨0, z⟩ →
          HasTurnback ((K.X y.1).X y.2).smoothing.toDiagram) ∧
      ∀ y : Σ p, (K.X p).ι, y.1 ≠ 0 → ((K.X y.1).X y.2).shift = -y.1 * e := by
  rw [hK]
  have key := Mat_.power_induction F ((Mat_.embedding _).obj (idObj R n))
    (fun k X => X.shift = k * e ∧ (k ≠ 0 → HasTurnback X.smoothing.toDiagram))
    (fun a => ⟨(zero_mul e).symm, fun h => absurd rfl h⟩)
    (fun k i X hX => ⟨by rw [(hF i X).1, hX.1]; push_cast; ring, fun _ => (hF i X).2⟩)
  have hneg : ∀ y : Σ p, (degreeObj (familyFunctor F) ((Mat_.embedding _).obj (idObj R n))
      (emptySum R n) p).ι, y.1 ≠ 0 →
      ((degreeObj (familyFunctor F) _ (emptySum R n) y.1).X y.2).shift = -y.1 * e ∧
        HasTurnback ((degreeObj (familyFunctor F) _ (emptySum R n) y.1).X
          y.2).smoothing.toDiagram := by
    rintro ⟨p, y⟩ hp
    match p, y, hp with
    | Int.ofNat 0, _, hp => exact absurd rfl hp
    | Int.ofNat (_ + 1), y, _ => exact y.elim0
    | Int.negSucc k, y, _ =>
      refine ⟨(key (k + 1) y).1.trans ?_, (key (k + 1) y).2 (Nat.succ_ne_zero k)⟩
      rw [Int.neg_negSucc]
  refine ⟨fun p hp => ?_, ?_, ⟨PUnit.unit, rfl, ⟨Smoothing.toDiagram_ofDiagram _,
    Smoothing.loopCount_ofDiagram _⟩, fun y hy => (hneg y fun hp => hy ?_).2⟩,
    fun y hy => (hneg y hy).1⟩
  · match p, hp with
    | Int.ofNat (_ + 1), _ => exact isZero_mat_of_isEmpty (emptySum R n)
  · exact inferInstanceAs (Subsingleton PUnit)
  · obtain ⟨p, y⟩ := y
    subst hp
    rfl

/-- A bar complex has no summand in positive degrees. -/
theorem bar_summand_elim {F : Mat_ (ShiftedDotted R (n + n)) ⥤ Mat_ (ShiftedDotted R (n + n))}
    {I₀ : Mat_ (ShiftedDotted R (n + n))} {sh : ComplexShape ℤ}
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh)
    (hK : K.X = degreeObj F I₀ (emptySum R n)) {p : ℤ} (hp : 0 < p) (y : (K.X p).ι) : False := by
  rw [hK] at y
  match p, hp, y with
  | Int.ofNat (_ + 1), _, y => exact y.elim0

/-- A complex with the same homotopy type as one killed by cups is killed by cups. -/
theorem cup_contractible_of_homotopyEquiv {sh : ComplexShape ℤ} (hc : StepsByOne sh)
    {K L : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh} (hK : boundedAbove K)
    (hL : boundedAbove L) (e : Nonempty (HomotopyEquiv L K)) (O : Smoothing (n - 2 + n))
    (h : IsContractibleComplex (stackComplex hc L (diagramComplex R sh O) hL
      (boundedAbove_diagramComplex R sh O))) :
    IsContractibleComplex (stackComplex hc K (diagramComplex R sh O) hK
      (boundedAbove_diagramComplex R sh O)) := by
  obtain ⟨H⟩ := h
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (hc := hc) (hX := hL)
    (hY := boundedAbove_diagramComplex R sh O) hK (boundedAbove_diagramComplex R sh O) e
    ⟨HomotopyEquiv.refl _⟩
  exact ((HomologicalComplex.IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
    E).nonempty_homotopy

/-- A complex killed by caps, with shifts of the sign of a projector, next to one killed by cups,
both with the identity once in degree `0` and turnbacks elsewhere, is a categorified projector. -/
theorem isCategorifiedProjector_of_cap_cup {sh : ComplexShape ℤ} (hc : StepsByOne sh)
    {A B : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh}
    (hA : ∀ p, 0 < p → IsZero (A.X p)) (hB : ∀ p, 0 < p → IsZero (B.X p))
    (hidA : ∃ z : (A.X 0).ι, ((A.X 0).X z).shift = 0 ∧ IsIdentityTangle ((A.X 0).X z) ∧
      ∀ y : Σ p, (A.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((A.X y.1).X y.2).smoothing.toDiagram)
    (hidB : ∃ z : (B.X 0).ι, ((B.X 0).X z).shift = 0 ∧ IsIdentityTangle ((B.X 0).X z) ∧
      ∀ y : Σ p, (B.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((B.X y.1).X y.2).smoothing.toDiagram)
    (hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc (diagramComplex R sh (Smoothing.ofDiagram (capDiagram n i h))) A
        (boundedAbove_diagramComplex R sh _) ⟨0, hA⟩))
    (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc B (diagramComplex R sh (Smoothing.ofDiagram (cupDiagram n i h)))
        ⟨0, hB⟩ (boundedAbove_diagramComplex R sh _))) (hsub : Subsingleton (A.X 0).ι)
    (hsign : ∀ y : Σ p, (A.X p).ι, y.1 ≠ 0 →
      (sh.Rel 0 (-1) → 0 ≤ ((A.X y.1).X y.2).shift) ∧
        (sh.Rel (-1) 0 → ((A.X y.1).X y.2).shift ≤ 0)) :
    IsCategorifiedProjector hc A := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_cap_cup hc hA hB hidA hidB hcap hcup
  obtain ⟨z, hz⟩ := hidA
  have hzero : ∀ y : Σ p, (A.X p).ι, y.1 = 0 → ((A.X y.1).X y.2).shift = 0 := by
    rintro ⟨_, y⟩ rfl
    rw [hsub.elim y z]
    exact hz.1
  exact ⟨hA, hsub, ⟨⟨0, z⟩, rfl, hz⟩,
    fun h y => (em (y.1 = 0)).elim (fun h0 => (hzero y h0).ge) fun h0 => (hsign y h0).1 h,
    fun h y => (em (y.1 = 0)).elim (fun h0 => (hzero y h0).le) fun h0 => (hsign y h0).2 h,
    hcap, fun i h => cup_contractible_of_homotopyEquiv _ _ ⟨0, hB⟩ ⟨e.symm⟩ _ (hcup i h)⟩

variable (R n)

/-- **A categorified projector for differentials that lower the degree**, with the identity as
its only summand in degree `0` and positive shifts elsewhere. -/
theorem exists_isCategorifiedProjector_chain :
    ∃ P : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
      IsCategorifiedProjector (Or.inr rfl) P ∧ Subsingleton (P.X 0).ι ∧
        ∀ x : Σ p, (P.X p).ι, x.1 ≠ 0 → 0 < ((P.X x.1).X x.2).shift := by
  have hi : ∀ i : Fin (n - 1), (i : ℕ) + 1 < n := fun i => by omega
  let I₀ := (Mat_.embedding _).obj (idObj R n)
  let PL := chain I₀ (emptySum R n) (familyCoaug
    (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) false true (0 + 1)))
    fun i => turnUpTop (hi i))
  let PR := chain I₀ (emptySum R n) (familyCoaug
    (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) false true (0 + 1)))
    fun i => turnUpBot (hi i))
  obtain ⟨hLpos, hLsub, hLid, hLsh⟩ := bar_summands
    (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) false true (0 + 1))) (0 + 1)
    (fun i => crossingObj_stackTop (hi i) rfl) PL rfl
  obtain ⟨hRpos, -, hRid, -⟩ := bar_summands
    (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) false true (0 + 1))) (0 + 1)
    (fun i => crossingObj_stackBot (hi i) rfl) PR rfl
  have hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex (Or.inr rfl)
        (diagramComplex R _ (Smoothing.ofDiagram (capDiagram n i h))) PL
        (boundedAbove_diagramComplex R _ _) ⟨0, hLpos⟩) := fun i h => by
    obtain ⟨ρ, hρ⟩ := exists_cap_turnUp (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_retraction_top (capObj R i h 0) (turnUp R h) ρ hρ
    have hcon := Mat_.isContractibleOn_familyChain (k := (⟨i, by omega⟩ : Fin (n - 1)))
      (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) false true (0 + 1)))
      (stackTop n (capObj R i h 0)) (fun i => turnUpTop (hi i)) r hr I₀ _
      (isZero_mat_of_isEmpty (emptySum R n))
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top (Or.inr rfl)
      (Smoothing.ofDiagram (capDiagram n i h)) PL (boundedAbove_diagramComplex R _ _) ⟨0, hLpos⟩
    exact (hcon.of_homotopyEquiv (HomotopyEquiv.ofIso col.symm)).nonempty_homotopy
  have hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex (Or.inr rfl) PR
        (diagramComplex R _ (Smoothing.ofDiagram (cupDiagram n i h))) ⟨0, hRpos⟩
        (boundedAbove_diagramComplex R _ _)) := fun i h => by
    obtain ⟨ρ, hρ⟩ := exists_cup_turnUp (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_retraction_bot (cupObj R i h 0) (turnUp R h) ρ hρ
    have hcon := Mat_.isContractibleOn_familyChain (k := (⟨i, by omega⟩ : Fin (n - 1)))
      (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) false true (0 + 1)))
      (stackBot n (cupObj R i h 0)) (fun i => turnUpBot (hi i)) r hr I₀ _
      (isZero_mat_of_isEmpty (emptySum R n))
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_bot (Or.inr rfl)
      (Smoothing.ofDiagram (cupDiagram n i h)) PR ⟨0, hRpos⟩ (boundedAbove_diagramComplex R _ _)
    exact (hcon.of_homotopyEquiv (HomotopyEquiv.ofIso col.symm)).nonempty_homotopy
  have hsh : ∀ x : Σ p, (PL.X p).ι, x.1 ≠ 0 → 0 < ((PL.X x.1).X x.2).shift := fun x hx => by
    rw [hLsh x hx]
    have : x.1 < 0 := (lt_or_gt_of_ne hx).resolve_right fun hp =>
      (bar_summand_elim PL rfl hp x.2).elim
    omega
  exact ⟨PL, isCategorifiedProjector_of_cap_cup _ hLpos hRpos hLid hRid hcap hcup hLsub
    fun x hx => ⟨fun _ => (hsh x hx).le, fun h => absurd h (by simp)⟩, hLsub, hsh⟩

/-- **A categorified projector for differentials that raise the degree**, with the identity as
its only summand in degree `0` and negative shifts elsewhere. -/
theorem exists_isCategorifiedProjector_cochain :
    ∃ P : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
      IsCategorifiedProjector (Or.inl rfl) P ∧ Subsingleton (P.X 0).ι ∧
        ∀ x : Σ p, (P.X p).ι, x.1 ≠ 0 → ((P.X x.1).X x.2).shift < 0 := by
  have hi : ∀ i : Fin (n - 1), (i : ℕ) + 1 < n := fun i => by omega
  let I₀ := (Mat_.embedding _).obj (idObj R n)
  let PL := cochain I₀ (emptySum R n) (familyAug
    (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) true false (-1)))
    fun i => turnDownTop (hi i))
  let PR := cochain I₀ (emptySum R n) (familyAug
    (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) true false (-1)))
    fun i => turnDownBot (hi i))
  obtain ⟨hLpos, hLsub, hLid, hLsh⟩ := bar_summands
    (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) true false (-1))) (-1)
    (fun i => crossingObj_stackTop (hi i) rfl) PL rfl
  obtain ⟨hRpos, -, hRid, -⟩ := bar_summands
    (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) true false (-1))) (-1)
    (fun i => crossingObj_stackBot (hi i) rfl) PR rfl
  have hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex (Or.inl rfl)
        (diagramComplex R _ (Smoothing.ofDiagram (capDiagram n i h))) PL
        (boundedAbove_diagramComplex R _ _) ⟨0, hLpos⟩) := fun i h => by
    obtain ⟨ρ, hρ⟩ := exists_cap_turnDown (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_section_top (capObj R i h 0) (turnDown R h) ρ hρ
    have hcon := Mat_.isContractibleOn_familyCochain (k := (⟨i, by omega⟩ : Fin (n - 1)))
      (fun i : Fin (n - 1) => stackTop n (crossingObj R i (hi i) true false (-1)))
      (stackTop n (capObj R i h 0)) (fun i => turnDownTop (hi i)) r hr I₀ _
      (isZero_mat_of_isEmpty (emptySum R n))
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top (Or.inl rfl)
      (Smoothing.ofDiagram (capDiagram n i h)) PL (boundedAbove_diagramComplex R _ _) ⟨0, hLpos⟩
    exact (hcon.of_homotopyEquiv (HomotopyEquiv.ofIso col.symm)).nonempty_homotopy
  have hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex (Or.inl rfl) PR
        (diagramComplex R _ (Smoothing.ofDiagram (cupDiagram n i h))) ⟨0, hRpos⟩
        (boundedAbove_diagramComplex R _ _)) := fun i h => by
    obtain ⟨ρ, hρ⟩ := exists_cup_turnDown (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_section_bot (cupObj R i h 0) (turnDown R h) ρ hρ
    have hcon := Mat_.isContractibleOn_familyCochain (k := (⟨i, by omega⟩ : Fin (n - 1)))
      (fun i : Fin (n - 1) => stackBot n (crossingObj R i (hi i) true false (-1)))
      (stackBot n (cupObj R i h 0)) (fun i => turnDownBot (hi i)) r hr I₀ _
      (isZero_mat_of_isEmpty (emptySum R n))
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_bot (Or.inl rfl)
      (Smoothing.ofDiagram (cupDiagram n i h)) PR ⟨0, hRpos⟩ (boundedAbove_diagramComplex R _ _)
    exact (hcon.of_homotopyEquiv (HomotopyEquiv.ofIso col.symm)).nonempty_homotopy
  have hsh : ∀ x : Σ p, (PL.X p).ι, x.1 ≠ 0 → ((PL.X x.1).X x.2).shift < 0 := fun x hx => by
    rw [hLsh x hx]
    have : x.1 < 0 := (lt_or_gt_of_ne hx).resolve_right fun hp =>
      (bar_summand_elim PL rfl hp x.2).elim
    omega
  exact ⟨PL, isCategorifiedProjector_of_cap_cup _ hLpos hRpos hLid hRid hcap hcup hLsub
    fun x hx => ⟨fun h => absurd h (by simp), fun _ => (hsh x hx).le⟩, hLsub, hsh⟩

end Assembly

end BarNatan

end
