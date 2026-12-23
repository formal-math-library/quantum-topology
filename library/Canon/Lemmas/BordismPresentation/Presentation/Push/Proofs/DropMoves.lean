/-
Forward composites as single maps of colours with a cell between dropped colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPasses

/-!
# Forward composites as single pushes

A map of colours with a cell forward between the dropped colours pushes states along any pairs.
Such maps compose, and composites of pushes along moves of colours are pushes along their
composites.  A map keeps births when it pushes the births of all colours to the births of all
colours; composites and maps behind a slot keep them when the maps do, and so does a birth.

## Main definitions

* `Push.DropMove`, with `DropMove.comp`, `DropMove.behind`, `DropMove.push`.
* `Push.births`, `Push.DropMove.KeepsBirths`, `Push.DropMove.IsGood`.

## Main results

* `Push.DropMove.push_comp`: pushes along two maps are the push along their composite.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Z₀ x y z I : B}

/-- Passages of two factors along two 1-cells, with the passage along their composite. -/
theorem pairPasses_comp {Pa P : x ⟶ x} {Pb P' : y ⟶ y} {Pc P'' : z ⟶ z} {F : x ⟶ y} {G : y ⟶ z}
    (f : F ≫ Pb ≅ Pa ≫ F) (g : G ≫ Pc ≅ Pb ≫ G) (f' : F ≫ P' ≅ P ≫ F)
    (g' : G ≫ P'' ≅ P' ≫ G) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (BicatSquare.comp f g) P'' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso Pa (α_ _ _ _ ≪≫ whiskerLeftIso F g' ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso f' G ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso F ((α_ _ _ _).symm ≪≫ whiskerRightIso g P'' ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso Pb g' ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso f P' ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso Pa f' ≪≫ (α_ _ _ _).symm) G ≪≫ α_ _ _ _ := by
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 ((F ≫ G) ≫ Pc ≫ P'') ⊗≫ F ◁ g.hom ▷ P'' ⊗≫
          (f.hom ▷ (G ≫ P'') ≫ (Pa ≫ F) ◁ g'.hom) ⊗≫ Pa ◁ f'.hom ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Two cells pushed one after the other along a factor carried past. -/
theorem push_push {O : Z₀ ⟶ x} {O' : Z₀ ⟶ y} {O'' : Z₀ ⟶ z} {F : x ⟶ y} {G : y ⟶ z} {P : x ⟶ x}
    {Q : y ⟶ y} {R : z ⟶ z} {e : x ⟶ I} {e' : y ⟶ I} {e'' : z ⟶ I} (h : O ≫ F ≅ O')
    (k : O' ≫ G ≅ O'') (d : e ⟶ F ≫ e') (d' : e' ⟶ G ≫ e'') (f : F ≫ Q ≅ P ≫ F)
    (g : G ≫ R ≅ Q ≫ G) :
    O ◁ P ◁ (d ≫ F ◁ d' ≫ (α_ _ _ _).inv) ≫ O ◁ ((α_ _ _ _).inv ≫
        (α_ F G R ≪≫ whiskerLeftIso F g ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso f G ≪≫
          α_ _ _ _).inv ▷ e'' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso h G ≪≫ k).hom ▷ (R ≫ e'') =
      (O ◁ P ◁ d ≫ (whiskerLeftIso O ((α_ _ _ _).symm ≪≫ whiskerRightIso f.symm e' ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h (Q ≫ e')).hom) ≫
        O' ◁ Q ◁ d' ≫ (whiskerLeftIso O' ((α_ _ _ _).symm ≪≫ whiskerRightIso g.symm e'' ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso k (R ≫ e'')).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 (O ≫ P ≫ e) ⊗≫ O ◁ P ◁ d ⊗≫ O ◁ ((P ≫ F) ◁ d' ≫ f.inv ▷ (G ≫ e'')) ⊗≫
          O ◁ F ◁ g.inv ▷ e'' ⊗≫ h.hom ▷ G ▷ (R ≫ e'') ⊗≫ k.hom ▷ (R ≫ e'') := by bicategory
    _ = 𝟙 (O ≫ P ≫ e) ⊗≫ O ◁ P ◁ d ⊗≫ O ◁ f.inv ▷ e' ⊗≫
          ((O ≫ F) ◁ (Q ◁ d' ≫ (α_ _ _ _).inv ≫ g.inv ▷ e'' ≫ (α_ _ _ _).hom) ≫
            h.hom ▷ (G ≫ R ≫ e'')) ⊗≫ k.hom ▷ (R ≫ e'') := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Cells from births followed along two 1-cells. -/
theorem zero_comp {O : Z₀ ⟶ x} {O' : Z₀ ⟶ y} {O'' : Z₀ ⟶ z} {F : x ⟶ y} {G : y ⟶ z}
    {e : x ⟶ I} {e' : y ⟶ I} {e'' : z ⟶ I} (h : O ≫ F ≅ O') (k : O' ≫ G ≅ O'')
    (d : e ⟶ F ≫ e') (d' : e' ⟶ G ≫ e'') :
    O ◁ (d ≫ F ◁ d' ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso h G ≪≫ k).hom ▷ e'' =
      (O ◁ d ≫ (α_ _ _ _).inv ≫ h.hom ▷ e') ≫ O' ◁ d' ≫ (α_ _ _ _).inv ≫ k.hom ▷ e'' := by
  dsimp [whiskerRightIso]
  calc
    _ = 𝟙 (O ≫ e) ⊗≫ O ◁ d ⊗≫ ((O ≫ F) ◁ d' ≫ h.hom ▷ (G ≫ e'')) ⊗≫ k.hom ▷ e'' := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A born cell followed by a cell behind a slot is the cell followed by the born cell. -/
theorem born_behind {O : Z₀ ⟶ x} {O' : Z₀ ⟶ y} {F : x ⟶ y} {x₁ y₁ : B} {H : x ⟶ x₁} {K : x₁ ⟶ x}
    {H' : y ⟶ y₁} {K' : y₁ ⟶ y} {F₁ : x₁ ⟶ y₁} {e : x ⟶ I} {e' : y ⟶ I}
    (U : BicatSquare H H' F F₁) (C : BicatSquare K K' F₁ F) (h : O ≫ F ≅ O') (d : e ⟶ F ≫ e')
    (b : 𝟙 x ⟶ H ≫ K) (b' : 𝟙 y ⟶ H' ≫ K')
    (hn : F ◁ b' ≫ (BicatSquare.paste U C).hom = (BicatSquare.id F).hom ≫ b ▷ F) :
    O ◁ ((λ_ e).inv ≫ b ▷ e ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (O ≫ H) ◁ (K ◁ d ≫ (α_ _ _ _).inv ≫ C.inv ▷ e' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          (α_ _ _ _ ≪≫ whiskerLeftIso O U.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso h H').hom ▷ (K' ≫ e') =
      (O ◁ d ≫ (α_ _ _ _).inv ≫ h.hom ▷ e') ≫
        O' ◁ ((λ_ e').inv ≫ b' ▷ e' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hn
  have hn' : b ▷ F ⊗≫ H ◁ C.inv ⊗≫ U.inv ▷ K' = 𝟙 (𝟙 x ≫ F) ⊗≫ F ◁ b' ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 (𝟙 x ≫ F) ⊗≫ (((ρ_ F).hom ≫ (λ_ F).inv) ≫ b ▷ F) ⊗≫ H ◁ C.inv ⊗≫ U.inv ▷ K' := by
        bicategory
      _ = 𝟙 (𝟙 x ≫ F) ⊗≫ F ◁ b' ⊗≫ U.hom ▷ K' ⊗≫ H ◁ (C.hom ≫ C.inv) ⊗≫ U.inv ▷ K' := by
        rw [← hn]; bicategory
      _ = 𝟙 (𝟙 x ≫ F) ⊗≫ F ◁ b' ⊗≫ (U.hom ≫ U.inv) ▷ K' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 (O ≫ e) ⊗≫ O ◁ (b ▷ e ≫ (H ≫ K) ◁ d) ⊗≫ O ◁ H ◁ C.inv ▷ e' ⊗≫
          O ◁ U.inv ▷ (K' ≫ e') ⊗≫ h.hom ▷ H' ▷ (K' ≫ e') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 (O ≫ e) ⊗≫ O ◁ d ⊗≫ O ◁ (b ▷ F ⊗≫ H ◁ C.inv ⊗≫ U.inv ▷ K') ▷ e' ⊗≫
          h.hom ▷ H' ▷ (K' ≫ e') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 (O ≫ e) ⊗≫ O ◁ d ⊗≫ ((O ≫ F) ◁ (b' ▷ e') ≫ h.hom ▷ ((H' ≫ K') ≫ e')) ⊗≫ 𝟙 _ := by
      rw [hn']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A map of colours with a cell forward between the dropped colours. -/
structure DropMove (q r : ℕ) where
  /-- The map of colours. -/
  map : ColourMap D q r
  /-- It keeps the added colours. -/
  cups : Forest.addAll D.unit q ≫ map.hom ≅ Forest.addAll D.unit r
  /-- The cell forward. -/
  drop : Forest.dropAll D.counit q ⟶ map.hom ≫ Forest.dropAll D.counit r

/-- The identity. -/
def DropMove.id (q : ℕ) : DropMove D q q where
  map := Forest.ColourMap.id q
  cups := ρ_ _
  drop := (λ_ _).inv

variable {D} {q r s : ℕ}

/-- One map after another. -/
def DropMove.comp (T : DropMove D q r) (U : DropMove D r s) : DropMove D q s where
  map := T.map.comp U.map
  cups := (α_ _ _ _).symm ≪≫ whiskerRightIso T.cups _ ≪≫ U.cups
  drop := T.drop ≫ T.map.hom ◁ U.drop ≫ (α_ _ _ _).inv

/-- A map behind a further slot. -/
def DropMove.behind (T : DropMove D q r) : DropMove D (q + 1) (r + 1) where
  map := T.map.behind
  cups := Forest.addBehind D.unit T.cups
  drop := Forest.capHead D.counit (Forest.slots D.obj q) ◁ T.drop ≫ (α_ _ _ _).inv ≫
    (Forest.capHeadNat D.counit T.map.hom).inv ▷ _ ≫ (α_ _ _ _).hom

/-- The map of a move given by a comparison of dropped colours. -/
def DropMove.ofMove (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r) : DropMove D q r :=
  ⟨F, h, d⟩

/-- The push along a map at a state. -/
abbrev DropMove.push (T : DropMove D q r) {L : List PUnit.{u + 1}} (c : NestColouring q L)
    (ps : List (Fin q × Fin q)) :
    (⟨q, c, ps⟩ : State L).value D ⟶ (T.map.mapState c ps).value D :=
  T.map.pushCell T.cups c ps T.drop

/-- The push of a move given by a comparison of dropped colours is that of its map. -/
theorem ofDrop_push (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    (d' : F.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q)
    (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}} (c : NestColouring q L) :
    (TailMove.ofDrop D F h d d' ps).push c = (DropMove.ofMove F h d).push c ps := by
  dsimp [TailMove.push, TailMove.ofDrop, DropMove.ofMove, DropMove.push, ColourMap.pushCell,
    ColourMap.pushIso, ColourMap.mapState, State.value, tail, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A composite passes pairs by the two passages. -/
theorem pairsNat_comp (F : ColourMap D q r) (G : ColourMap D r s) :
    ∀ ps : List (Fin q × Fin q),
      (⟨ColourMap.mapPairs (F.comp G) ps, ColourMap.pairsNat (F.comp G) ps⟩ :
        Σ l : List (Fin s × Fin s),
          (F.hom ≫ G.hom) ≫ pairsRun D l ≅ pairsRun D ps ≫ F.hom ≫ G.hom) =
        ⟨G.mapPairs (F.mapPairs ps), α_ _ _ _ ≪≫
          whiskerLeftIso _ (G.pairsNat (F.mapPairs ps)) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (F.pairsNat ps) _ ≪≫ α_ _ _ _⟩
  | [] => by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    change ((ρ_ (F.hom ≫ G.hom)) ≪≫ (λ_ _).symm).hom = (α_ _ _ _ ≪≫
      whiskerLeftIso _ (ρ_ G.hom ≪≫ (λ_ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (ρ_ F.hom ≪≫ (λ_ _).symm) _ ≪≫ α_ _ _ _).hom
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  | p :: ps => by
    let step : (Σ l : List (Fin s × Fin s),
        (F.hom ≫ G.hom) ≫ pairsRun D l ≅ pairsRun D ps ≫ F.hom ≫ G.hom) →
        Σ l : List (Fin s × Fin s),
          (F.hom ≫ G.hom) ≫ pairsRun D l ≅ pairsRun D (p :: ps) ≫ F.hom ≫ G.hom :=
      fun z => ⟨((F.comp G).toFun p.1, (F.comp G).toFun p.2) :: z.1,
        (α_ _ _ _).symm ≪≫ whiskerRightIso (ColourMap.pairNat (F.comp G) p.1 p.2) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ z.2 ≪≫ (α_ _ _ _).symm⟩
    refine (congrArg step (pairsNat_comp F G ps)).trans (Sigma.ext rfl (heq_of_eq ?_))
    have hp : ColourMap.pairNat (F.comp G) p.1 p.2 = BicatSquare.comp (F.pairNat p.1 p.2)
        (G.pairNat (F.toFun p.1) (F.toFun p.2)) :=
      pairPass_comp D (F.carries p.1) (F.carries p.2) (G.carries _) (G.carries _)
    dsimp only [step]
    rw [hp]
    exact pairPasses_comp (F.pairNat p.1 p.2) (G.pairNat (F.toFun p.1) (F.toFun p.2))
      (F.pairsNat ps) (G.pairsNat (F.mapPairs ps))

/-- Pushes without letters along two maps are the push along their composite. -/
theorem DropMove.push_comp (T : DropMove D q r) (U : DropMove D r s)
    (ps : List (Fin q × Fin q)) :
    (⟨(T.comp U).map.mapPairs ps, (T.comp U).push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps⟩ :
        Σ l : List (Fin s × Fin s), (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
          (⟨s, PUnit.unit, l⟩ : State.{u} []).value D) =
      ⟨U.map.mapPairs (T.map.mapPairs ps),
        T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps ≫
          U.push (L := ([] : List PUnit.{u + 1})) PUnit.unit (T.map.mapPairs ps)⟩ := by
  let f : (Σ l : List (Fin s × Fin s), (T.map.hom ≫ U.map.hom) ≫ pairsRun D l ≅
      pairsRun D ps ≫ T.map.hom ≫ U.map.hom) →
      Σ l : List (Fin s × Fin s), (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
        (⟨s, PUnit.unit, l⟩ : State.{u} []).value D :=
    fun z => ⟨z.1, Forest.addAll D.unit q ◁ (pairsRun D ps ◁ (T.comp U).drop) ≫
      Forest.addAll D.unit q ◁ ((α_ _ _ _).inv ≫ z.2.inv ▷ _ ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (T.comp U).cups.hom ▷ _⟩
  refine Eq.trans ?_ ((congrArg f (pairsNat_comp T.map U.map ps)).trans
    (Sigma.ext rfl (heq_of_eq ?_)))
  · refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [f, DropMove.push, ColourMap.pushCell, ColourMap.pushIso, DropMove.comp,
      Forest.ColourMap.comp, Forest.mapCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    rfl
  · exact push_push T.cups U.cups T.drop U.drop (T.map.pairsNat ps)
      (U.map.pairsNat (T.map.mapPairs ps))

variable (D) in
/-- The births of all colours, the oldest first. -/
def births : (q : ℕ) →
    (𝟙 N.monoidal.tensorUnit.unit ⟶ Forest.addAll D.unit q ≫ Forest.dropAll D.counit q)
  | 0 => (λ_ _).inv
  | q + 1 => births q ≫ Forest.addAll D.unit q ◁ ((λ_ _).inv ≫
      Forest.bornCell D.nu (Forest.slots D.obj q) ▷ Forest.dropAll D.counit q ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- A map pushes the births of all colours to the births of all colours. -/
def DropMove.KeepsBirths (T : DropMove D q r) : Prop :=
  births D q ≫ Forest.addAll D.unit q ◁ T.drop ≫ (α_ _ _ _).inv ≫ T.cups.hom ▷ _ = births D r

/-- The identity keeps births. -/
theorem DropMove.keepsBirths_id (q : ℕ) : (DropMove.id D q).KeepsBirths := by
  simp [DropMove.KeepsBirths, DropMove.id, Forest.ColourMap.id]

/-- Composites keep births. -/
theorem DropMove.KeepsBirths.comp {T : DropMove D q r} {U : DropMove D r s}
    (hT : T.KeepsBirths) (hU : U.KeepsBirths) : (T.comp U).KeepsBirths := by
  refine Eq.trans ?_ hU
  rw [← hT, Category.assoc]
  congr 1
  exact zero_comp T.cups U.cups T.drop U.drop

/-- A map behind a slot keeps births, as births are natural in what follows. -/
theorem DropMove.KeepsBirths.behind {T : DropMove D q r} (hT : T.KeepsBirths) :
    T.behind.KeepsBirths := by
  simp only [DropMove.KeepsBirths, births]
  rw [← hT]
  simp only [Category.assoc]
  congr 1
  exact (born_behind (Forest.cupHeadNat D.unit T.map.hom) (Forest.capHeadNat D.counit T.map.hom)
    T.cups T.drop _ _ (Forest.bornCell_natural D.nu T.map.hom)).trans
      (by simp only [Category.assoc])

variable (D) in
/-- A birth keeps births. -/
theorem keepsBirths_birth (q : ℕ) :
    (DropMove.ofMove (Forest.ColourMap.add D.mul D.unit q) (Iso.refl _)
      ((λ_ _).inv ≫ (birthUnit D q).inv ▷ _ ≫
        (_ ◁ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ D.nu (𝟙 _) ▷ _) ▷ _ ≫
          (Forest.cupCap D.unit D.counit _).inv ▷ _ ≫
            (α_ _ _ (Forest.dropAll D.counit q)).hom)).KeepsBirths := by
  simp only [DropMove.KeepsBirths, DropMove.ofMove]
  erw [birth_hom]
  change _ = births D (q + 1)
  simp [births, Forest.ColourMap.add]

/-- A map is good when it carries exchanges, keeps births and has a cell backward. -/
structure DropMove.IsGood (T : DropMove D q r) : Prop where
  /-- It is natural and carries exchanges. -/
  natural : T.map.IsBraidNatural D.unit D.braid D.assoc D.leftUnit
  /-- It keeps births. -/
  births : T.KeepsBirths
  /-- It has a cell backward between the dropped colours. -/
  back : Nonempty (T.map.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q)

/-- Composites of good maps are good. -/
theorem DropMove.IsGood.comp {T : DropMove D q r} {U : DropMove D r s} (hT : T.IsGood)
    (hU : U.IsGood) : (T.comp U).IsGood :=
  ⟨hT.natural.comp hU.natural, hT.births.comp hU.births,
    let ⟨d⟩ := hT.back
    let ⟨e⟩ := hU.back
    ⟨(α_ _ _ _).hom ≫ T.map.hom ◁ e ≫ d⟩⟩

end BordismPresentation.Push
