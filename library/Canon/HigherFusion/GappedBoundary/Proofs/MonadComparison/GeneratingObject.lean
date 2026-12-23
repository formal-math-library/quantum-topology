/-
Objects that detect the arrows of a complete two-fold space.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose

/-!
# Generating objects

In a complete fold Segal space an object `o` generates at `A`, `t` and `t₁` when, for every arrow
`lam : t ⟶ t₁` composition with which is fully faithful on the arrows out of `o`, it is so on the
arrows out of `A` and an arrow `A ⟶ t₁` factors through `lam` as soon as all its composites with
arrows `o ⟶ A` do.

* `HigherFusion.GeneratesAt`, `HigherFusion.Generates`: the notion.
* `HigherFusion.generatesAt_congr`: it does not change along equivalences of objects.
* `HigherFusion.Generates.of_map`, `HigherFusion.Generates.map`: it is carried along maps.
* `HigherFusion.Generates.exists_isIso_compFunctor_iso`: two such arrows with the same essential
  image at `o` differ by an invertible arrow.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Categories

variable {P P₁ Q Q₁ P' P₁' Q' Q₁' : Type*} [Category P] [Category P₁] [Category Q] [Category Q₁]
  [Category P'] [Category P₁'] [Category Q'] [Category Q₁']

/-- If `F` is fully faithful then so is `G`, and its essential image is detected by the
functors `S`. -/
def IsDetected (F : P ⥤ P₁) (G : Q ⥤ Q₁) {ι : Type*} (S : ι → (Q₁ ⥤ P₁)) : Prop :=
  F.Full → F.Faithful →
    G.Full ∧ G.Faithful ∧ ∀ μ, (∀ i, F.essImage ((S i).obj μ)) → G.essImage μ

/-- Across a square with equivalences on two sides full faithfulness is the same. -/
theorem fullyFaithful_iff_of_square {F : P ⥤ P₁} {F' : P' ⥤ P₁'} (a : P ⥤ P') (b : P₁ ⥤ P₁')
    [a.IsEquivalence] [b.IsEquivalence] (e : F ⋙ b ≅ a ⋙ F') :
    (F.Full ∧ F.Faithful) ↔ (F'.Full ∧ F'.Faithful) := by
  constructor
  · rintro ⟨_, _⟩
    have : (a ⋙ F').Full := Functor.Full.of_iso e
    have : (a ⋙ F').Faithful := Functor.Faithful.of_iso e
    let j : a.inv ⋙ a ⋙ F' ≅ F' := (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a.asEquivalence.counitIso F' ≪≫ Functor.leftUnitor F'
    exact ⟨Functor.Full.of_iso j, Functor.Faithful.of_iso j⟩
  · rintro ⟨_, _⟩
    exact ⟨Functor.Full.of_comp_faithful_iso e, Functor.Faithful.of_comp_iso e⟩

/-- Across a square with equivalences on two sides the essential images correspond. -/
theorem essImage_iff_of_square {F : P ⥤ P₁} {F' : P' ⥤ P₁'} (a : P ⥤ P') (b : P₁ ⥤ P₁')
    [a.IsEquivalence] [b.IsEquivalence] (e : F ⋙ b ≅ a ⋙ F') (x : P₁) :
    F.essImage x ↔ F'.essImage (b.obj x) := by
  constructor
  · rintro ⟨w, ⟨i⟩⟩
    exact ⟨a.obj w, ⟨(e.app w).symm ≪≫ b.mapIso i⟩⟩
  · rintro ⟨w', ⟨i⟩⟩
    exact ⟨a.objPreimage w', ⟨b.preimageIso (e.app (a.objPreimage w') ≪≫
      F'.mapIso (a.objObjPreimageIso w') ≪≫ i)⟩⟩

/-- Detection is carried along squares with equivalences on two sides. -/
theorem isDetected_iff {F : P ⥤ P₁} {G : Q ⥤ Q₁} {F' : P' ⥤ P₁'} {G' : Q' ⥤ Q₁'} {ι ι' : Type*}
    {S : ι → (Q₁ ⥤ P₁)} {S' : ι' → (Q₁' ⥤ P₁')} (a : P ⥤ P') (b : P₁ ⥤ P₁') (c : Q ⥤ Q')
    (d : Q₁ ⥤ Q₁') [a.IsEquivalence] [b.IsEquivalence] [c.IsEquivalence] [d.IsEquivalence]
    (eF : F ⋙ b ≅ a ⋙ F') (eG : G ⋙ d ≅ c ⋙ G')
    (h : ∀ i, ∃ i', Nonempty (S i ⋙ b ≅ d ⋙ S' i'))
    (h' : ∀ i', ∃ i, Nonempty (S i ⋙ b ≅ d ⋙ S' i')) :
    IsDetected F G S ↔ IsDetected F' G' S' := by
  have hF := fullyFaithful_iff_of_square a b eF
  have hG := fullyFaithful_iff_of_square c d eG
  constructor
  · intro H hfull hfaith
    obtain ⟨g₁, g₂, hμ⟩ := H (hF.2 ⟨hfull, hfaith⟩).1 (hF.2 ⟨hfull, hfaith⟩).2
    refine ⟨(hG.1 ⟨g₁, g₂⟩).1, (hG.1 ⟨g₁, g₂⟩).2, fun μ' hs => ?_⟩
    refine Functor.essImage.ofIso (d.objObjPreimageIso μ')
      ((essImage_iff_of_square c d eG _).1 (hμ _ fun i => ?_))
    obtain ⟨i', ⟨e⟩⟩ := h i
    exact (essImage_iff_of_square a b eF _).2 (Functor.essImage.ofIso
      ((S' i').mapIso (d.objObjPreimageIso μ').symm ≪≫ (e.app _).symm) (hs i'))
  · intro H hfull hfaith
    obtain ⟨g₁, g₂, hμ⟩ := H (hF.1 ⟨hfull, hfaith⟩).1 (hF.1 ⟨hfull, hfaith⟩).2
    refine ⟨(hG.2 ⟨g₁, g₂⟩).1, (hG.2 ⟨g₁, g₂⟩).2, fun μ hs => ?_⟩
    refine (essImage_iff_of_square c d eG μ).2 (hμ _ fun i' => ?_)
    obtain ⟨i, ⟨e⟩⟩ := h' i'
    exact Functor.essImage.ofIso (e.app μ) ((essImage_iff_of_square a b eF _).1 (hs i))

end Categories

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)

/-- The object `o` generates at `A`, `t` and `t₁`. -/
def GeneratesAt (o A t t₁ : Y.Obj) : Prop :=
  ∀ lam : hoCat (Y.homSpace t t₁), IsDetected (compRight hY o lam) (compRight hY A lam)
    fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε

/-- The object `o` generates everywhere. -/
def Generates (o : Y.Obj) : Prop :=
  ∀ A t t₁ : Y.Obj, GeneratesAt hY o A t t₁

section Congr

variable {a b c : Y.Obj}

/-- Isomorphic arrows give isomorphic compositions last. -/
def compRightIso {k k' : hoCat (Y.homSpace b c)} (i : k ≅ k') (a : Y.Obj) :
    compRight hY a k ≅ compRight hY a k' :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun p => (Iso.refl p).prod i) fun f =>
    Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) _

/-- Isomorphic arrows give isomorphic compositions first. -/
def compLeftIso {k k' : hoCat (Y.homSpace a b)} (i : k ≅ k') (c : Y.Obj) :
    compLeft hY c k ≅ compLeft hY c k' :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun p => i.prod (Iso.refl p)) fun f =>
    Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm)) _

variable {o A t t₁ : Y.Obj}

/-- Detection depends on the arrow up to isomorphism alone. -/
theorem isDetected_congr {lam lam' : hoCat (Y.homSpace t t₁)} (i : lam ≅ lam') :
    IsDetected (compRight hY o lam) (compRight hY A lam)
        (fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε) ↔
      IsDetected (compRight hY o lam') (compRight hY A lam')
        fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε :=
  isDetected_iff (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _)
    (Functor.rightUnitor _ ≪≫ compRightIso hY i o ≪≫ (Functor.leftUnitor _).symm)
    (Functor.rightUnitor _ ≪≫ compRightIso hY i A ≪≫ (Functor.leftUnitor _).symm)
    (fun ε => ⟨ε, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩)
    fun ε => ⟨ε, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩

/-- An invertible arrow into `A` moves generation at `A` to its source. -/
theorem generatesAt_iff_middle {A' : Y.Obj} (i : (Y.homSpace A' A).Obj) [IsIso (hoCat.homMk i)] :
    GeneratesAt hY o A t t₁ ↔ GeneratesAt hY o A' t t₁ := by
  refine forall_congr' fun lam => ?_
  have := isEquivalence_compLeft hY (c := t) i
  have := isEquivalence_compLeft hY (c := t₁) i
  have := isEquivalence_compRight hY (a := o) i
  obtain ⟨e⟩ := nonempty_compLeft_compRight hY (hoCat.mk i) lam
  refine isDetected_iff (𝟭 _) (𝟭 _) (compLeft hY t (hoCat.mk i)) (compLeft hY t₁ (hoCat.mk i))
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) e.symm (fun ε => ?_) fun ε' => ?_
  · let R := compRight hY o (hoCat.mk i)
    obtain ⟨e'⟩ := nonempty_compLeft_comp hY (d := t₁) (R.objPreimage ε) (hoCat.mk i)
    exact ⟨R.objPreimage ε, ⟨Functor.rightUnitor _ ≪≫
      compLeftIso hY (R.objObjPreimageIso ε).symm t₁ ≪≫ e'.symm⟩⟩
  · obtain ⟨e'⟩ := nonempty_compLeft_comp hY (d := t₁) ε' (hoCat.mk i)
    exact ⟨(compFunctor hY o A' A).obj (ε', hoCat.mk i), ⟨Functor.rightUnitor _ ≪≫ e'.symm⟩⟩

/-- An invertible arrow into `o` moves generation by `o` to its source. -/
theorem generatesAt_iff_generator {o' : Y.Obj} (h : (Y.homSpace o' o).Obj)
    [IsIso (hoCat.homMk h)] : GeneratesAt hY o A t t₁ ↔ GeneratesAt hY o' A t t₁ := by
  refine forall_congr' fun lam => ?_
  have := isEquivalence_compLeft hY (c := t) h
  have := isEquivalence_compLeft hY (c := t₁) h
  have := isEquivalence_compLeft hY (c := A) h
  obtain ⟨e⟩ := nonempty_compLeft_compRight hY (hoCat.mk h) lam
  refine isDetected_iff (compLeft hY t (hoCat.mk h)) (compLeft hY t₁ (hoCat.mk h)) (𝟭 _) (𝟭 _)
    e.symm (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) (fun ε => ?_) fun ε' => ?_
  · obtain ⟨e'⟩ := nonempty_compLeft_comp hY (d := t₁) (hoCat.mk h) ε
    exact ⟨_, ⟨e' ≪≫ (Functor.leftUnitor _).symm⟩⟩
  · let L := compLeft hY A (hoCat.mk h)
    obtain ⟨e'⟩ := nonempty_compLeft_comp hY (d := t₁) (hoCat.mk h) (L.objPreimage ε')
    exact ⟨L.objPreimage ε', ⟨e' ≪≫ compLeftIso hY (L.objObjPreimageIso ε') t₁ ≪≫
      (Functor.leftUnitor _).symm⟩⟩

/-- An invertible arrow into `t` moves generation at `t` to its source. -/
theorem generatesAt_iff_source {t' : Y.Obj} (j : (Y.homSpace t' t).Obj)
    [IsIso (hoCat.homMk j)] : GeneratesAt hY o A t' t₁ ↔ GeneratesAt hY o A t t₁ := by
  have := isEquivalence_compRight hY (a := o) j
  have := isEquivalence_compRight hY (a := A) j
  have := isEquivalence_compLeft hY (c := t₁) j
  have key : ∀ lam : hoCat (Y.homSpace t t₁),
      IsDetected (compRight hY o ((compLeft hY t₁ (hoCat.mk j)).obj lam))
          (compRight hY A ((compLeft hY t₁ (hoCat.mk j)).obj lam))
          (fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε) ↔
        IsDetected (compRight hY o lam) (compRight hY A lam)
          fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε := fun lam => by
    obtain ⟨eo⟩ := nonempty_compRight_comp hY (a := o) (hoCat.mk j) lam
    obtain ⟨eA⟩ := nonempty_compRight_comp hY (a := A) (hoCat.mk j) lam
    exact isDetected_iff (compRight hY o (hoCat.mk j)) (𝟭 _) (compRight hY A (hoCat.mk j)) (𝟭 _)
      (Functor.rightUnitor _ ≪≫ eo.symm) (Functor.rightUnitor _ ≪≫ eA.symm)
      (fun ε => ⟨ε, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩)
      fun ε => ⟨ε, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩
  refine ⟨fun H lam => (key lam).1 (H _), fun H lam' => ?_⟩
  let L := compLeft hY t₁ (hoCat.mk j)
  exact (isDetected_congr hY (L.objObjPreimageIso lam')).1 ((key _).2 (H _))

/-- An invertible arrow out of `t₁` moves generation at `t₁` to its target. -/
theorem generatesAt_iff_target {t₁' : Y.Obj} (k : (Y.homSpace t₁ t₁').Obj)
    [IsIso (hoCat.homMk k)] : GeneratesAt hY o A t t₁ ↔ GeneratesAt hY o A t t₁' := by
  have := isEquivalence_compRight hY (a := o) k
  have := isEquivalence_compRight hY (a := A) k
  have := isEquivalence_compRight hY (a := t) k
  have key : ∀ lam : hoCat (Y.homSpace t t₁),
      IsDetected (compRight hY o lam) (compRight hY A lam)
          (fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε) ↔
        IsDetected (compRight hY o ((compRight hY t (hoCat.mk k)).obj lam))
          (compRight hY A ((compRight hY t (hoCat.mk k)).obj lam))
          fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁' ε := fun lam => by
    obtain ⟨eo⟩ := nonempty_compRight_comp hY (a := o) lam (hoCat.mk k)
    obtain ⟨eA⟩ := nonempty_compRight_comp hY (a := A) lam (hoCat.mk k)
    exact isDetected_iff (𝟭 _) (compRight hY o (hoCat.mk k)) (𝟭 _) (compRight hY A (hoCat.mk k))
      (eo ≪≫ (Functor.leftUnitor _).symm) (eA ≪≫ (Functor.leftUnitor _).symm)
      (fun ε => ⟨ε, nonempty_compLeft_compRight hY ε (hoCat.mk k)⟩)
      fun ε => ⟨ε, nonempty_compLeft_compRight hY ε (hoCat.mk k)⟩
  refine ⟨fun H lam' => ?_, fun H lam => (key lam).2 (H _)⟩
  let R := compRight hY t (hoCat.mk k)
  exact (isDetected_congr hY (R.objObjPreimageIso lam')).1 ((key _).1 (H _))

omit hY in
/-- Equivalent objects are joined by an invertible arrow. -/
theorem exists_isIso_of_isEquivalentObj (hY : IsCompleteNFoldSegal Y)
    (h : IsEquivalentObj Y a b) : ∃ i : (Y.homSpace a b).Obj, IsIso (hoCat.homMk i) :=
  exists_isIso_homMk hY.1 (hoCat.nonempty_iso_of_isEquivalentObj h).some

/-- Generation does not change along equivalences of the objects. -/
theorem generatesAt_congr {o' A' t' t₁' : Y.Obj} (ho : IsEquivalentObj Y o' o)
    (hA : IsEquivalentObj Y A' A) (ht : IsEquivalentObj Y t' t) (ht₁ : IsEquivalentObj Y t₁' t₁) :
    GeneratesAt hY o' A' t' t₁' ↔ GeneratesAt hY o A t t₁ := by
  obtain ⟨h, _⟩ := exists_isIso_of_isEquivalentObj hY ho
  obtain ⟨i, _⟩ := exists_isIso_of_isEquivalentObj hY hA
  obtain ⟨j, _⟩ := exists_isIso_of_isEquivalentObj hY ht
  obtain ⟨k, _⟩ := exists_isIso_of_isEquivalentObj hY ht₁
  rw [← generatesAt_iff_generator hY h, ← generatesAt_iff_middle hY i,
    generatesAt_iff_source hY j, generatesAt_iff_target hY k]

end Congr

section Maps

variable {Y' : NUpleSimplicialSpace.{v} (n + 2)} (hY' : IsCompleteNFoldSegal Y') (F : Y ⟶ Y')

/-- Composition is natural in a map, as a functor of two variables. -/
def compFunctorMapIso (a b c : Y.Obj) :
    (hoCat.map (homSpaceMap F a b)).prod (hoCat.map (homSpaceMap F b c)) ⋙
        compFunctor hY' (objMap F a) (objMap F b) (objMap F c) ≅
      compFunctor hY a b c ⋙ hoCat.map (homSpaceMap F a c) :=
  have := isEquivalence_sidesFunctor hY a b c
  isoOfPrecomp ((hoCat.map (Y.compFirst a b c)).prod' (hoCat.map (Y.compSecond a b c)))
    ((NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm :
        _ ≅ ((hoCat.map (Y.compFirst a b c) ⋙ hoCat.map (homSpaceMap F a b)).prod'
            (hoCat.map (Y.compSecond a b c) ⋙ hoCat.map (homSpaceMap F b c))) ⋙
          compFunctor hY' _ _ _) ≪≫
      compMapIso hY' F a b c ≪≫
      Functor.isoWhiskerRight (compFunctorIso hY a b c).symm _ ≪≫ Functor.associator _ _ _)

/-- Composition with a fixed arrow last is natural in a map. -/
def compRightMapIso (a : Y.Obj) {b c : Y.Obj} (k : hoCat (Y.homSpace b c)) :
    compRight hY a k ⋙ hoCat.map (homSpaceMap F a c) ≅
      hoCat.map (homSpaceMap F a b) ⋙
        compRight hY' (objMap F a) ((hoCat.map (homSpaceMap F b c)).obj k) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (compFunctorMapIso hY hY' F a b c).symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hY' _ _ _).map
        (Prod.ext rfl ((hoCat.map (homSpaceMap F b c)).map_id k))

/-- Composition with a fixed arrow first is natural in a map. -/
def compLeftMapIso {a b : Y.Obj} (k : hoCat (Y.homSpace a b)) (c : Y.Obj) :
    compLeft hY c k ⋙ hoCat.map (homSpaceMap F a c) ≅
      hoCat.map (homSpaceMap F b c) ⋙
        compLeft hY' (objMap F c) ((hoCat.map (homSpaceMap F a b)).obj k) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (compFunctorMapIso hY hY' F a b c).symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hY' _ _ _).map
        (Prod.ext ((hoCat.map (homSpaceMap F a b)).map_id k) rfl)

variable (hF : ∀ a b : Y.Obj, (hoCat.map (homSpaceMap F a b)).IsEquivalence) {o : Y.Obj}

include hF

/-- Generation at given objects is generation at their images. -/
theorem generatesAt_iff_map (A t t₁ : Y.Obj) :
    GeneratesAt hY o A t t₁ ↔
      GeneratesAt hY' (objMap F o) (objMap F A) (objMap F t) (objMap F t₁) := by
  have := hF
  let e := fun a b : Y.Obj => hoCat.map (homSpaceMap F a b)
  have key : ∀ lam : hoCat (Y.homSpace t t₁),
      IsDetected (compRight hY o lam) (compRight hY A lam)
          (fun ε : hoCat (Y.homSpace o A) => compLeft hY t₁ ε) ↔
        IsDetected (compRight hY' (objMap F o) ((e t t₁).obj lam))
          (compRight hY' (objMap F A) ((e t t₁).obj lam))
          fun ε : hoCat (Y'.homSpace (objMap F o) (objMap F A)) => compLeft hY' (objMap F t₁) ε :=
    fun lam => isDetected_iff (e o t) (e o t₁) (e A t) (e A t₁) (compRightMapIso hY hY' F o lam)
      (compRightMapIso hY hY' F A lam) (fun ε => ⟨_, ⟨compLeftMapIso hY hY' F ε t₁⟩⟩)
      fun ε' => ⟨(e o A).objPreimage ε', ⟨compLeftMapIso hY hY' F _ t₁ ≪≫
        Functor.isoWhiskerLeft _ (compLeftIso hY' ((e o A).objObjPreimageIso ε') _)⟩⟩
  refine ⟨fun H lam' => ?_, fun H lam => (key lam).2 (H _)⟩
  exact (isDetected_congr hY' ((e t t₁).objObjPreimageIso lam')).1 ((key _).1 (H _))

/-- A map that is an equivalence on arrows reflects generation. -/
theorem Generates.of_map {o' : Y'.Obj} (ho : objMap F o = o') (H : Generates hY' o') :
    Generates hY o := by
  subst ho
  exact fun A t t₁ => (generatesAt_iff_map hY hY' F hF A t t₁).2 (H _ _ _)

/-- A map that is an equivalence on arrows and reaches every object up to equivalence carries
generation. -/
theorem Generates.map (hs : ∀ b, ∃ a, IsEquivalentObj Y' (objMap F a) b) {o' : Y'.Obj}
    (ho : objMap F o = o') (H : Generates hY o) : Generates hY' o' := by
  subst ho
  intro A' t' t₁'
  obtain ⟨A, hA⟩ := hs A'
  obtain ⟨t, ht⟩ := hs t'
  obtain ⟨t₁, ht₁⟩ := hs t₁'
  exact (generatesAt_congr hY' ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY' _ _).2 rfl)
    hA ht ht₁).1
    ((generatesAt_iff_map hY hY' F hF A t t₁).1 (H _ _ _))

end Maps

/-- Two arrows into one object, each fully faithful to compose with on the arrows out of a
generator and with the same essential image there, differ by an invertible arrow. -/
theorem Generates.exists_isIso_compFunctor_iso {o t t' t₁ : Y.Obj} (H : Generates hY o)
    (lam : hoCat (Y.homSpace t t₁)) (lam' : hoCat (Y.homSpace t' t₁))
    [(compRight hY o lam).Full] [(compRight hY o lam).Faithful]
    [(compRight hY o lam').Full] [(compRight hY o lam').Faithful]
    (h : ∀ x, (compRight hY o lam).essImage x ↔ (compRight hY o lam').essImage x) :
    ∃ ψ : hoCat (Y.homSpace t t'), IsIso (hoCat.homMk ψ.as) ∧
      Nonempty ((compFunctor hY t t' t₁).obj (ψ, lam') ≅ lam) := by
  obtain ⟨ψ, ⟨i⟩⟩ := (H t t' t₁ lam' inferInstance inferInstance).2.2 lam fun ε =>
    (h _).1 ((compRight hY o lam).obj_mem_essImage ε)
  obtain ⟨φ, ⟨j⟩⟩ := (H t' t t₁ lam inferInstance inferInstance).2.2 lam' fun ε =>
    (h _).2 ((compRight hY o lam').obj_mem_essImage ε)
  have key : ∀ {a b : Y.Obj} (k : hoCat (Y.homSpace a t₁)) (k' : hoCat (Y.homSpace b t₁))
      (p : hoCat (Y.homSpace a b)) (q : hoCat (Y.homSpace b a)),
      ((compRight hY a k).Full ∧ (compRight hY a k).Faithful) →
      ((compFunctor hY a b t₁).obj (p, k') ≅ k) → ((compFunctor hY b a t₁).obj (q, k) ≅ k') →
      hoCat.homMk p.as ≫ hoCat.homMk q.as = 𝟙 _ := fun {a b} k k' p q ⟨_, _⟩ hp hq => by
    obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := a) (d := t₁)
    obtain ⟨l⟩ := nonempty_compFunctor_leftUnit hY (a := a) (b := t₁)
    let e : (compRight hY a k).obj ((compFunctor hY a b a).obj (p, q)) ≅
        (compRight hY a k).obj (hoCat.mk (Y.idHom a)) :=
      (α.app (p, q, k)).symm ≪≫ (compFunctor hY a b t₁).mapIso ((Iso.refl p).prod hq) ≪≫ hp ≪≫
        (l.app k).symm
    exact (homMk_compFunctor_obj hY p q).symm.trans
      ((homMk_eq_of_iso hY ((compRight hY a k).preimageIso e)).trans (hoCat.homMk_idHom a))
  have hψ := (H t t t₁ lam inferInstance inferInstance)
  have hφ := (H t' t' t₁ lam' inferInstance inferInstance)
  exact ⟨ψ, ⟨⟨hoCat.homMk φ.as, key lam lam' ψ φ ⟨hψ.1, hψ.2.1⟩ i j,
    key lam' lam φ ψ ⟨hφ.1, hφ.2.1⟩ j i⟩⟩, ⟨i⟩⟩

end HigherFusion

end
