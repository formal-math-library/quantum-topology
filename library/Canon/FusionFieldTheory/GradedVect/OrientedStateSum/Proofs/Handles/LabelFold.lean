/-
The fold of two labels at the hubs is their composite along the first direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HorizontalArrows
import Canon.Lemmas.HigherCat.EndomorphismFold
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# The fold of two labels

In a symmetric monoidal complete `(n + 2)`-fold Segal space a label of two circles is a 1-morphism
of the value at two points from the unit to itself. By the argument of Eckmann and Hilton it is the
composite of its insertions, as functors of it, so its fold is, naturally, the composite along the
first direction of its two projections: there are witnesses whose short sides are the projections
and whose long side is the fold.

* `FusionFieldTheory.Handles.exists_foldWitness`: **the witnesses of the fold.**
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Core Dualizable CobordismLow.DimensionTwo.DualPart

section Abstract

open Bicategory

variable {D K C C' : Type*} [Category* D] [Category* K] [Category* C] [Category* C']

/-- Where the second side is the identity, the long side is the first one, naturally. -/
theorem nonempty_unit_right {T : Type*} [Bicategory T] {a b : T} (E : C ⥤ (a ⟶ b)) [E.Full]
    [E.Faithful] (E' : C' ⥤ (b ⟶ b)) {f m : K ⥤ C} {s : K ⥤ C'}
    (κ : f.prod' s ⋙ E.prod E' ⋙ compBifunctor a b b ≅ m ⋙ E) {e : C'} (ε : E'.obj e ≅ 𝟙 b)
    (G : D ⥤ K) (i : G ⋙ s ≅ (Functor.const D).obj e) : Nonempty (G ⋙ m ≅ G ⋙ f) := by
  refine ⟨Functor.fullyFaithfulCancelRight E (NatIso.ofComponents (fun x =>
    (κ.app (G.obj x)).symm ≪≫ whiskerLeftIso (E.obj (f.obj (G.obj x)))
      (E'.mapIso (i.app x) ≪≫ ε) ≪≫ ρ_ _) fun {x y} v => ?_)⟩
  have hi : s.map (G.map v) ≫ i.hom.app y = i.hom.app x := by
    simpa using i.hom.naturality v
  have hκ := κ.inv.naturality (G.map v)
  dsimp at hκ ⊢
  rw [reassoc_of% hκ]
  simp only [Category.assoc]
  refine congrArg (κ.inv.app (G.obj x) ≫ ·) ?_
  change (E.map (f.map (G.map v)) ▷ _ ≫ _ ◁ E'.map (s.map (G.map v))) ≫
      (_ ◁ (E'.map (i.hom.app y) ≫ ε.hom)) ≫ (ρ_ _).hom =
    (_ ◁ (E'.map (i.hom.app x) ≫ ε.hom) ≫ (ρ_ _).hom) ≫ E.map (f.map (G.map v))
  rw [← hi]
  simp [← whisker_exchange_assoc]

/-- Where the first side is the identity, the long side is the second one, naturally. -/
theorem nonempty_unit_left {T : Type*} [Bicategory T] {a b : T} (E : C ⥤ (a ⟶ b)) [E.Full]
    [E.Faithful] (E' : C' ⥤ (a ⟶ a)) {s m : K ⥤ C} {f : K ⥤ C'}
    (κ : f.prod' s ⋙ E'.prod E ⋙ compBifunctor a a b ≅ m ⋙ E) {e : C'} (ε : E'.obj e ≅ 𝟙 a)
    (G : D ⥤ K) (i : G ⋙ f ≅ (Functor.const D).obj e) : Nonempty (G ⋙ m ≅ G ⋙ s) := by
  refine ⟨Functor.fullyFaithfulCancelRight E (NatIso.ofComponents (fun x =>
    (κ.app (G.obj x)).symm ≪≫ whiskerRightIso (E'.mapIso (i.app x) ≪≫ ε)
      (E.obj (s.obj (G.obj x))) ≪≫ λ_ _) fun {x y} v => ?_)⟩
  have hi : f.map (G.map v) ≫ i.hom.app y = i.hom.app x := by
    simpa using i.hom.naturality v
  have hκ := κ.inv.naturality (G.map v)
  dsimp at hκ ⊢
  rw [reassoc_of% hκ]
  simp only [Category.assoc]
  refine congrArg (κ.inv.app (G.obj x) ≫ ·) ?_
  change (E'.map (f.map (G.map v)) ▷ _ ≫ _ ◁ E.map (s.map (G.map v))) ≫
      ((E'.map (i.hom.app y) ≫ ε.hom) ▷ _) ≫ (λ_ _).hom =
    ((E'.map (i.hom.app x) ≫ ε.hom) ▷ _ ≫ (λ_ _).hom) ≫ E.map (s.map (G.map v))
  rw [← hi]
  simp [whisker_exchange_assoc]

/-- **Eckmann and Hilton.** If witnesses over pairs are pairs, the projections detect isomorphisms
and composites with an identity are the other side, then the fold has witnesses whose short sides
are the two projections. -/
theorem exists_witness_functor {C₂ C₁ K₂ K₁ : Type*} [Category* C₂] [Category* C₁] [Category* K₂]
    [Category* K₁] {f₂ s₂ m₂ : K₂ ⥤ C₂} {f₁ s₁ m₁ : K₁ ⥤ C₁} {p : Fin 2 → C₂ ⥤ C₁}
    {F : C₂ ⥤ C₁} {ι : Fin 2 → C₁ ⥤ C₂} {P : Fin 2 → K₂ ⥤ K₁} {Q : K₂ ⥤ K₁} {e : C₁}
    [(f₂.prod' s₂).IsEquivalence] [((p 0).prod' (p 1)).Full] [((p 0).prod' (p 1)).Faithful]
    (hf : ∀ i, P i ⋙ f₁ = f₂ ⋙ p i) (hs : ∀ i, P i ⋙ s₁ = s₂ ⋙ p i)
    (hm : ∀ i, P i ⋙ m₁ = m₂ ⋙ p i) (hQf : Q ⋙ f₁ = f₂ ⋙ F) (hQs : Q ⋙ s₁ = s₂ ⋙ F)
    (hQm : Q ⋙ m₁ = m₂ ⋙ F) (hι : ∀ i, ι i ⋙ p i = 𝟭 C₁) (hιF : ∀ i, ι i ⋙ F = 𝟭 C₁)
    (hcross : ∀ i j, i ≠ j → Nonempty (ι i ⋙ p j ≅ (Functor.const C₁).obj e))
    (hr : ∀ G : C₂ ⥤ K₁, (G ⋙ s₁ ≅ (Functor.const C₂).obj e) → Nonempty (G ⋙ m₁ ≅ G ⋙ f₁))
    (hl : ∀ G : C₂ ⥤ K₁, (G ⋙ f₁ ≅ (Functor.const C₂).obj e) → Nonempty (G ⋙ m₁ ≅ G ⋙ s₁)) :
    ∃ G : C₂ ⥤ K₁, Nonempty (G ⋙ f₁ ≅ p 0) ∧ Nonempty (G ⋙ s₁ ≅ p 1) ∧
      Nonempty (G ⋙ m₁ ≅ F) := by
  let L : C₂ ⥤ C₂ × C₂ := (p 0 ⋙ ι 0).prod' (p 1 ⋙ ι 1)
  let j : C₂ ⥤ K₂ := L ⋙ (f₂.prod' s₂).inv
  let c : j ⋙ f₂.prod' s₂ ≅ L :=
    Functor.isoWhiskerLeft L (f₂.prod' s₂).asEquivalence.counitIso ≪≫ L.rightUnitor
  let cf : j ⋙ f₂ ≅ p 0 ⋙ ι 0 := Functor.isoWhiskerRight c (CategoryTheory.Prod.fst C₂ C₂)
  let cs : j ⋙ s₂ ≅ p 1 ⋙ ι 1 := Functor.isoWhiskerRight c (CategoryTheory.Prod.snd C₂ C₂)
  have side : ∀ {g : K₂ ⥤ C₂} {q : K₁ ⥤ C₁} {R : K₂ ⥤ K₁} {S : C₂ ⥤ C₁} (i : Fin 2),
      R ⋙ q = g ⋙ S → (j ⋙ g ≅ p i ⋙ ι i) → ∀ {H : C₁ ⥤ C₁}, (ι i ⋙ S ≅ H) →
      Nonempty ((j ⋙ R) ⋙ q ≅ p i ⋙ H) := fun i h c' H e' =>
    ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j (eqToIso h) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c' _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e'⟩
  obtain ⟨u₀₀⟩ := side 0 (hf 0) cf (eqToIso (hι 0))
  obtain ⟨v₀⟩ := side 1 (hs 0) cs (hcross 1 0 (by decide)).some
  obtain ⟨u₁₁⟩ := side 1 (hs 1) cs (eqToIso (hι 1))
  obtain ⟨v₁⟩ := side 0 (hf 1) cf (hcross 0 1 (by decide)).some
  obtain ⟨w₀⟩ := hr (j ⋙ P 0) v₀
  obtain ⟨w₁⟩ := hl (j ⋙ P 1) v₁
  let d₀ : (j ⋙ m₂) ⋙ p 0 ≅ p 0 := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft j (eqToIso (hm 0).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫ w₀ ≪≫
    u₀₀ ≪≫ (p 0).rightUnitor
  let d₁ : (j ⋙ m₂) ⋙ p 1 ≅ p 1 := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft j (eqToIso (hm 1).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫ w₁ ≪≫
    u₁₁ ≪≫ (p 1).rightUnitor
  let d : (j ⋙ m₂) ⋙ (p 0).prod' (p 1) ≅ 𝟭 C₂ ⋙ (p 0).prod' (p 1) :=
    NatIso.ofComponents (fun x => Iso.prod (d₀.app x) (d₁.app x))
      fun v => Prod.ext (d₀.hom.naturality v) (d₁.hom.naturality v)
  refine ⟨j ⋙ Q, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact (side 0 hQf cf (eqToIso (hιF 0))).some ≪≫ (p 0).rightUnitor
  · exact (side 1 hQs cs (eqToIso (hιF 1))).some ≪≫ (p 1).rightUnitor
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j (eqToIso hQm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight ((p 0).prod' (p 1)) d) F ≪≫
      F.leftUnitor

/-- A category whose diagonal is an equivalence has one functor to it, up to isomorphism. -/
theorem nonempty_iso_const_of_diag [((𝟭 C).prod' (𝟭 C)).IsEquivalence] (G : D ⥤ C) (x : C) :
    Nonempty (G ≅ (Functor.const D).obj x) := by
  have hu : ∀ {a b : C} (g g' : a ⟶ b), g = g' := fun {a b} g g' => by
    obtain ⟨h, hh⟩ := ((𝟭 C).prod' (𝟭 C)).map_surjective (X := a) (Y := b) (g, g')
    exact (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
  have he : ∀ a : C, Nonempty (a ≅ x) := fun a => by
    obtain ⟨z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := (𝟭 C).prod' (𝟭 C)) (a, x)
    exact ⟨((CategoryTheory.Prod.fst C C).mapIso i).symm ≪≫
      (CategoryTheory.Prod.snd C C).mapIso i⟩
  exact ⟨NatIso.ofComponents (fun y => (he _).some) fun _ => hu _ _⟩

end Abstract

section Gamma

open MonoidalCategory CartesianMonoidalCategory

/-- A map carrying an object to another one acts on the witnesses over it. -/
theorem exists_witnessMap {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap φ x = y) :
    ∃ Φ : X.compSpace x x x ⟶ Y.compSpace y y y,
      Φ ≫ Y.compFirst y y y = X.compFirst x x x ≫ homSpaceMapOfEq φ h h ∧
      Φ ≫ Y.compSecond y y y = X.compSecond x x x ≫ homSpaceMapOfEq φ h h ∧
      Φ ≫ Y.compComposite y y y = X.compComposite x x x ≫ homSpaceMapOfEq φ h h := by
  subst h
  exact ⟨compSpaceMap φ x x x, compSpaceMap_comp_compFirst φ x x x,
    compSpaceMap_comp_compSecond φ x x x, compSpaceMap_comp_compComposite φ x x x⟩

/-- Two levelwise maps into a binary family, as maps into the pairs. -/
theorem isWeakEquivalence_lift_of_pi_lift {S : SSet.{u}} {T : Fin 2 → SSet.{u}}
    (a : ∀ i, S ⟶ T i) (h : IsWeakEquivalence (Limits.Pi.lift a)) :
    IsWeakEquivalence (lift (a 0) (a 1)) := by
  let π : ∀ i, (∏ᶜ T) ⟶ T i := Limits.Pi.π T
  have : IsIso (lift (π 0) (π 1)) :=
    ⟨Limits.Pi.lift (Fin.cases (fst (T 0) (T 1))
        (Fin.cases (snd (T 0) (T 1)) fun i => i.elim0) : ∀ i, T 0 ⊗ T 1 ⟶ T i),
      Limits.Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨by simp [π], by simp [π]; exact lift_snd _ _⟩),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [π]) (by simp [π]; rfl)⟩
  have e : lift (a 0) (a 1) = Limits.Pi.lift a ≫ lift (π 0) (π 1) := by
    simp [π, comp_lift]
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso _)

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- In a complete Segal space of any dimension the two short sides of composition witnesses are
levelwise an equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges_app_of_isComplete {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (f g h : X.Obj) (m : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((X.compEdges f g h).app m) := by
  have hS := hX.1.1.isSegalSpace_curry_comp_evaluation m.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, m.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj m)
      hS.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- The map of hubs of a map of Segal's category. -/
abbrev labelHubMap {j : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (j + 1)}
    (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m') :
    (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
      (A.obj m').homSpace (gammaBase A e m') (gammaBase A e m') :=
  homSpaceMapOfEq (A.map f) (objMap_map_gammaBase A e f) (objMap_map_gammaBase A e f)

set_option maxHeartbeats 1600000 in
/-- **The witnesses of the fold.** The fold of a label of two circles is, naturally, the long side
of a witness whose short sides are its two projections. -/
theorem exists_foldWitness (hA : IsSymmetricMonoidal A)
    (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) (e : (A.obj (0 : ℕ)).Obj) :
    let u := gammaBase A e
    ∃ G : hoCat ((A.obj (2 : ℕ)).homSpace (u (2 : ℕ)) (u (2 : ℕ))) ⥤
        hoCat ((A.obj (1 : ℕ)).compSpace (u (1 : ℕ)) (u (1 : ℕ)) (u (1 : ℕ))),
      Nonempty (G ⋙ hoCat.map ((A.obj (1 : ℕ)).compFirst _ _ _) ≅
        hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 0))) ∧
      Nonempty (G ⋙ hoCat.map ((A.obj (1 : ℕ)).compSecond _ _ _) ≅
        hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 1))) ∧
      Nonempty (G ⋙ hoCat.map ((A.obj (1 : ℕ)).compComposite _ _ _) ≅
        hoCat.map (labelHubMap e SegalGamma.fold)) := by
  intro u
  let B := loopGamma 1 A e
  have hB : IsSymmetricMonoidal B := IsSymmetricMonoidal.loopGamma (n := n + 1) (k := 1) hA e
  have hH : ∀ m, IsNFoldSegal ((A.obj m).homSpace (u m) (u m)) := fun m =>
    (hC m).1.homSpace _ _
  choose Φ hΦf hΦs hΦm using fun g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) =>
    exists_witnessMap (A.map g) (objMap_map_gammaBase A e g)
  have sq : ∀ {X Y Z W : NUpleSimplicialSpace.{u} (n + 1)} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W}
      {d : W ⟶ Z}, a ≫ b = c ≫ d →
      hoCat.map a ⋙ hoCat.map b = hoCat.map c ⋙ hoCat.map d := fun {_ _ _ _ a b c d} h => by
    rw [← hoCat.map_comp, ← hoCat.map_comp, h]
  have comp : ∀ {m m' m'' : SegalGamma} (f : m ⟶ m') (g : m' ⟶ m'') {c : m ⟶ m''}, f ≫ g = c →
      hoCat.map (labelHubMap e f) ⋙ hoCat.map (labelHubMap e g) = hoCat.map (labelHubMap e c) := by
    rintro m m' m'' f g _ rfl
    exact (hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (B.map_comp f g).symm)
  have hid : ∀ m, hoCat.map (labelHubMap e (𝟙 m)) = 𝟭 _ := fun m =>
    (congrArg hoCat.map (B.map_id m)).trans (hoCat.map_id _)
  have h₂ : ((hoCat.map ((A.obj (2 : ℕ)).compFirst (u _) (u _) (u _))).prod'
      (hoCat.map ((A.obj (2 : ℕ)).compSecond (u _) (u _) (u _)))).IsEquivalence :=
    isEquivalence_prod'_map ((hC _).1.compSpace _ _ _) (hH _) (hH _) _ _
      fun K => isWeakEquivalence_compEdges_app_of_isComplete (hC _) _ _ _ K
  have hp : ((hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
    isEquivalence_prod'_map (hH _) (hH _) (hH _) _ _ fun K => isWeakEquivalence_lift_of_pi_lift
      (fun β => (labelHubMap e (SegalGamma.segalMorphism 2 β)).app K) (hB.2 2 K)
  have hd : ((𝟭 (hoCat ((A.obj (0 : ℕ)).homSpace (u _) (u _)))).prod' (𝟭 _)).IsEquivalence := by
    rw [← hoCat.map_id]
    refine isEquivalence_prod'_map (hH _) (hH _) (hH _) _ _ fun K => ?_
    let Z := (A.obj (0 : ℕ)).homSpace (u (0 : ℕ)) (u (0 : ℕ))
    have hz : IsWeakEquivalence (toUnit (Z.obj K)) :=
      hB.isWeakEquivalence_toUnit_obj_zero K
    have kz : SSet.KanComplex (Z.obj K) := (hH _).1.kanComplex_obj (Fin.last _) K.unop
    have k1 : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_tensorHom_of_kanComplex hz hz) ?_
    have i : IsIso (lift (𝟙 (𝟙_ SSet.{u})) (𝟙 (𝟙_ SSet.{u}))) :=
      ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp) (by simp [toUnit_unique (fst (𝟙_ SSet.{u}) _) (snd _ _)])⟩
    have e' : toUnit (Z.obj K) ≫ lift (𝟙 _) (𝟙 _) =
        (lift (𝟙 Z) (𝟙 _)).app K ≫ (toUnit _ ⊗ₘ toUnit _) :=
      CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _)
    rw [← e']
    exact hz.comp (isWeakEquivalence_of_isIso _)
  have hcross : ∀ i j : Fin 2, i ≠ j → Nonempty
      (hoCat.map (labelHubMap e (SegalGamma.insertion i)) ⋙
        hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 j)) ≅
          (Functor.const _).obj (hoCat.mk ((A.obj (1 : ℕ)).idHom (u (1 : ℕ))))) := fun i j h => by
    obtain ⟨c⟩ :=
      nonempty_iso_const_of_diag (hoCat.map (labelHubMap e (SegalGamma.zeroHom (1 : ℕ))))
      (hoCat.mk ((A.obj (0 : ℕ)).idHom (u (0 : ℕ))))
    rw [comp _ _ (SegalGamma.insertion_comp_segalMorphism_of_ne h), ← comp _ _ rfl]
    exact ⟨Functor.isoWhiskerRight c _ ≪≫ NatIso.ofComponents
      (fun _ => eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom _ _))) fun _ => by simp⟩
  have hinv : ∀ i : Fin 2, SegalGamma.insertion i ≫ SegalGamma.fold = 𝟙 _ := fun i => by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨κ⟩ := nonempty_witness_comp (hC (1 : ℕ)) (u (1 : ℕ)) (u (1 : ℕ)) (u (1 : ℕ))
  let E : hoCat ((A.obj (1 : ℕ)).homSpace (u (1 : ℕ)) (u (1 : ℕ))) ⥤
      (pt (hC (1 : ℕ)) (u (1 : ℕ)) ⟶ pt (hC (1 : ℕ)) (u (1 : ℕ))) :=
    arrFunctor (hC (1 : ℕ)) (u (1 : ℕ)) (u (1 : ℕ))
  have : E.Full := inferInstanceAs (arrFunctor (hC (1 : ℕ)) (u _) (u _)).Full
  have : E.Faithful := inferInstanceAs (arrFunctor (hC (1 : ℕ)) (u _) (u _)).Faithful
  let ε : E.obj (hoCat.mk ((A.obj (1 : ℕ)).idHom (u (1 : ℕ)))) ≅ 𝟙 (pt (hC (1 : ℕ)) (u (1 : ℕ))) :=
    arrIdIso (hC (1 : ℕ)) (u (1 : ℕ))
  exact exists_witness_functor (fun i => sq (hΦf (SegalGamma.segalMorphism 2 i)))
    (fun i => sq (hΦs _)) (fun i => sq (hΦm _)) (sq (hΦf SegalGamma.fold)) (sq (hΦs _))
    (sq (hΦm _))
    (fun i => (comp _ _ (SegalGamma.insertion_comp_segalMorphism_self i)).trans (hid _))
    (fun i => (comp _ _ (hinv i)).trans (hid _)) hcross
    (fun G i => nonempty_unit_right (T := MarkedBicat _) E E κ ε G i)
    (fun G i => nonempty_unit_left (T := MarkedBicat _) E E κ ε G i)

end Gamma

end FusionFieldTheory.Handles
