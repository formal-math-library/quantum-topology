/-
Motions of the standard surfaces are diffeomorphisms with the values of the model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Standard.Front
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# Motions in a model

The twists of the tubes, loops and joining tubes of a row of tori lie in the subgroup generated
by those which Humphries' labels name.  So, when the mapping class groups of the standard
components act with these as values, every motion between standard closed composites is the cell
named by a componentwise datum of mapping classes: it is the value of a diffeomorphism of standard
surfaces.

## Main definitions

* `BordismPresentation.StandardPiece.IsMotion`: the paragraphs with the values of motions.

## Main results

* `StandardPiece.componentTwists_le`: the twists lie in the subgroup of the named ones.
* `StandardPiece.exists_moveValue_of_isMotionCell`: a motion is named by a datum.
* `StandardPiece.map_eq_of_isMotion`: the values of the classes of the motions.
* `StandardPiece.exists_isStandardComposite`: standard cells between standard closed composites
  are values of composites of the standard paragraphs and paragraphs of motions.
-/

open CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass Surface.Wajnryb

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass Componentwise StandardAction
open TwoBordism (Class)

section Twists

variable {G : Type*} [Group G] {K : Subgroup G} {x : ℕ → G} {g : ℕ}

/-- The labels of Humphries' configuration. -/
theorem label_mem {i : ℕ} (hi : i ≤ 2 * g) (h : 1 ≤ i ∨ 2 ≤ g) :
    i ∈ Surface.humphriesIndices g := by
  simp only [Surface.humphriesIndices]
  split <;> simp only [Finset.mem_range, Finset.mem_Icc] <;> omega

/-- A subgroup with the members named by Humphries' labels has the curves round the first holes. -/
theorem holesWord_mem (hx : ∀ i ∈ Surface.humphriesIndices g, x i ∈ K) :
    ∀ {j : ℕ}, j ≤ g → holesWord x j ∈ K
  | 0, _ => one_mem K
  | 1, hj => hx 1 (label_mem (by omega) (by omega))
  | 2, hj => hx 0 (label_mem (by omega) (by omega))
  | j + 3, hj => by
    have h2 := holesWord_mem hx (j := j + 2) (by omega)
    have h1 := holesWord_mem hx (j := j + 1) (by omega)
    have hc : ∀ a, 2 ≤ a → a ≤ 6 → x (2 * j + a) ∈ K := fun a ha ha' =>
      hx _ (label_mem (by omega) (by omega))
    have hy : ∀ a, a ≤ 6 → (if a = 0 then holesWord x (j + 2)
        else if a = 1 then holesWord x (j + 1) else x (2 * j + a)) ∈ K := fun a ha => by
      split_ifs with h0 h0'
      exacts [h2, h1, hc a (by omega) ha]
    simp only [holesWord]
    refine mul_mem (mul_mem ?_ h2) (inv_mem ?_) <;>
    · unfold widenMover
      beta_reduce
      repeat' first
        | exact hy _ (by norm_num)
        | apply mul_mem
        | apply inv_mem

variable {T : HandleData G}

/-- A subgroup with the twists named by Humphries' labels has the meridians, loops and joining
curves of all handles, and the prefixes. -/
theorem mem_of_chainTwist_mem (hT : T.IsClosedHandleTwists g)
    (hx : ∀ i ∈ Surface.humphriesIndices g, T.chainTwist i ∈ K) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ g) : T.d k ∈ K ∧ T.e k ∈ K ∧ T.b k ∈ K ∧ (k < g → T.a k ∈ K) := by
  have hb : ∀ k, 1 ≤ k → k ≤ g → T.b k ∈ K := fun k hk hk' => by
    rw [← HandleData.chainTwist_even hk]
    exact hx _ (label_mem (by omega) (by omega))
  have ha : ∀ k, 1 ≤ k → k < g → T.a k ∈ K := fun k hk hk' => by
    rw [← HandleData.chainTwist_odd hk]
    exact hx _ (label_mem (by omega) (by omega))
  have he : T.e k ∈ K := hT.toIsHandleTwists.holesWord_eq hk hk' ▸ holesWord_mem hx hk'
  have hd1 : T.d 1 ∈ K := hx 1 (label_mem (by omega) (by omega))
  have htb : ∀ m, m ≤ g → T.thereBack m ∈ K := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      match m, ih, hm with
      | 0, _, _ => exact one_mem K
      | 1, _, hm => exact mul_mem (mul_mem (hb 1 le_rfl hm) (mul_mem hd1 hd1)) (hb 1 le_rfl hm)
      | m + 2, ih, hm =>
        exact mul_mem (mul_mem (hb _ (by omega) hm) (mul_mem (mul_mem (ha _ (by omega) (by omega))
          (ih (m + 1) (by omega) (by omega))) (ha _ (by omega) (by omega))))
          (hb _ (by omega) hm)
  refine ⟨?_, he, hb k hk hk', ha k hk⟩
  rw [eq_inv_mul_iff_mul_eq.2 (hT.toIsHandleTwists.swap hk hk').1]
  exact mul_mem (inv_mem (htb k hk')) (mul_mem he (htb k hk'))

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Nothing sits at a torus beyond the row. -/
theorem torusAt_eq_one : ∀ {g k : ℕ}, k = 0 ∨ g < k → torusAt D g k = 1
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | g + 1, 1, h => absurd h (by omega)
  | g + 1, k + 2, h => by
    show (beforeHom (torus D) (tower D g)).comp (torusAt D g (k + 1)) = 1
    rw [torusAt_eq_one (g := g) (k := k + 1) (by omega), MonoidHom.comp_one]

/-- Nothing sits at a pair of tori beyond the row. -/
theorem joinAt_eq_one : ∀ {g k : ℕ}, k = 0 ∨ g ≤ k → joinAt D g k = 1
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | 1, 1, _ => rfl
  | g + 2, 1, h => absurd h (by omega)
  | g + 1, k + 2, h => by
    show (beforeHom (torus D) (tower D g)).comp (joinAt D g (k + 1)) = 1
    rw [joinAt_eq_one (g := g) (k := k + 1) (by omega), MonoidHom.comp_one]

variable (h : D.IsRibbon) {b : Aut (torus D)}
  (middle : Aut ((torus D ≫ torus D) ≫ torus D))

/-- **The twists of a component** are products of those named by Humphries' labels. -/
theorem componentTwists_le (hb : b.hom = D.dehnTwistA)
    (hT : 1 ≤ g → (torusRow D h b middle g).toHandleData.IsClosedHandleTwists g) :
    Push.componentTwists D h g ≤ Subgroup.closure
      ((torusRow D h b middle g).toHandleData.chainTwist '' Surface.humphriesIndices g) := by
  refine (Subgroup.closure_le _).2 ?_
  have key : ∀ k, 1 ≤ k → k ≤ g → _ := fun k hk hk' =>
    mem_of_chainTwist_mem (hT (by omega)) (K := Subgroup.closure
      ((torusRow D h b middle g).toHandleData.chainTwist '' Surface.humphriesIndices g))
      (fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩) hk hk'
  have out : ∀ k (y : Aut (torus D)), ¬(1 ≤ k ∧ k ≤ g) →
      surfaceHom D g (torusAt D g k y) = 1 := fun k y hk => by
    rw [torusAt_eq_one D (by omega), MonoidHom.one_apply, map_one]
  rintro x ⟨k, rfl | rfl | rfl | ⟨b', hb', rfl⟩⟩
  · by_cases hk : 1 ≤ k ∧ k ≤ g
    · exact (key k hk.1 hk.2).2.1
    · exact out k _ hk ▸ one_mem _
  · by_cases hk : 1 ≤ k ∧ k ≤ g
    · exact (key k hk.1 hk.2).1
    · exact out k _ hk ▸ one_mem _
  · by_cases hk : 1 ≤ k ∧ k < g
    · exact (key k hk.1 hk.2.le).2.2.2 hk.2
    · rw [joinAt_eq_one D (by omega), MonoidHom.one_apply, map_one]
      exact one_mem _
  · obtain rfl : b' = b := Iso.ext (hb'.trans hb.symm)
    by_cases hk : 1 ≤ k ∧ k ≤ g
    · exact (key k hk.1 hk.2).2.2.1
    · exact out k _ hk ▸ one_mem _

end Twists

/-- A member of a subgroup generated by elements with values in a range has such a value. -/
theorem exists_heq_of_mem_closure {C : Type*} [Category C] {X Y : C} (e : X = Y) {M : Type*}
    [Group M] (f : M →* Aut Y) {s : Set (Aut X)} (hs : ∀ x ∈ s, ∃ u, HEq x.hom (f u).hom)
    {x : Aut X} (hx : x ∈ Subgroup.closure s) : ∃ u, HEq x.hom (f u).hom := by
  subst e
  have hle : Subgroup.closure s ≤ f.range := (Subgroup.closure_le _).2 fun y hy => by
    obtain ⟨u, hu⟩ := hs y hy
    exact ⟨u, (Iso.ext (eq_of_heq hu)).symm⟩
  obtain ⟨u, rfl⟩ := hle hx
  exact ⟨u, HEq.rfl⟩

section Monoidal

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- One factor moved, read along an isomorphism of the rest. -/
theorem whisker_first {a R S : C} (e : R ≅ S) (u : a ⟶ a) {v : R ⟶ R} (hv : v = 𝟙 R) :
    a ◁ e.inv ≫ ((u ⊗ₘ v) ≫ 𝟙 _) ≫ a ◁ e.hom = u ▷ S := by
  subst hv
  rw [Category.comp_id, tensorHom_id, MonoidalCategory.whisker_exchange_assoc]
  simp

/-- The first factor kept, read along isomorphisms of the rest. -/
theorem whisker_rest (a : C) {R R' S S' : C} (e : R ≅ S) (e' : R' ≅ S') (v : R ⟶ R') :
    a ◁ e.inv ≫ ((𝟙 a ⊗ₘ v) ≫ 𝟙 _) ≫ a ◁ e'.hom = a ◁ (e.inv ≫ v ≫ e'.hom) := by
  simp

/-- The first two factors exchanged, read along an isomorphism of the rest. -/
theorem whisker_swap [SymmetricCategory C] (a b : C) {R S : C} (e : R ≅ S) {v : R ⟶ R}
    (hv : v = 𝟙 R) :
    a ◁ b ◁ e.inv ≫ ((𝟙 a ⊗ₘ ((𝟙 b ⊗ₘ v) ≫ 𝟙 _)) ≫ swapHead a b R ≫ b ◁ 𝟙 _) ≫
        b ◁ a ◁ e.hom = (α_ a b S).inv ≫ (β_ a b).hom ▷ S ≫ (α_ b a S).hom := by
  subst hv
  simp only [Category.comp_id, id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← swapHead_natural, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
  simp [swapHead]

end Monoidal

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

/-- The value of a standard sentence in a model is the closed composite of its data. -/
theorem sentence_closedStandard_model : ∀ hs : List ℕ,
    φ.sentence (closedStandard hs) = StandardHandle.closed (dataOfModel φ) hs
  | [] => rfl
  | g :: hs => congrArg₂ (· ≫ ·) (sentence_closedComponent_model φ g).symm
      (sentence_closedStandard_model hs)

/-- The paragraphs with the values of motions. -/
def IsMotion (hs hs' : List ℕ) (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂
    (closedStandard hs) (closedStandard hs')) : Prop :=
  ∃ z, Push.IsMotionCell (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 hs hs' z ∧
    HEq (φ.paragraph p) z

/-- **Standard cells are values of standard composites**, if every cell between standard values
is the value of a paragraph. -/
theorem exists_isStandardComposite (hsurj : ∀ hs hs' : List ℕ, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs)
        (closedStandard hs') => φ.paragraph p)
    {hs hs' : List ℕ} {z} (hz : Push.IsStandardCell (dataOfModel φ)
      (isAnomalyFree_dataOfModel φ).1.1 hs hs' z) :
    ∃ r, IsStandardComposite (IsStandardCell (IsMotion φ)) (hs := hs) (hs' := hs') r ∧
      HEq (φ.paragraph r) z := by
  have hone : ∀ {hs hs' : List ℕ} {p z}, IsStandardCell (IsMotion φ) hs hs' p →
      HEq (φ.paragraph p) (z : StandardHandle.closed (dataOfModel φ) hs ⟶
        StandardHandle.closed (dataOfModel φ) hs') →
      ∃ r, IsStandardComposite (IsStandardCell (IsMotion φ)) (hs := hs) (hs' := hs') r ∧
        HEq (φ.paragraph r) z := by
    intro hs hs' p z hp hv
    refine ⟨p.append (.idCell (closedStandard hs)), .append (.idCell hs) hp, ?_⟩
    exact (heq_of_eq ((N.evalParagraph_append φ.obj φ.hom φ.hom₂ p (.idCell _)).trans
      ((congrArg (· ≫ _) (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _)).trans
        (Category.id_comp _)))).trans hv
  have hfront : ∀ {hs hs' : List ℕ} {z}, Push.IsFrontCell (dataOfModel φ)
      (isAnomalyFree_dataOfModel φ).1.1 hs hs' z →
      ∃ r, IsStandardComposite (IsStandardCell (IsMotion φ)) (hs := hs) (hs' := hs') r ∧
        HEq (φ.paragraph r) z := by
    intro l l' z hz
    cases hz with
    | birth =>
      exact hone (.piece (.birth l))
        ((paragraph_heq_dataValue φ _).trans (dataValue_birthPara_heq _ l).1)
    | death =>
      exact hone (.piece (.death l'))
        ((paragraph_heq_dataValue φ _).trans (dataValue_birthPara_heq _ l').2)
    | genus a hs =>
      exact hone (.piece (.genus a hs))
        ((paragraph_heq_dataValue φ _).trans (dataValue_genusPara_heq _ a hs).1)
    | lower a hs =>
      exact hone (.piece (.lower a hs))
        ((paragraph_heq_dataValue φ _).trans (dataValue_genusPara_heq _ a hs).2)
    | join a b hs =>
      exact hone (.piece (.join a b hs))
        ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ a b hs).1)
    | split a b hs =>
      exact hone (.piece (.split a b hs))
        ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ a b hs).2)
    | motion hm =>
      obtain ⟨p, hp⟩ := hsurj l l' ((eqToIso (sentence_closedStandard_model φ l)).hom ≫ z ≫
        (eqToIso (sentence_closedStandard_model φ l')).inv)
      have hv : HEq (φ.paragraph p) z := by
        refine (heq_of_eq hp).trans ?_
        have key : ∀ {A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
            (hA : A = A') (hB : B = B') (y : A' ⟶ B'),
            HEq ((eqToIso hA).hom ≫ y ≫ (eqToIso hB).inv) y := by
          rintro _ _ _ _ rfl rfl y
          simp
        exact key _ _ z
      exact hone (.other ⟨z, hm, hv⟩) hv
  replace hz := Push.IsStandardCell.isComposite_front hz
  induction hz with
  | id =>
    refine ⟨.idCell _, .idCell _, ?_⟩
    have key : ∀ {A A' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit},
        A = A' → HEq (𝟙 A) (𝟙 A') := by
      rintro _ _ rfl
      rfl
    exact (heq_of_eq (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _)).trans
      (key (sentence_closedStandard_model φ _))
  | append _ hy ih =>
    obtain ⟨r, hr, er⟩ := ih
    obtain ⟨s, hs₁, es⟩ := hfront hy
    obtain ⟨t, ht, et⟩ := Push.exists_append (κ := φ) hr hs₁
    have key : ∀ {A A' B B' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ C} {g' : B' ⟶ C'}, A = A' → B = B' → C = C' →
        HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl h h'
      rw [eq_of_heq h, eq_of_heq h']
    exact ⟨t, ht, (heq_of_eq et).trans (key (sentence_closedStandard_model φ _)
      (sentence_closedStandard_model φ _) (sentence_closedStandard_model φ _) er es)⟩

variable {φ₀ φ}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}

/-- **A motion is named by a componentwise datum**, if the mapping class groups of the components
act with the twists named by Humphries' labels among their values. -/
theorem exists_moveValue_of_isMotionCell {b : Aut (torus (dataOfModel φ))}
    (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
    {hs hs' : List ℕ} {z} (hz : Push.IsMotionCell (dataOfModel φ)
      (isAnomalyFree_dataOfModel φ).1.1 hs hs' z) :
    ∃ m : Move (componentMod φ₀) hs hs', HEq (moveValue φ₀ φ ρ m) z := by
  have hid : ∀ A, (Move.id (G := componentMod φ₀) A).value (componentValue φ)
      (fun h g => (ρ h g).hom) = 𝟙 _ := fun A =>
    Move.value_id (componentValue φ) (fun h g => (ρ h g).hom)
      (fun h => (congrArg Iso.hom (map_one (ρ h)) :)) A
  have h1 : ∀ h, (ρ h 1).hom = 𝟙 _ := fun h => congrArg Iso.hom (map_one (ρ h))
  induction hz with
  | twist g hs hx =>
    obtain ⟨u, hu⟩ := exists_heq_of_mem_closure (sentence_closedComponent_model φ g) (ρ g)
      (by
        rintro _ ⟨i, hi, rfl⟩
        rcases Nat.eq_zero_or_pos g with rfl | hg
        · simp [Surface.humphriesIndices] at hi
        · obtain ⟨u, hu⟩ := hrow g hg i hi
          exact ⟨u, hu.symm⟩)
      (componentTwists_le _ _ middle hb (hT g) hx)
    refine ⟨.cons u .head (Move.id hs), ?_⟩
    have key : ∀ {X X' S S' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {y : X ⟶ X} {y' : X' ⟶ X'}, X = X' → S = S' → HEq y y' → HEq (y ▷ S) (y' ▷ S') := by
      rintro _ _ _ _ _ _ rfl rfl h
      rw [eq_of_heq h]
    exact (heq_of_eq (whisker_first (prodIso φ hs) _ (hid hs))).trans
      (key (sentence_closedComponent_model φ g).symm (sentence_closedStandard_model φ hs) hu.symm)
  | swap a c hs =>
    refine ⟨.cons 1 (.skip .head) (.cons 1 .head (Move.id hs)), ?_⟩
    have key : ∀ {X X' Y Y' S S' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit},
        X = X' → Y = Y' → S = S' →
        HEq ((α_ X Y S).inv ≫
            (Canon.SymmetricMonoidalBicategory.endUnitBraiding X Y).hom ▷ S ≫ (α_ Y X S).hom)
          ((α_ X' Y' S').inv ≫
            (Canon.SymmetricMonoidalBicategory.endUnitBraiding X' Y').hom ▷ S' ≫
              (α_ Y' X' S').hom) := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    refine (heq_of_eq ?_).trans (key (sentence_closedComponent_model φ a).symm
      (sentence_closedComponent_model φ c).symm (sentence_closedStandard_model φ hs))
    show between φ (A := a :: c :: hs) (B := c :: a :: hs) _ = _
    dsimp only [Move.value, Ins.value]
    rw [h1 a, h1 c]
    exact whisker_swap (componentValue φ a) (componentValue φ c) (prodIso φ hs) (hid hs)
  | @behind g hs hs' z hz ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨.cons 1 .head m, ?_⟩
    have key : ∀ {X X' S S' T T' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {y : S ⟶ T} {y' : S' ⟶ T'}, X = X' → S = S' → T = T' → HEq y y' →
          HEq (X ◁ y) (X' ◁ y') := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl h
      rw [eq_of_heq h]
    refine (heq_of_eq ?_).trans (key (sentence_closedComponent_model φ g).symm
      (sentence_closedStandard_model φ hs) (sentence_closedStandard_model φ hs') hm)
    show between φ (A := g :: hs) (B := g :: hs') _ = _
    dsimp only [Move.value, Ins.value]
    rw [h1 g]
    exact whisker_rest (componentValue φ g) (prodIso φ hs) (prodIso φ hs') _

/-- **The motions get the values of the model**: on the class of a paragraph with the value of a
motion the value of diffeomorphisms is that of the paragraph. -/
theorem map_eq_of_isMotion (H : IsComponentAction φ₀ φ ρ) {b : Aut (torus (dataOfModel φ))}
    (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
    {hs hs' : List ℕ} (p) (hp : IsMotion φ hs hs' p)
    (x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs') (hx : toClass x = φ₀.paragraph p) :
    ∃ hd, StandardAction.map H x hd = φ.paragraph p := by
  obtain ⟨z, hz, hpz⟩ := hp
  obtain ⟨m, hm⟩ := exists_moveValue_of_isMotionCell hb hT hrow hz
  have e : moveValue φ₀ φ ρ m = φ.paragraph p := eq_of_heq (hm.trans hpz.symm)
  obtain ⟨q, hq⟩ := exists_isLifted φ₀ φ ρ H.surjective H.isLift m
  obtain ⟨p', hp', hp₀⟩ := id hq
  have hc : toClass x = Class.ofDiffeo q :=
    hx.trans ((H.le p p' (e.symm.trans hp'.symm)).trans hp₀)
  have hd : diffeoClasses 2 x := ⟨surfaceDiffeo q, preserves_surfaceDiffeo q,
    toClass_injective (hc.trans ((congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => by
      show q z = (surfaceEquiv _).symm (surfaceDiffeo q (surfaceEquiv _ z))
      simp [surfaceDiffeo])).trans
        (toClass_ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)).symm))⟩
  exact ⟨hd, (map_eq_of_isLifted H hd hq hc).trans e⟩

end BordismPresentation.StandardPiece
