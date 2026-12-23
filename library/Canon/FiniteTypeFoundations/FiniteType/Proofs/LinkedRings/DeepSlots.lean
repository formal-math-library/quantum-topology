/-
Families of a depth in a variable band: their closure properties and the deletion of two of them.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandTransport
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.LeafSlide
import Canon.Lemmas.Braid.Mirror

/-!
# Deep families

A family of endomorphisms of a variable band and further objects is deep of depth `k` when it is
a pure braid of depth `k` of the variable and further bands, between morphisms which do not see
the variable.  The notion is the same in the mirrored category, and it is kept when the variable
is carried past bands and conjugated by a braid of the variable and these bands, and when the
variable goes into the slot of a leaf.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.IsHeadFamily`: a deep family.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsHeadFamily.pair_slotEq`: a clasped pair of deep families.
* `FiniteTypeFoundations.LinkedRings.isHeadFamily_slideFamily`: the leaf with a band in the slot.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {n k : ℕ}

/-- A word of crossings with all signs changed. -/
theorem permuteBy_flip {β : Type*} : ∀ (w : List (ℕ × Bool)) (L : List β),
    permuteBy (w.map fun c => (c.1, !c.2)) L = permuteBy w L
  | [], _ => rfl
  | c :: w, L => permuteBy_flip w (swapAt c.1 L)

/-- A crossing in the mirrored category is the opposite one. -/
theorem crossList_rev (p : Bool) : ∀ (i : ℕ) (L : List C),
    @crossList C _ _ (reverseBraiding C) p i L = crossList (!p) i L
  | 0, a :: b :: r => by cases p <;> rfl
  | i + 1, a :: r => congrArg (a ◁ ·) (crossList_rev p i r)
  | 0, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [] => rfl

/-- A word in the mirrored category is the word with all signs changed. -/
theorem crossTo_rev : ∀ (w : List (ℕ × Bool)) (L : List C),
    @crossTo C _ _ (reverseBraiding C) w L = crossTo (w.map fun c => (c.1, !c.2)) L
  | [], _ => rfl
  | c :: w, L => by
    have h := crossTo_rev w (swapAt c.1 L)
    show (⟨_, @crossList C _ _ (reverseBraiding C) c.2 c.1 L ≫
      @crossWord C _ _ (reverseBraiding C) w (swapAt c.1 L)⟩ :
        Σ M : List C, prodList L ⟶ prodList M) = _
    rw [crossList_rev]
    exact congrArg (afterTo (crossList (!c.2) c.1 L)) h

/-- The mirror image of a pure braid acts in the mirrored category as the braid. -/
theorem braidMap_rev (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n)) :
    @braidMap C _ _ (reverseBraiding C) n L hL
        ⟨_, BraidGroup.mirror_mem_pureBraidGroup x.2⟩ = braidMap L hL x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have hv : BraidGroup.mk n (FreeGroup.mk (v.map fun a => (a.1, !a.2))) ∈ PureBraidGroup n :=
    BraidGroup.mirror_mk_mk v ▸ BraidGroup.mirror_mem_pureBraidGroup hx
  have e : (⟨_, BraidGroup.mirror_mem_pureBraidGroup hx⟩ : ↥(PureBraidGroup n)) = ⟨_, hv⟩ :=
    Subtype.ext (BraidGroup.mirror_mk_mk v)
  simp only [braidMap, e, bandsHom_mk]
  refine @wordMap_eq C _ _ (reverseBraiding C) _ _ _ ?_
  rw [crossTo_rev, ← crossTo_eq_wordMap (permuteBy_positions_of_mem hx hL)]
  congr 1
  simp [positions, List.map_reverse, Function.comp_def]

/-- The mirror keeps the depth. -/
theorem mirror_mem_pureLCS {x : ↥(PureBraidGroup n)} (hx : x ∈ pureLCS n k) :
    (⟨_, BraidGroup.mirror_mem_pureBraidGroup x.2⟩ : ↥(PureBraidGroup n)) ∈ pureLCS n k :=
  Subgroup.map_mem_lowerCentralSeries (((BraidGroup.mirror n).comp
    (PureBraidGroup n).subtype).codRestrict (PureBraidGroup n)
      fun y => BraidGroup.mirror_mem_pureBraidGroup y.2) le_top hx

/-- A deep endomorphism of the mirrored category is deep. -/
theorem isDeepMap_of_rev {L : List C} {f : prodList L ⟶ prodList L}
    (hf : @IsDeepMap C _ _ (reverseBraiding C) k L f) : IsDeepMap k L f := by
  obtain ⟨x, hx, rfl⟩ := hf
  refine ⟨_, mirror_mem_pureLCS hx, ?_⟩
  refine (braidMap_rev L rfl _).symm.trans ?_
  refine congrArg (fun y => @braidMap C _ _ (reverseBraiding C) _ L rfl y) (Subtype.ext ?_)
  exact BraidGroup.mirror_mirror _

/-- The mirrored category exchanges the clasps. -/
theorem clasp_rev (σ : Bool) (A B : C) :
    @clasp C _ _ (reverseBraiding C) σ A B = clasp (!σ) A B := by
  cases σ <;> rfl

/-- Every pure braid has depth zero. -/
theorem pureLCS_zero_mem (x : ↥(PureBraidGroup n)) : x ∈ pureLCS n 0 := Subgroup.mem_top x

/-- The braid of a band twisted with a block of others. -/
theorem exists_claspBraid (q : Bool) : ∀ L : List C,
    ∃ y : ↥(PureBraidGroup (L.length + 1)), ∀ a : C,
      braidMap (a :: L) rfl y = clasp q a (prodList L) := by
  suffices h : ∀ L : List C, ∃ y : ↥(PureBraidGroup (L.length + 1)), ∀ a : C,
      braidMap (a :: L) rfl y = Pivotal.monodromy a (prodList L) by
    intro L
    obtain ⟨y, hy⟩ := h L
    cases q
    · refine ⟨y⁻¹, fun a => ?_⟩
      have e := (braidMap_mul (a :: L) rfl y y⁻¹).symm.trans
        ((congrArg (braidMap (a :: L) rfl) (mul_inv_cancel y)).trans (braidMap_one _ rfl))
      have go : ∀ {P : C} {m m' g : P ⟶ P}, m ≫ g = 𝟙 P → g ≫ m' = 𝟙 P → m = m' :=
        fun {P m m' g} h h' => by
          rw [← Category.comp_id m, ← h', ← Category.assoc, h, Category.id_comp]
      exact go e (g := braidMap (a :: L) rfl y) (by
        rw [hy a]; exact clasp_comp_not true a (prodList L))
    · exact ⟨y, hy⟩
  intro L
  induction L with
  | nil =>
    refine ⟨1, fun a => ?_⟩
    rw [braidMap_one]
    show 𝟙 (a ⊗ 𝟙_ C) = Pivotal.monodromy a (𝟙_ C)
    simp [Pivotal.monodromy]
  | cons b L ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨y', -, hy'⟩ : ∃ y' : ↥(PureBraidGroup ((b :: L).length + 1)),
        y' ∈ pureLCS ((b :: L).length + 1) 0 ∧ ∀ a : C, braidMap (a :: b :: L) rfl y' =
          (skipIso false [b] L a).inv ≫ prodList [b] ◁ braidMap (a :: L) rfl y ≫
            (skipIso false [b] L a).hom := exists_skipBraid false [b] L (pureLCS_zero_mem y)
    refine ⟨y' * ⟨BraidGroup.σ ⟨0, by simp⟩ ^ 2, PureBraidGroup.σ_sq_mem _⟩, fun a => ?_⟩
    rw [braidMap_mul]
    refine (congrArg₂ (· ≫ ·) (braidMap_σ_sq a b L rfl _ rfl) (hy' a)).trans ?_
    rw [hy a]
    refine (congrArg₂ (fun x z => _ ≫ x ≫ _ ≫ z) (skipIso_inv false [b] L a)
      (skipIso_hom false [b] L a)).trans ?_
    show ((α_ a b (prodList L)).inv ≫ Pivotal.monodromy a b ▷ prodList L ≫
        (α_ a b (prodList L)).hom) ≫
      (a ◁ (b ◁ (λ_ (prodList L)).inv ≫ (α_ b (𝟙_ C) (prodList L)).inv) ≫
        (α_ a (b ⊗ 𝟙_ C) (prodList L)).inv ≫ (β_ (b ⊗ 𝟙_ C) a).inv ▷ prodList L ≫
          (α_ (b ⊗ 𝟙_ C) a (prodList L)).hom) ≫
        (b ⊗ 𝟙_ C) ◁ Pivotal.monodromy a (prodList L) ≫
      ((α_ (b ⊗ 𝟙_ C) a (prodList L)).inv ≫ (β_ (b ⊗ 𝟙_ C) a).hom ▷ prodList L ≫
        (α_ a (b ⊗ 𝟙_ C) (prodList L)).hom ≫
          a ◁ ((α_ b (𝟙_ C) (prodList L)).hom ≫ b ◁ (λ_ (prodList L)).hom)) =
      Pivotal.monodromy a (b ⊗ prodList L)
    simp only [Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_hom,
      braiding_tensorUnit_left, braiding_inv_tensorUnit_left]
    calc _ = 𝟙 _ ⊗≫ (β_ a b).hom ▷ prodList L ⊗≫
          ((β_ b a).hom ≫ (β_ b a).inv) ▷ prodList L ⊗≫
          b ◁ ((β_ a (prodList L)).hom ≫ (β_ (prodList L) a).hom) ⊗≫
          (β_ b a).hom ▷ prodList L ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal

variable {Y : C}

/-- A family of the depth `k`: a pure braid of depth `k` of the variable and further bands,
between morphisms which do not see the variable. -/
def IsHeadFamily (k : ℕ) (W : ∀ a, a ⊗ Y ⟶ a ⊗ Y) : Prop :=
  ∃ (M : List C) (c : ↥(PureBraidGroup (M.length + 1))) (u : Y ⟶ prodList M)
    (v : prodList M ⟶ Y), c ∈ pureLCS (M.length + 1) k ∧
      ∀ a, W a = a ◁ u ≫ braidMap (a :: M) rfl c ≫ a ◁ v

/-- The mirrored category has the same deep families. -/
theorem isHeadFamily_rev {W : ∀ a, a ⊗ Y ⟶ a ⊗ Y} (hW : IsHeadFamily k W) :
    @IsHeadFamily C _ _ (reverseBraiding C) Y k W := by
  obtain ⟨M, c, u, v, hc, hW⟩ := hW
  refine ⟨M, _, u, v, mirror_mem_pureLCS hc, fun a => ?_⟩
  rw [hW, ← braidMap_rev]
  rfl

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}
variable {W : ∀ a, a ⊗ Y ⟶ a ⊗ Y}

/-- A pure braid is a word. -/
theorem exists_word_eq (x : ↥(PureBraidGroup n)) : ∃ v,
    ∃ h : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n,
      (⟨_, h⟩ : ↥(PureBraidGroup n)) = x := by
  obtain ⟨q, hq⟩ := BraidGroup.mk_surjective n x.1
  exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact x.2,
    Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩

/-- A deep family is an event family in the variable. -/
theorem IsHeadFamily.isEventFamily
    (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))
    (hW : IsHeadFamily k W) :
    IsEventFamily Ψ fun a => (β_ Y a).hom ≫ W a ≫ (β_ Y a).inv := by
  obtain ⟨M, c, u, v, -, hW⟩ := hW
  obtain ⟨vc, hvc, rfl⟩ := exists_word_eq c
  refine (((isEventFamily_whiskerRight (Ψ := Ψ) u).comp (isEventFamily_headFamily (L := M) hpair
    (permuteBy_positions_of_mem hvc List.length_range))).comp
      (isEventFamily_whiskerRight v)).congr fun a => ?_
  have go : ∀ {P : C} (p : Y ⟶ P) (B : a ⊗ P ⟶ a ⊗ P) (q : P ⟶ Y),
      (p ▷ a ≫ (β_ P a).hom ≫ B ≫ (β_ P a).inv) ≫ q ▷ a =
        (β_ Y a).hom ≫ (a ◁ p ≫ B ≫ a ◁ q) ≫ (β_ Y a).inv := fun p B q => by
    simp only [Category.assoc, ← BraidedCategory.braiding_inv_naturality_right,
      BraidedCategory.braiding_naturality_left_assoc]
  rw [hW a]
  refine Eq.trans ?_ (go u _ v)
  rw [show braidMap (a :: M) rfl ⟨_, hvc⟩ = wordMap (positions vc) (a :: M) from
    bandsHom_mk (a :: M) rfl vc hvc]
  rfl

/-- A deep family conjugated by the clasps of the variable with all the others. -/
theorem IsHeadFamily.clasp_conj (hW : IsHeadFamily k W) (q : Bool) :
    IsHeadFamily k fun a => clasp q a Y ≫ W a ≫ clasp (!q) a Y := by
  obtain ⟨M, c, u, v, hc, hW⟩ := hW
  obtain ⟨y, hy⟩ := exists_claspBraid q M
  refine ⟨M, y⁻¹ * c * y, u, v, ?_, fun a => ?_⟩
  · simpa using (inferInstance : (pureLCS (M.length + 1) k).Normal).conj_mem c hc y⁻¹
  · have go : ∀ {P : C} (p : Y ⟶ P) (B B₀ B₁ : a ⊗ P ⟶ a ⊗ P) (r : P ⟶ Y),
        B₀ = clasp q a P → B₁ ≫ B₀ = 𝟙 _ →
        clasp q a Y ≫ (a ◁ p ≫ B ≫ a ◁ r) ≫ clasp (!q) a Y =
          a ◁ p ≫ (B₀ ≫ B ≫ B₁) ≫ a ◁ r := fun {P} p B B₀ B₁ r h₀ h₁ => by
      have h₁' : B₁ = clasp (!q) a P := by
        rw [← Category.comp_id B₁, ← clasp_comp_not q a P, ← h₀, reassoc_of% h₁]
      have hu := clasp_naturality q (𝟙 a) p
      have hv := clasp_naturality (!q) (𝟙 a) r
      simp only [id_tensorHom] at hu hv
      subst h₀ h₁'
      simp only [Category.assoc]
      rw [← reassoc_of% hu, ← hv]
    show clasp q a Y ≫ W a ≫ clasp (!q) a Y = _
    rw [hW a, braidMap_mul, braidMap_mul]
    refine go u _ _ _ v (hy a) ?_
    exact (braidMap_mul (a :: M) rfl y y⁻¹).symm.trans
      ((congrArg (braidMap (a :: M) rfl) (mul_inv_cancel y)).trans (braidMap_one _ rfl))

/-- A family of a variable and `Y` beside further bands: the variable is carried past them and
the braid `e` of the variable and these bands conjugates it. -/
def skipFamily (O : List C) (e : ↥(PureBraidGroup (O.length + 1))) (W : ∀ a, a ⊗ Y ⟶ a ⊗ Y)
    (a : C) : a ⊗ (prodList O ⊗ Y) ⟶ a ⊗ (prodList O ⊗ Y) :=
  (α_ a (prodList O) Y).inv ≫
    (braidMap (a :: O) rfl e ≫ crossPair false a (prodList O)) ▷ Y ≫
      (α_ (prodList O) a Y).hom ≫ prodList O ◁ W a ≫ (α_ (prodList O) a Y).inv ≫
        (crossPair true (prodList O) a ≫ braidMap (a :: O) rfl e⁻¹) ▷ Y ≫
          (α_ a (prodList O) Y).hom

private theorem skip_aux {a Q R T : C} (u : Y ⟶ R) (v : R ⟶ Y) (i : Q ⊗ R ≅ T)
    (B : a ⊗ R ⟶ a ⊗ R) (E E' : a ⊗ Q ⟶ a ⊗ Q) :
    (α_ a Q Y).inv ≫ (E ≫ crossPair false a Q) ▷ Y ≫ (α_ Q a Y).hom ≫
      Q ◁ (a ◁ u ≫ B ≫ a ◁ v) ≫ (α_ Q a Y).inv ≫ (crossPair true Q a ≫ E') ▷ Y ≫
        (α_ a Q Y).hom =
    a ◁ (Q ◁ u ≫ i.hom) ≫
      (((a ◁ i.inv ≫ (α_ a Q R).inv) ≫ E ▷ R ≫ ((α_ a Q R).hom ≫ a ◁ i.hom)) ≫
      ((a ◁ i.inv ≫ (α_ a Q R).inv ≫ crossPair false a Q ▷ R ≫ (α_ Q a R).hom) ≫
        Q ◁ B ≫
        ((α_ Q a R).inv ≫ crossPair true Q a ▷ R ≫ (α_ a Q R).hom ≫ a ◁ i.hom)) ≫
      ((a ◁ i.inv ≫ (α_ a Q R).inv) ≫ E' ▷ R ≫ ((α_ a Q R).hom ≫ a ◁ i.hom))) ≫
        a ◁ (i.inv ≫ Q ◁ v) := by
  have i₁ : a ◁ i.hom ≫ a ◁ i.inv = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ ((E ≫ crossPair false a Q) ▷ Y ≫ (Q ⊗ a) ◁ u) ⊗≫ Q ◁ B ⊗≫
        ((Q ⊗ a) ◁ v ≫ (crossPair true Q a ≫ E') ▷ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((a ⊗ Q) ◁ u ≫ (E ≫ crossPair false a Q) ▷ R) ⊗≫ Q ◁ B ⊗≫
        ((crossPair true Q a ≫ E') ▷ R ≫ (a ⊗ Q) ◁ v) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange (crossPair true Q a ≫ E') v]
    _ = _ := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% i₁]
        monoidal

/-- A deep family beside further bands is deep. -/
theorem IsHeadFamily.skip (hW : IsHeadFamily k W) (O : List C)
    (e : ↥(PureBraidGroup (O.length + 1))) : IsHeadFamily k (skipFamily O e W) := by
  obtain ⟨M, c, u, v, hc, hW⟩ := hW
  obtain ⟨c', hc', hskip⟩ := exists_skipBraid false O M hc
  obtain ⟨e', -, happ⟩ := exists_appendBraid O M (pureLCS_zero_mem e)
  refine ⟨O ++ M, e'⁻¹ * c' * e', prodList O ◁ u ≫ (appendIso O M).hom,
    (appendIso O M).inv ≫ prodList O ◁ v, ?_, fun a => ?_⟩
  · simpa using (inferInstance : (pureLCS ((O ++ M).length + 1) k).Normal).conj_mem c' hc' e'⁻¹
  have inv_eq : ∀ {P : C} {m m' g : P ⟶ P}, m ≫ g = 𝟙 P → g ≫ m' = 𝟙 P → m = m' :=
    fun {P m m' g} h h' => by
      rw [← Category.comp_id m, ← h', ← Category.assoc, h, Category.id_comp]
  have happ' : braidMap (a :: (O ++ M)) rfl e'⁻¹ = (appendIso (a :: O) M).inv ≫
      braidMap (a :: O) rfl e⁻¹ ▷ prodList M ≫ (appendIso (a :: O) M).hom := by
    refine inv_eq (g := braidMap (a :: (O ++ M)) rfl e') ?_ ?_
    · rw [← braidMap_mul, mul_inv_cancel, braidMap_one]
    · have h₀ : braidMap (a :: O) rfl e ≫ braidMap (a :: O) rfl e⁻¹ = 𝟙 _ := by
        rw [← braidMap_mul, inv_mul_cancel, braidMap_one]
      rw [happ a]
      refine (Category.assoc _ _ _).trans ?_
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h₀]
      simp
  rw [braidMap_mul, braidMap_mul]
  refine Eq.trans ?_ (congrArg₂ (fun x y => a ◁ (prodList O ◁ u ≫ (appendIso O M).hom) ≫
    (x ≫ y ≫ braidMap (a :: (O ++ M)) rfl e'⁻¹) ≫ a ◁ ((appendIso O M).inv ≫ prodList O ◁ v))
      (happ a) (hskip a)).symm
  rw [happ', skipIso_inv, skipIso_hom, skipFamily, hW a]
  exact skip_aux u v (appendIso O M) _ _ _

/-- The leaf with a band `a` in the slot, read with the band on the left. -/
private theorem slide_aux {X l a P T R₁ : C} (u : X ⟶ P) (v : P ⟶ X)
    (B : (a ⊗ s) ⊗ P ⟶ (a ⊗ s) ⊗ P) (B' : a ⊗ (s ⊗ P) ⟶ a ⊗ (s ⊗ P))
    (hB : B' = (α_ a s P).inv ≫ B ≫ (α_ a s P).hom) (e : R₁ ≅ s' ⊗ l)
    (i : (s ⊗ P) ⊗ R₁ ≅ T) :
    (β_ (X ⊗ l) a).inv ≫ ((α_ X l a).hom ≫ X ◁ (β_ l a).hom ≫ (α_ X a l).inv ≫
      chain η ev ((α_ X a s).hom ≫ ((β_ X (a ⊗ s)).hom ≫ ((a ⊗ s) ◁ u ≫ B ≫ (a ⊗ s) ◁ v) ≫
        (β_ X (a ⊗ s)).inv) ≫ (α_ X a s).inv) (clasp false s' l) ≫
        (α_ X a l).hom ≫ X ◁ (β_ l a).inv ≫ (α_ X l a).inv) ≫ (β_ (X ⊗ l) a).hom =
    a ◁ (X ◁ ((λ_ l).inv ≫ η ▷ l ≫ (α_ s s' l).hom) ≫ (α_ X s (s' ⊗ l)).inv ≫
        ((β_ X s).hom ≫ s ◁ u) ▷ (s' ⊗ l) ≫ (s ⊗ P) ◁ e.inv ≫ i.hom) ≫
      ((a ◁ i.inv ≫ (α_ a (s ⊗ P) R₁).inv) ≫ B' ▷ R₁ ≫
        ((α_ a (s ⊗ P) R₁).hom ≫ a ◁ i.hom)) ≫
      a ◁ (i.inv ≫ (s ⊗ P) ◁ e.hom ≫ (s ◁ v ≫ (β_ X s).inv) ▷ (s' ⊗ l) ≫
        (α_ X s (s' ⊗ l)).hom ≫ X ◁ (s ◁ clasp false s' l ≫ (α_ s s' l).inv ≫ ev ▷ l ≫
          (λ_ l).hom)) := by
  subst hB
  have hf : (α_ X a s).hom ≫ ((β_ X (a ⊗ s)).hom ≫ ((a ⊗ s) ◁ u ≫ B ≫ (a ⊗ s) ◁ v) ≫
        (β_ X (a ⊗ s)).inv) ≫ (α_ X a s).inv =
      (β_ X a).hom ▷ s ≫ ((α_ a X s).hom ≫ a ◁ (β_ X s).hom ≫ (α_ a s X).inv ≫
        ((a ⊗ s) ◁ u ≫ B ≫ (a ⊗ s) ◁ v) ≫ (α_ a s X).hom ≫ a ◁ (β_ X s).inv ≫
          (α_ a X s).inv) ≫ (β_ X a).inv ▷ s := by
    simp only [BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal
  rw [hf, chain_whiskerRight]
  have cancel : ∀ (m : (a ⊗ X) ⊗ l ⟶ (a ⊗ X) ⊗ l),
      (β_ (X ⊗ l) a).inv ≫ ((α_ X l a).hom ≫ X ◁ (β_ l a).hom ≫ (α_ X a l).inv ≫
        ((β_ X a).hom ▷ l ≫ m ≫ (β_ X a).inv ▷ l) ≫ (α_ X a l).hom ≫ X ◁ (β_ l a).inv ≫
          (α_ X l a).inv) ≫ (β_ (X ⊗ l) a).hom = (α_ a X l).inv ≫ m ≫ (α_ a X l).hom := by
    intro m
    simp only [BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_left_inv]
    simp
  rw [cancel]
  have i₁ : a ◁ i.hom ≫ a ◁ i.inv = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  have e₁ : (a ⊗ (s ⊗ P)) ◁ e.inv ≫ (α_ a (s ⊗ P) R₁).hom = (α_ _ _ _).hom ≫
      a ◁ ((s ⊗ P) ◁ e.inv) := associator_naturality_right _ _ _
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% i₁]
  symm
  calc _ = 𝟙 _ ⊗≫ a ◁ X ◁ (η ▷ l) ⊗≫ a ◁ ((β_ X s).hom ≫ s ◁ u) ▷ (s' ⊗ l) ⊗≫
        ((a ⊗ (s ⊗ P)) ◁ e.inv ≫ ((α_ a s P).inv ≫ B ≫ (α_ a s P).hom) ▷ R₁) ⊗≫
        a ◁ ((s ⊗ P) ◁ e.hom ≫ (s ◁ v ≫ (β_ X s).inv) ▷ (s' ⊗ l)) ⊗≫
        a ◁ X ◁ (s ◁ clasp false s' l) ⊗≫ a ◁ X ◁ ev ▷ l ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ a ◁ X ◁ (η ▷ l) ⊗≫ a ◁ ((β_ X s).hom ≫ s ◁ u) ▷ (s' ⊗ l) ⊗≫
        ((α_ a s P).inv ≫ B ≫ (α_ a s P).hom) ▷ (s' ⊗ l) ⊗≫
        (a ⊗ (s ⊗ P)) ◁ (e.inv ≫ e.hom) ⊗≫
        a ◁ (s ◁ v ≫ (β_ X s).inv) ▷ (s' ⊗ l) ⊗≫
        a ◁ X ◁ (s ◁ clasp false s' l) ⊗≫ a ◁ X ◁ ev ▷ l ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [chain, MonoidalCategory.tensorHom_def]
        monoidal

/-- The leaf with a band in the slot, the clasps negative. -/
private theorem isHeadFamily_slideFamily_false {X : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hF : IsHeadFamily k fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom) (l : C) :
    IsHeadFamily k fun a => (β_ (X ⊗ l) a).inv ≫ slideFamily η ev false F l a ≫
      (β_ (X ⊗ l) a).hom := by
  obtain ⟨M, c, u, v, hc, hF⟩ := hF
  obtain ⟨c₁, hc₁, h₁⟩ := exists_cableBraid s M hc
  obtain ⟨c₂, hc₂, h₂⟩ := exists_appendBraid (s :: M) [s' ⊗ l] hc₁
  refine ⟨(s :: M) ++ [s' ⊗ l], c₂,
    X ◁ ((λ_ l).inv ≫ η ▷ l ≫ (α_ s s' l).hom) ≫ (α_ X s (s' ⊗ l)).inv ≫
      ((β_ X s).hom ≫ s ◁ u) ▷ (s' ⊗ l) ≫ (s ⊗ prodList M) ◁ (ρ_ (s' ⊗ l)).inv ≫
        (appendIso (s :: M) [s' ⊗ l]).hom,
    (appendIso (s :: M) [s' ⊗ l]).inv ≫ (s ⊗ prodList M) ◁ (ρ_ (s' ⊗ l)).hom ≫
      (s ◁ v ≫ (β_ X s).inv) ▷ (s' ⊗ l) ≫ (α_ X s (s' ⊗ l)).hom ≫
        X ◁ (s ◁ clasp false s' l ≫ (α_ s s' l).inv ≫ ev ▷ l ≫ (λ_ l).hom), hc₂, fun a => ?_⟩
  have hF' : F (a ⊗ s) = (β_ X (a ⊗ s)).hom ≫ ((a ⊗ s) ◁ u ≫
      braidMap ((a ⊗ s) :: M) rfl c ≫ (a ⊗ s) ◁ v) ≫ (β_ X (a ⊗ s)).inv := by
    rw [← hF (a ⊗ s)]; simp
  refine Eq.trans ?_ (congrArg (fun m => _ ≫ m ≫ _) (h₂ a)).symm
  simp only [slideFamily, hF']
  exact slide_aux u v _ _ (h₁ a) (ρ_ (s' ⊗ l)) (appendIso (s :: M) [s' ⊗ l])

/-- A deep family of the mirrored category is deep. -/
theorem IsHeadFamily.of_rev (hW : @IsHeadFamily C _ _ (reverseBraiding C) Y k W) :
    IsHeadFamily k W :=
  @isHeadFamily_rev C _ _ (reverseBraiding C) _ _ _ hW

/-- The mirrored category reads a deep family with the other crossing of the variable. -/
theorem IsHeadFamily.rev_braiding {X : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hF : IsHeadFamily k fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom) :
    IsHeadFamily k fun a => (β_ a X).hom ≫ F a ≫ (β_ a X).inv := by
  refine (congrArg (IsHeadFamily k) (funext fun a => ?_)).mp (hF.clasp_conj true)
  simp [clasp, Pivotal.monodromy]

/-- **The leaf with a band in the slot is deep in the band.** -/
theorem isHeadFamily_slideFamily (σ : Bool) {X : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hF : IsHeadFamily k fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom) (l : C) :
    IsHeadFamily k fun a => (β_ (X ⊗ l) a).inv ≫ slideFamily η ev σ F l a ≫
      (β_ (X ⊗ l) a).hom := by
  cases σ
  · exact isHeadFamily_slideFamily_false hF l
  · have h := IsHeadFamily.of_rev (@isHeadFamily_slideFamily_false C _ _ (reverseBraiding C) k s s'
      η ev X F (isHeadFamily_rev hF.rev_braiding) l)
    have h' : IsHeadFamily k fun a => (β_ a (X ⊗ l)).hom ≫ slideFamily η ev true F l a ≫
        (β_ a (X ⊗ l)).inv := by
      refine (congrArg (IsHeadFamily k) (funext fun a => ?_)).mp h
      simp only [slideFamily, clasp_rev]
      rfl
    refine (congrArg (IsHeadFamily k) (funext fun a => ?_)).mp (h'.clasp_conj false)
    simp [clasp, Pivotal.monodromy]

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
private theorem pair_slotEq_false {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X : C} {H : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hH : IsHeadFamily i fun a => (β_ X a).inv ≫ H a ≫ (β_ X a).hom)
    (hW : IsHeadFamily j W) :
    SlotEq Ψ (chain η ev (H s) (chain η ev (clasp false s' s) (W s')))
      (((ρ_ X).inv ≫ H (𝟙_ C) ≫ (ρ_ X).hom) ⊗ₘ ((λ_ Y).inv ≫ W (𝟙_ C) ≫ (λ_ Y).hom)) := by
  obtain ⟨M, c, u, v, hc, hH⟩ := hH
  obtain ⟨N, d, p, q, hd, hW⟩ := hW
  have hH' : ∀ a, H a = u ▷ a ≫ slotFamily M c a ≫ v ▷ a := fun a => by
    have h : H a = (β_ X a).hom ≫ (a ◁ u ≫ braidMap (a :: M) rfl c ≫ a ◁ v) ≫ (β_ X a).inv := by
      rw [← hH a]; simp
    have go : ∀ (B : a ⊗ prodList M ⟶ a ⊗ prodList M),
        (β_ X a).hom ≫ (a ◁ u ≫ B ≫ a ◁ v) ≫ (β_ X a).inv =
          u ▷ a ≫ ((β_ (prodList M) a).hom ≫ B ≫ (β_ (prodList M) a).inv) ≫ v ▷ a := fun B => by
      simp only [Category.assoc, ← BraidedCategory.braiding_inv_naturality_right,
        BraidedCategory.braiding_naturality_left_assoc]
    exact h.trans (go _)
  have hlhs : chain η ev (H s) (chain η ev (clasp false s' s) (W s')) =
      u ▷ Y ≫ (prodList M ◁ p ≫ chain η ev (slotFamily M c s)
        (chain η ev (clasp false s' s) (braidMap (s' :: N) rfl d)) ≫ prodList M ◁ q) ≫ v ▷ Y := by
    have go : ∀ (D : s' ⊗ prodList N ⟶ s' ⊗ prodList N) (S : prodList M ⊗ s ⟶ prodList M ⊗ s),
        chain η ev (u ▷ s ≫ S ≫ v ▷ s) (chain η ev (clasp false s' s) (s' ◁ p ≫ D ≫ s' ◁ q)) =
          u ▷ Y ≫ (prodList M ◁ p ≫ chain η ev S (chain η ev (clasp false s' s) D) ≫
            prodList M ◁ q) ≫ v ▷ Y := fun D S => by
      rw [chain_whiskerRight, chain_whiskerLeft, chain_whiskerLeft]
    rw [hH', hW]
    exact go _ _
  refine (SlotEq.of_eq hlhs).trans (((((claspedPair_slotEq hpair hj hdeep M N hc hd).comp_right
    _).comp_left _).comp_right _).comp_left _ |>.trans (.of_eq ?_))
  have go : ∀ (S : prodList M ⊗ 𝟙_ C ⟶ prodList M ⊗ 𝟙_ C)
      (D : 𝟙_ C ⊗ prodList N ⟶ 𝟙_ C ⊗ prodList N),
      u ▷ Y ≫ (prodList M ◁ p ≫ (((ρ_ (prodList M)).inv ≫ S ≫ (ρ_ (prodList M)).hom) ⊗ₘ
        ((λ_ (prodList N)).inv ≫ D ≫ (λ_ (prodList N)).hom)) ≫ prodList M ◁ q) ≫ v ▷ Y =
      ((ρ_ X).inv ≫ (u ▷ 𝟙_ C ≫ S ≫ v ▷ 𝟙_ C) ≫ (ρ_ X).hom) ⊗ₘ
        ((λ_ Y).inv ≫ (𝟙_ C ◁ p ≫ D ≫ 𝟙_ C ◁ q) ≫ (λ_ Y).hom) := fun S D => by
    have hX : (ρ_ X).inv ≫ (u ▷ 𝟙_ C ≫ S ≫ v ▷ 𝟙_ C) ≫ (ρ_ X).hom =
        u ≫ ((ρ_ (prodList M)).inv ≫ S ≫ (ρ_ (prodList M)).hom) ≫ v := by
      simp only [Category.assoc, MonoidalCategory.rightUnitor_naturality]
      rw [← rightUnitor_inv_naturality_assoc]
    have hY : (λ_ Y).inv ≫ (𝟙_ C ◁ p ≫ D ≫ 𝟙_ C ◁ q) ≫ (λ_ Y).hom =
        p ≫ ((λ_ (prodList N)).inv ≫ D ≫ (λ_ (prodList N)).hom) ≫ q := by
      simp only [Category.assoc, MonoidalCategory.leftUnitor_naturality]
      rw [← leftUnitor_inv_naturality_assoc]
    rw [hX, hY]
    generalize (ρ_ (prodList M)).inv ≫ S ≫ (ρ_ (prodList M)).hom = f
    generalize (λ_ (prodList N)).inv ≫ D ≫ (λ_ (prodList N)).hom = g
    simp [← tensorHom_id, ← id_tensorHom]
  rw [hH', hW]
  exact go _ _

include hpair in
/-- **A clasped pair of deep families is deleted**, whatever the sign of the clasp. -/
theorem IsHeadFamily.pair_slotEq {i j : ℕ} (τ : Bool) (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X : C} {H : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hH : IsHeadFamily i fun a => (β_ X a).inv ≫ H a ≫ (β_ X a).hom)
    (hW : IsHeadFamily j W) :
    SlotEq Ψ (chain η ev (H s) (chain η ev (clasp τ s' s) (W s')))
      (((ρ_ X).inv ≫ H (𝟙_ C) ≫ (ρ_ X).hom) ⊗ₘ ((λ_ Y).inv ≫ W (𝟙_ C) ≫ (λ_ Y).hom)) := by
  cases τ
  · exact pair_slotEq_false hpair hj hdeep hH hW
  · have hpair' : ∀ σ B E, SlotEq Ψ (@linkedPair C _ _ (reverseBraiding C) s s' η ev σ B E)
        (@clasp C _ _ (reverseBraiding C) σ B E) := fun σ B E => by
      simp only [linkedPair, clasp_rev]
      exact hpair (!σ) B E
    have h := @pair_slotEq_false C _ _ (reverseBraiding C) Y v w α Ψ s s' η ev W hpair' i j hj
      (fun L f hf => hdeep L f (isDeepMap_of_rev hf)) X H
      (isHeadFamily_rev hH.rev_braiding) (isHeadFamily_rev hW)
    simpa only [clasp_rev, Bool.not_false] using h

include hpair in
/-- **A deep family linked with a deep leaf is deleted.** -/
theorem IsHeadFamily.leaf_slotEq {i j : ℕ} (σ : Bool) (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hW : IsHeadFamily j W) (l : C) :
    SlotEq Ψ (leafFamily η ev σ F l ▷ Y ≫ (α_ X l Y).hom ≫ X ◁ W l ≫ (α_ X l Y).inv)
      (leafFamily η ev σ F l ⊗ₘ ((λ_ Y).inv ≫ W (𝟙_ C) ≫ (λ_ Y).hom)) := by
  have hev : IsEventFamily Ψ F := by
    refine (hF.isEventFamily hpair).congr fun a => ?_
    simp
  refine (slide_chain_slotEq η ev hpair hev σ W (hW.isEventFamily hpair)).symm.trans
    ((IsHeadFamily.pair_slotEq hpair (!σ) hj hdeep (isHeadFamily_slideFamily σ hF l) hW).trans ?_)
  have hone : SlotEq Ψ
      ((ρ_ (X ⊗ l)).inv ≫ slideFamily η ev σ F l (𝟙_ C) ≫ (ρ_ (X ⊗ l)).hom)
      (leafFamily η ev σ F l) := by
    refine ((((slideFamily_slotEq η ev hpair hev σ l (𝟙_ C)).comp_right _).comp_left _)).trans
      (.of_eq ?_)
    have e : clasp σ l (𝟙_ C) = 𝟙 _ := by
      cases σ <;> simp [clasp, Pivotal.monodromy]
    rw [e]
    monoidal
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  refine SlotEq.comp_right ?_ _
  have key : ∀ m : X ⊗ l ⟶ X ⊗ l,
      m ▷ Y = (λ_ _).inv ▷ Y ≫ (𝟙_ C ◁ m) ▷ Y ≫ (λ_ _).hom ▷ Y := fun m => by monoidal
  rw [key, key (leafFamily η ev σ F l)]
  exact hone.frame _ _ _ _

end FiniteTypeFoundations.LinkedRings

end
