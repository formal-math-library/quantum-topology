/-
The conjugate of a double braiding by a deep braid, inside an event of a deep family.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepMoves
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.SlotEvent

/-!
# A deep conjugate inside a deep event

Let a family of depth `i` have an event form, and let the object of the event be the first band of
a product of bands.  There the double braiding of the first two bands may be conjugated by a braid
of depth `m`, up to replacements of depth `i + m + 1`: the two rings of the double braiding pass
the braid, which becomes its cables, and what then separates the cable from its inverse is the
family at two legs, which commutes with it up to that depth.

## Main results

* `FiniteTypeFoundations.LinkedRings.inEvent_slotEq_conj`: the double braiding of the first two.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}

/-- A family whose variable is the first band of a word. -/
def headFamily (ws : List (ℕ × Bool)) (L : List C) (a : C) : prodList L ⊗ a ⟶ prodList L ⊗ a :=
  (β_ (prodList L) a).hom ≫ wordMap ws (a :: L) ≫ (β_ (prodList L) a).inv

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- A pure word is an event family in its first band. -/
theorem isEventFamily_headFamily {ws : List (ℕ × Bool)} {L : List C}
    (hw : permuteBy ws (List.range (L.length + 1)) = List.range (L.length + 1)) :
    IsEventFamily Ψ (headFamily ws L) := by
  have h := isEventFamilyEach_wordMap η ev hpair (𝟙_ C) hw [] L (by simp)
  refine (((isEventFamily_whiskerRight (Ψ := Ψ) (λ_ (prodList L)).inv).comp h).comp
    (isEventFamily_whiskerRight (λ_ (prodList L)).hom)).congr fun a => ?_
  show ((λ_ (prodList L)).inv ▷ a ≫ (α_ (𝟙_ C) (prodList L) a).hom ≫
      𝟙_ C ◁ (β_ (prodList L) a).hom ≫ 𝟙_ C ◁ wordMap ws (a :: L) ≫
      𝟙_ C ◁ (β_ (prodList L) a).inv ≫ (α_ (𝟙_ C) (prodList L) a).inv) ≫
    (λ_ (prodList L)).hom ▷ a = _
  simp only [headFamily]
  monoidal

/-- The two rings in place of a double braiding, below the link with the first leg. -/
def ringsBelow (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (y : C) :
    y ⟶ s ⊗ (s' ⊗ (y ⊗ 𝟙_ C)) :=
  (λ_ y).inv ≫ η ▷ y ⊗≫ s ◁ chain η ev (clasp false s' s) (Pivotal.monodromy s' y) ⊗≫
    𝟙 (s ⊗ (s' ⊗ (y ⊗ 𝟙_ C)))

/-- The link with the first leg and the cap. -/
def ringsAbove (ev : s ⊗ s' ⟶ 𝟙_ C) (Q : C) : Q ⊗ (s ⊗ (s' ⊗ 𝟙_ C)) ⟶ Q :=
  𝟙 (Q ⊗ (s ⊗ (s' ⊗ 𝟙_ C))) ⊗≫ Pivotal.monodromy Q s ▷ s' ⊗≫ Q ◁ ev ⊗≫ 𝟙 Q

/-- The cap over the partner leg, as a block which goes out. -/
def capBlock (ev : s ⊗ s' ⟶ 𝟙_ C) (y : C) : s ⊗ (s' ⊗ (y ⊗ 𝟙_ C)) ⟶ y :=
  𝟙 (s ⊗ (s' ⊗ (y ⊗ 𝟙_ C))) ⊗≫ ev ▷ y ⊗≫ 𝟙 y

/-- The cap over a band, as a block which goes out. -/
def capBeside (ev : s ⊗ s' ⟶ 𝟙_ C) (a : C) : a ⊗ (s ⊗ (s' ⊗ 𝟙_ C)) ⟶ a :=
  𝟙 (a ⊗ (s ⊗ (s' ⊗ 𝟙_ C))) ⊗≫ a ◁ ev ⊗≫ 𝟙 a

omit [BraidedCategory C] in
theorem outOfBlock_capBlock (a y : C) (R : List C) :
    outOfBlock [a] [s, s', y] R (capBlock ev y) = bandCap ev a (prodList (y :: R)) := by
  show (a ◁ (λ_ _).inv ≫ (α_ a (𝟙_ C) _).inv) ≫ (a ⊗ 𝟙_ C) ◁
    (((s ◁ (s' ◁ (y ◁ (λ_ (prodList R)).inv ≫ (α_ y (𝟙_ C) _).inv) ≫ (α_ s' _ _).inv) ≫
      (α_ s _ _).inv)) ≫ capBlock ev y ▷ prodList R) ≫
    ((α_ a (𝟙_ C) _).hom ≫ a ◁ (λ_ _).hom) = a ◁ ((α_ s s' _).inv ≫ ev ▷ (y ⊗ prodList R) ≫
      (λ_ _).hom)
  simp only [capBlock]
  monoidal

omit [BraidedCategory C] in
theorem outOfBlock_capBeside (a : C) (R : List C) :
    outOfBlock [] [a, s, s'] R (capBeside ev a) = bandCap ev a (prodList R) := by
  show (λ_ _).inv ≫ 𝟙_ C ◁ (((a ◁ (s ◁ (s' ◁ (λ_ (prodList R)).inv ≫ (α_ s' (𝟙_ C) _).inv) ≫
      (α_ s _ _).inv) ≫ (α_ a _ _).inv)) ≫ capBeside ev a ▷ prodList R) ≫ (λ_ _).hom =
    a ◁ ((α_ s s' _).inv ≫ ev ▷ prodList R ≫ (λ_ _).hom)
  simp only [capBeside]
  monoidal

theorem outOfBlock_ringsAbove (Q : C) (R : List C) :
    outOfBlock [] [Q, s, s'] R (ringsAbove ev Q) = linkCap ev Q (prodList R) := by
  show (λ_ _).inv ≫ 𝟙_ C ◁ (((Q ◁ (s ◁ (s' ◁ (λ_ (prodList R)).inv ≫ (α_ s' (𝟙_ C) _).inv) ≫
      (α_ s _ _).inv) ≫ (α_ Q _ _).inv)) ≫ ringsAbove ev Q ▷ prodList R) ≫ (λ_ _).hom =
    linkCap ev Q (prodList R)
  simp only [ringsAbove, linkCap]
  monoidal

/-- The bands of the rings and what is under them. -/
private def under (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (y : C) (R : List C) :
    prodList (y :: R) ⟶ s ⊗ (s' ⊗ prodList (y :: R)) :=
  ringsBelow η ev y ▷ prodList R ⊗≫ 𝟙 (s ⊗ (s' ⊗ (y ⊗ prodList R)))

private theorem intoBlock_ringsBelow (a y : C) (R : List C) :
    intoBlock [a] [s, s', y] R (ringsBelow η ev y) = a ◁ under η ev y R := by
  show (a ◁ (λ_ _).inv ≫ (α_ a (𝟙_ C) _).inv) ≫ (a ⊗ 𝟙_ C) ◁
      (ringsBelow η ev y ▷ prodList R ≫ ((α_ s (s' ⊗ (y ⊗ 𝟙_ C)) _).hom ≫
        s ◁ ((α_ s' (y ⊗ 𝟙_ C) _).hom ≫ s' ◁ ((α_ y (𝟙_ C) _).hom ≫ y ◁ (λ_ _).hom)))) ≫
    ((α_ a (𝟙_ C) _).hom ≫ a ◁ (λ_ _).hom) =
      a ◁ (ringsBelow η ev y ▷ prodList R ⊗≫ 𝟙 (s ⊗ (s' ⊗ (y ⊗ prodList R))))
  monoidal

include hpair in
/-- The double braiding of the first two bands is two rings. -/
private theorem monodromy_slotEq_rings (Q y : C) (R : List C) :
    SlotEq Ψ ((α_ Q y (prodList R)).inv ≫ Pivotal.monodromy Q y ▷ prodList R ≫
        (α_ Q y (prodList R)).hom)
      (Q ◁ under η ev y R ≫ linkCap ev Q (prodList (y :: R))) := by
  have h : SlotEq Ψ (Pivotal.monodromy Q y) (linkedPair η ev true Q y) := (hpair true Q y).symm
  have key : ∀ u : Q ⊗ y ⟶ Q ⊗ y, (α_ Q y (prodList R)).inv ≫ u ▷ prodList R ≫
      (α_ Q y (prodList R)).hom = (𝟙 (Q ⊗ (y ⊗ prodList R)) ⊗≫
        𝟙 ((𝟙_ C ⊗ (Q ⊗ y)) ⊗ prodList R)) ≫ (𝟙_ C ◁ u) ▷ prodList R ≫
          (𝟙 ((𝟙_ C ⊗ (Q ⊗ y)) ⊗ prodList R) ⊗≫ 𝟙 (Q ⊗ (y ⊗ prodList R))) := fun u => by
    monoidal
  rw [key]
  refine (h.frame _ _ _ _).trans (.of_eq ?_)
  rw [← key, linkedPair, chain_eq_cup]
  show (α_ Q y (prodList R)).inv ≫ (Q ◁ ((λ_ y).inv ≫ η ▷ y ⊗≫
      s ◁ chain η ev (clasp false s' s) (Pivotal.monodromy s' y)) ⊗≫
      Pivotal.monodromy Q s ▷ (s' ⊗ y) ⊗≫ Q ◁ (ev ▷ y ≫ (λ_ y).hom)) ▷ prodList R ≫
      (α_ Q y (prodList R)).hom =
    Q ◁ (ringsBelow η ev y ▷ prodList R ⊗≫ 𝟙 (s ⊗ (s' ⊗ (y ⊗ prodList R)))) ≫
      ((α_ Q s _).inv ≫ Pivotal.monodromy Q s ▷ (s' ⊗ (y ⊗ prodList R)) ≫ (α_ Q s _).hom ≫
        Q ◁ ((α_ s s' _).inv ≫ ev ▷ (y ⊗ prodList R) ≫ (λ_ _).hom))
  simp only [ringsBelow]
  monoidal

variable {i m : ℕ}

private theorem braiding_inv_conj {a a' b b' : C} (i : a ≅ a') (j : b ≅ b') :
    (β_ b a).inv = (i.hom ⊗ₘ j.hom) ≫ (β_ b' a').inv ≫ (j.inv ⊗ₘ i.inv) := by
  rw [← Category.assoc, BraidedCategory.braiding_inv_naturality, Category.assoc,
    tensorHom_comp_tensorHom]
  simp

/-- The bands of the family at two legs and of what it is carried over. -/
private def carryListIso (s s' : C) (Lx L : List C) :
    prodList (Lx ++ s :: s' :: s :: s' :: s :: s' :: L) ≅
      prodList Lx ⊗ (s ⊗ ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ prodList L)))) :=
  (appendIso Lx (s :: s' :: s :: s' :: s :: s' :: L)).symm ≪≫ whiskerLeftIso (prodList Lx)
    (whiskerLeftIso s (whiskerLeftIso s' (α_ s s' (s ⊗ (s' ⊗ prodList L))).symm ≪≫
      (α_ s' (s ⊗ s') (s ⊗ (s' ⊗ prodList L))).symm))

/-- The family at two legs carried over a partner and a loop is deep. -/
private theorem isDeepMap_carriedOver {n : ℕ} (Lx : List C) {vc : List (Fin (n - 1) × Bool)}
    (hn : n = Lx.length + 1) (hv : BraidGroup.mk n (FreeGroup.mk vc) ∈ PureBraidGroup n)
    (hc : (⟨_, hv⟩ : ↥(PureBraidGroup n)) ∈ pureLCS n i) (L : List C) :
    IsDeepMap i (Lx ++ s :: s' :: s :: s' :: s :: s' :: L)
      ((carryListIso s s' Lx L).hom ≫
        carriedOver (s := s) (headFamily (positions vc) Lx) (s' ⊗ (s ⊗ s')) (s' ⊗ prodList L) ≫
          (carryListIso s s' Lx L).inv) := by
  have hw : permuteBy (positions vc) (List.range (Lx.length + 1)) =
      List.range (Lx.length + 1) :=
    permuteBy_positions_of_mem hv (List.length_range.trans hn.symm)
  -- the cable of the family at two legs
  let φ : s ⊗ s ⟶ prodList [s, s] := s ◁ (ρ_ s).inv
  let ψ : prodList [s, s] ⟶ s ⊗ s := s ◁ (ρ_ s).hom
  have hκ := wordMap_intoBlock [] [s, s] Lx (a := s ⊗ s) φ (w := positions vc) (by simpa using hw)
  let W₀ : prodList ([s, s] ++ Lx) ⟶ prodList ([s, s] ++ Lx) :=
    wordMap (cableWord 0 2 Lx.length (positions vc)) ([s, s] ++ Lx)
  have hW₀ : IsDeepMap i ([s, s] ++ Lx) W₀ :=
    isDeepMap_cableWord [] [s, s] Lx (by simpa using hn) hv hc
  -- its conjugate with the bands of the family on the left
  let G : prodList Lx ⊗ prodList [s, s] ⟶ prodList Lx ⊗ prodList [s, s] :=
    (β_ (prodList Lx) (prodList [s, s])).hom ≫ (appendIso [s, s] Lx).hom ≫ W₀ ≫
      (appendIso [s, s] Lx).inv ≫ (β_ (prodList Lx) (prodList [s, s])).inv
  have hF : headFamily (positions vc) Lx (s ⊗ s) =
      prodList Lx ◁ φ ≫ G ≫ prodList Lx ◁ ψ := by
    have hx : intoBlock [] [s, s] Lx (a := s ⊗ s) φ =
        φ ▷ prodList Lx ≫ (appendIso [s, s] Lx).hom := by
      show (λ_ _).inv ≫ 𝟙_ C ◁ (φ ▷ prodList Lx ≫ (appendIso [s, s] Lx).hom) ≫ (λ_ _).hom = _
      simp
    rw [hx] at hκ
    have e1 : φ ▷ prodList Lx ≫ ψ ▷ prodList Lx = 𝟙 _ := by
      rw [← comp_whiskerRight, show φ ≫ ψ = 𝟙 _ by
        show s ◁ (ρ_ s).inv ≫ s ◁ (ρ_ s).hom = 𝟙 (s ⊗ s)
        simp, id_whiskerRight]
    let V : (s ⊗ s) ⊗ prodList Lx ⟶ (s ⊗ s) ⊗ prodList Lx :=
      wordMap (positions vc) ((s ⊗ s) :: Lx)
    have hκ' : V ≫ φ ▷ prodList Lx ≫ (appendIso [s, s] Lx).hom =
        (φ ▷ prodList Lx ≫ (appendIso [s, s] Lx).hom) ≫ W₀ := hκ
    have k' : V = φ ▷ prodList Lx ≫ (appendIso [s, s] Lx).hom ≫ W₀ ≫
        (appendIso [s, s] Lx).inv ≫ ψ ▷ prodList Lx := by
      have k := congrArg (fun m => m ≫ (appendIso [s, s] Lx).inv ≫ ψ ▷ prodList Lx) hκ'
      simp only [Category.assoc, Iso.hom_inv_id_assoc, e1, Category.comp_id] at k
      exact k
    have n1 := BraidedCategory.braiding_naturality_right (prodList Lx) φ
    have n2 := BraidedCategory.braiding_inv_naturality_left ψ (prodList Lx)
    show (β_ (prodList Lx) (s ⊗ s)).hom ≫ V ≫ (β_ (prodList Lx) (s ⊗ s)).inv = _
    simp only [G, k', Category.assoc, n2, reassoc_of% n1]
  let M₁ : List C := s' :: s :: s' :: s' :: L
  have h₁ := hW₀.append M₁
  -- the two legs go to the other side of the other bands
  have h₂ : IsDeepMap i (Lx ++ s :: s :: M₁) ((appendIso Lx (s :: s :: M₁)).inv ≫
      prodList Lx ◁ (appendIso [s, s] M₁).inv ≫ (α_ _ _ _).inv ≫ G ▷ prodList M₁ ≫
        (α_ _ _ _).hom ≫ prodList Lx ◁ (appendIso [s, s] M₁).hom ≫
          (appendIso Lx (s :: s :: M₁)).hom) := by
    refine h₁.carryTo (M := Lx ++ s :: s :: M₁) (crossTo_blockWord false [s, s] Lx M₁) ?_
    have hass : (appendIso ([s, s] ++ Lx) M₁).hom ≫ (appendIso [s, s] (Lx ++ M₁)).inv ≫
        prodList [s, s] ◁ (appendIso Lx M₁).inv ≫ (α_ _ _ _).inv =
          (appendIso [s, s] Lx).inv ▷ prodList M₁ := by
      show ((α_ s (s ⊗ prodList Lx) _).hom ≫ s ◁ ((α_ s (prodList Lx) _).hom ≫
          s ◁ (appendIso Lx M₁).hom)) ≫
        ((s ◁ (s ◁ (λ_ _).inv ≫ (α_ s (𝟙_ C) _).inv)) ≫ (α_ s (s ⊗ 𝟙_ C) _).inv) ≫
          (s ⊗ (s ⊗ 𝟙_ C)) ◁ (appendIso Lx M₁).inv ≫ (α_ _ _ _).inv =
        ((s ◁ (s ◁ (λ_ _).inv ≫ (α_ s (𝟙_ C) _).inv)) ≫ (α_ s (s ⊗ 𝟙_ C) _).inv) ▷ prodList M₁
      calc _ = 𝟙 _ ⊗≫ (s ⊗ s) ◁ ((appendIso Lx M₁).hom ≫ (appendIso Lx M₁).inv) ⊗≫
            𝟙 (((s ⊗ (s ⊗ 𝟙_ C)) ⊗ prodList Lx) ⊗ prodList M₁) := by monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal
    show ((appendIso [s, s] (Lx ++ M₁)).inv ≫ prodList [s, s] ◁ (appendIso Lx M₁).inv ≫
        (α_ _ _ _).inv ≫ (β_ (prodList Lx) (prodList [s, s])).inv ▷ prodList M₁ ≫ (α_ _ _ _).hom ≫
          prodList Lx ◁ (appendIso [s, s] M₁).hom ≫ (appendIso Lx ([s, s] ++ M₁)).hom) ≫
      ((appendIso Lx ([s, s] ++ M₁)).inv ≫ prodList Lx ◁ (appendIso [s, s] M₁).inv ≫
        (α_ _ _ _).inv ≫ G ▷ prodList M₁ ≫ (α_ _ _ _).hom ≫
          prodList Lx ◁ (appendIso [s, s] M₁).hom ≫ (appendIso Lx ([s, s] ++ M₁)).hom) =
      ((appendIso ([s, s] ++ Lx) M₁).inv ≫ W₀ ▷ prodList M₁ ≫
          (appendIso ([s, s] ++ Lx) M₁).hom) ≫
        ((appendIso [s, s] (Lx ++ M₁)).inv ≫ prodList [s, s] ◁ (appendIso Lx M₁).inv ≫
        (α_ _ _ _).inv ≫ (β_ (prodList Lx) (prodList [s, s])).inv ▷ prodList M₁ ≫ (α_ _ _ _).hom ≫
          prodList Lx ◁ (appendIso [s, s] M₁).hom ≫ (appendIso Lx ([s, s] ++ M₁)).hom)
    have hass' : (appendIso [s, s] (Lx ++ M₁)).inv ≫ prodList [s, s] ◁ (appendIso Lx M₁).inv ≫
        (α_ _ _ _).inv =
          (appendIso ([s, s] ++ Lx) M₁).inv ≫ (appendIso [s, s] Lx).inv ▷ prodList M₁ :=
      (Iso.eq_inv_comp _).2 hass
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc,
      G, comp_whiskerRight, inv_hom_whiskerRight_assoc]
    rw [reassoc_of% hass', reassoc_of% hass']
    simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- the second leg goes to its place
  let σ : s ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L))))) ⟶
      s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList L))))) :=
    𝟙 _ ⊗≫ s ◁ (β_ (s' ⊗ (s ⊗ s')) s).inv ▷ (s' ⊗ prodList L) ⊗≫ 𝟙 _
  have hcross : crossTo (shiftBy Lx.length (shiftBy [s].length
      (blockWord false [s].length [s', s, s'].length))) (Lx ++ s :: s :: M₁) =
        ⟨Lx ++ s :: s' :: s :: s' :: s :: s' :: L, (appendIso Lx (s :: s :: M₁)).inv ≫
          prodList Lx ◁ σ ≫ (appendIso Lx (s :: s' :: s :: s' :: s :: s' :: L)).hom⟩ := by
    have h' : crossTo (shiftBy [s].length (blockWord false [s].length [s', s, s'].length))
        (s :: s :: M₁) = ⟨s :: s' :: s :: s' :: s :: s' :: L, σ⟩ := by
      refine ((crossTo_shiftBy [s] _ ([s] ++ ([s', s, s'] ++ (s' :: L)))).trans
        (congrArg (preTo [s]) (crossTo_blockWord false [s] [s', s, s'] (s' :: L)))).trans
          (Sigma.ext rfl (heq_of_eq ?_))
      have hb : (β_ (s' ⊗ (s ⊗ (s' ⊗ 𝟙_ C))) (s ⊗ 𝟙_ C)).inv =
          ((ρ_ s).hom ⊗ₘ (s' ◁ s ◁ (ρ_ s').hom)) ≫ (β_ (s' ⊗ (s ⊗ s')) s).inv ≫
            ((s' ◁ s ◁ (ρ_ s').inv) ⊗ₘ (ρ_ s).inv) :=
        braiding_inv_conj (ρ_ s) (whiskerLeftIso s' (whiskerLeftIso s (ρ_ s')))
      let K := s' ⊗ prodList L
      let T' := s' ⊗ (s ⊗ (s' ⊗ 𝟙_ C))
      show (s ◁ (λ_ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ K))))).inv ≫
          (α_ s (𝟙_ C) (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ K))))).inv) ≫
        (s ⊗ 𝟙_ C) ◁
          ((s ◁ (λ_ (s' ⊗ (s ⊗ (s' ⊗ K)))).inv ≫ (α_ s (𝟙_ C) (s' ⊗ (s ⊗ (s' ⊗ K)))).inv) ≫
            (s ⊗ 𝟙_ C) ◁ ((s' ◁ ((s ◁ (s' ◁ (λ_ K).inv ≫ (α_ s' (𝟙_ C) K).inv)) ≫
              (α_ s (s' ⊗ 𝟙_ C) K).inv)) ≫ (α_ s' (s ⊗ (s' ⊗ 𝟙_ C)) K).inv) ≫
            (α_ (s ⊗ 𝟙_ C) T' K).inv ≫ (β_ T' (s ⊗ 𝟙_ C)).inv ▷ K ≫
            (α_ T' (s ⊗ 𝟙_ C) K).hom ≫
            T' ◁ ((α_ s (𝟙_ C) K).hom ≫ s ◁ (λ_ K).hom) ≫
            ((α_ s' (s ⊗ (s' ⊗ 𝟙_ C)) (s ⊗ K)).hom ≫
              s' ◁ ((α_ s (s' ⊗ 𝟙_ C) (s ⊗ K)).hom ≫
                s ◁ ((α_ s' (𝟙_ C) (s ⊗ K)).hom ≫ s' ◁ (λ_ (s ⊗ K)).hom)))) ≫
        ((α_ s (𝟙_ C) (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ K))))).hom ≫
          s ◁ (λ_ (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ K))))).hom) =
        𝟙 _ ⊗≫ s ◁ (β_ (s' ⊗ (s ⊗ s')) s).inv ▷ (s' ⊗ prodList L) ⊗≫ 𝟙 _
      simp only [K, T', hb, MonoidalCategory.tensorHom_def]
      monoidal
    exact (crossTo_shiftBy Lx _ _).trans (congrArg (preTo Lx) h')
  refine h₂.carryTo hcross ?_
  let G' : prodList Lx ⊗ (s ⊗ (s ⊗ 𝟙_ C)) ⟶ prodList Lx ⊗ (s ⊗ (s ⊗ 𝟙_ C)) := G
  let a₂ : (s ⊗ (s ⊗ 𝟙_ C)) ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L)))) ⟶
      s ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L))))) := (appendIso [s, s] M₁).hom
  let a₂' : s ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L))))) ⟶
      (s ⊗ (s ⊗ 𝟙_ C)) ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L)))) := (appendIso [s, s] M₁).inv
  have ha₂ : a₂ = 𝟙 _ ⊗≫ 𝟙 _ := by
    show (α_ s (s ⊗ 𝟙_ C) _).hom ≫ s ◁ ((α_ s (𝟙_ C) _).hom ≫ s ◁ (λ_ _).hom) = _
    monoidal
  have ha₂' : a₂' = 𝟙 _ ⊗≫ 𝟙 _ := by
    show (s ◁ (s ◁ (λ_ _).inv ≫ (α_ s (𝟙_ C) _).inv)) ≫ (α_ s (s ⊗ 𝟙_ C) _).inv = _
    monoidal
  let κ : prodList Lx ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList L)))))) ⟶
      prodList Lx ⊗ (s ⊗ ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ prodList L)))) :=
    prodList Lx ◁ (s ◁ (s' ◁ (α_ s s' _).inv ≫ (α_ s' (s ⊗ s') _).inv))
  let κ' : prodList Lx ⊗ (s ⊗ ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ prodList L)))) ⟶
      prodList Lx ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList L)))))) :=
    prodList Lx ◁ (s ◁ ((α_ s' (s ⊗ s') _).hom ≫ s' ◁ (α_ s s' _).hom))
  have hmid : prodList Lx ◁ σ ≫ κ ≫
      carriedOver (s := s) (headFamily (positions vc) Lx) (s' ⊗ (s ⊗ s')) (s' ⊗ prodList L) ≫ κ' =
      (prodList Lx ◁ a₂' ≫ (α_ _ _ _).inv ≫ G' ▷ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L)))) ≫
        (α_ _ _ _).hom ≫ prodList Lx ◁ a₂) ≫ prodList Lx ◁ σ := by
    have hF' : headFamily (positions vc) Lx (s ⊗ s) =
        prodList Lx ◁ (s ◁ (ρ_ s).inv) ≫ G' ≫ prodList Lx ◁ (s ◁ (ρ_ s).hom) := hF
    simp only [σ, κ, κ', carriedOver, hF', ha₂, ha₂']
    set B := (β_ (s' ⊗ (s ⊗ s')) s)
    calc _ = 𝟙 _ ⊗≫ prodList Lx ◁ s ◁ ((B.inv ≫ B.hom) ▷ (s' ⊗ prodList L)) ⊗≫
          G' ▷ (s' ⊗ (s ⊗ (s' ⊗ (s' ⊗ prodList L)))) ⊗≫
          prodList Lx ◁ s ◁ (B.inv ▷ (s' ⊗ prodList L)) ⊗≫
            𝟙 (prodList Lx ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList L))))))) := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  have glue : ∀ {A B O P P' : C} (i : A ≅ P) (j : B ≅ P') (q : A ⟶ A) (p : A ⟶ B) (k : B ⟶ O)
      (D : O ⟶ O) (k' : O ⟶ B), p ≫ k ≫ D ≫ k' = q ≫ p →
      (i.inv ≫ p ≫ j.hom) ≫ ((j.inv ≫ k) ≫ D ≫ (k' ≫ j.hom)) =
        (i.inv ≫ q ≫ i.hom) ≫ (i.inv ≫ p ≫ j.hom) := by
    intro A B O P P' i j q p k D k' h
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h]
  have h' := glue (appendIso Lx (s :: s :: M₁)) (appendIso Lx (s :: s' :: s :: s' :: s :: s' :: L))
    _ (prodList Lx ◁ σ) κ _ κ' hmid
  refine h'.trans (congrArg (· ≫ _) ?_)
  have e : ∀ {A P B₁ B₂ B₃ B₄ B₅ : C} (x : P ⟶ A) (a : A ⟶ B₁) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃)
      (d : B₃ ⟶ B₄) (f : B₄ ⟶ B₅) (z : B₅ ⟶ P),
      x ≫ (a ≫ b ≫ c ≫ d ≫ f) ≫ z = x ≫ a ≫ b ≫ c ≫ d ≫ f ≫ z := by
    intros; simp only [Category.assoc]
  exact e _ _ _ _ _ _ _

include hpair in
/-- **The double braiding of the first two bands may be conjugated by a deep braid.** -/
theorem inEvent_slotEq_conj
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + m + 1) L f → SlotEq Ψ f (𝟙 _))
    {nx : ℕ} {Lx : List C} {vc : List (Fin (nx - 1) × Bool)} (hnx : nx = Lx.length + 1)
    (hvc : BraidGroup.mk nx (FreeGroup.mk vc) ∈ PureBraidGroup nx)
    (hc : (⟨_, hvc⟩ : ↥(PureBraidGroup nx)) ∈ pureLCS nx i)
    {Q' Q : C} (U : prodList Lx ⟶ prodList Lx ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C)
    (hF : ∀ a, SlotEq Ψ (headFamily (positions vc) Lx a) (eventForm U c a))
    {n : ℕ} (y : C) (R : List C) (hn : n = R.length + 2) (u f t : ↥(PureBraidGroup n))
    (hf : f ∈ pureLCS n m) :
    let ρ := fun z => ((bandsHom (Q :: y :: R) hn.symm z : (End (prodList (Q :: y :: R)))ˣ) :
      End (prodList (Q :: y :: R)))
    let A := (α_ Q y (prodList R)).inv ≫ Pivotal.monodromy Q y ▷ prodList R ≫
        (α_ Q y (prodList R)).hom
    SlotEq Ψ (inEvent U c (A := prodList (y :: R)) (B := prodList (y :: R))
        (ρ u ≫ ρ f ≫ A ≫ ρ f⁻¹ ≫ ρ t))
      (inEvent U c (A := prodList (y :: R)) (B := prodList (y :: R)) (ρ u ≫ A ≫ ρ t)) := by
  intro ρ A
  obtain ⟨wu, hwu, hu'⟩ : ∃ wu, ∃ h : BraidGroup.mk n (FreeGroup.mk wu) ∈ PureBraidGroup n,
      (⟨_, h⟩ : ↥(PureBraidGroup n)) = u := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective n u.1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact u.2,
      Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩
  obtain ⟨wf, hwf, hf'⟩ : ∃ wf, ∃ h : BraidGroup.mk n (FreeGroup.mk wf) ∈ PureBraidGroup n,
      (⟨_, h⟩ : ↥(PureBraidGroup n)) = f := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective n f.1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact f.2,
      Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩
  obtain ⟨wg, hwg, hg'⟩ : ∃ wg, ∃ h : BraidGroup.mk n (FreeGroup.mk wg) ∈ PureBraidGroup n,
      (⟨_, h⟩ : ↥(PureBraidGroup n)) = f⁻¹ := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective n (f⁻¹ : ↥(PureBraidGroup n)).1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact (f⁻¹).2,
      Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩
  obtain ⟨wt, hwt, ht'⟩ : ∃ wt, ∃ h : BraidGroup.mk n (FreeGroup.mk wt) ∈ PureBraidGroup n,
      (⟨_, h⟩ : ↥(PureBraidGroup n)) = t := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective n t.1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact t.2,
      Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩
  subst hu' hf' ht'
  have hr : ∀ (wd : List (Fin (n - 1) × Bool))
      (h : BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n) (a : C),
      ((bandsHom (a :: y :: R) hn.symm ⟨_, h⟩ : (End (prodList (a :: y :: R)))ˣ) :
        End (prodList (a :: y :: R))) = wordMap (positions wd) (a :: y :: R) :=
    fun wd h a => bandsHom_mk _ _ wd h
  -- the cables of the words
  let ky : List (ℕ × Bool) → List (ℕ × Bool) := cableWord 1 3 R.length
  let kP : List (ℕ × Bool) → List (ℕ × Bool) := cableWord 0 3 (R.length + 1)
  have hpos : ∀ {wd : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n →
      permuteBy (positions wd) (List.range (1 + (R.length + 1))) =
        List.range (1 + (R.length + 1)) ∧
      permuteBy (positions wd) (List.range (0 + ((R.length + 1) + 1))) =
        List.range (0 + ((R.length + 1) + 1)) := fun h =>
    ⟨permuteBy_positions_of_mem h (by simp; omega), permuteBy_positions_of_mem h (by simp; omega)⟩
  have hpy : ∀ {wd : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n → ∀ a : C,
      permuteBy (ky (positions wd)) (a :: s :: s' :: y :: R) = a :: s :: s' :: y :: R :=
    fun h a => permuteBy_eq_self (permuteBy_cableWord (hpos h).1) (by simp; omega)
  have hpP : ∀ {wd : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n → ∀ a : C,
      permuteBy (kP (positions wd)) (a :: s :: s' :: y :: R) = a :: s :: s' :: y :: R :=
    fun h a => permuteBy_eq_self (permuteBy_cableWord (hpos h).2) (by simp; omega)
  let W : ∀ a, a ⊗ (s ⊗ (s' ⊗ prodList (y :: R))) ⟶ a ⊗ (s ⊗ (s' ⊗ prodList (y :: R))) :=
    fun a => wordMap (ky (positions wu)) (a :: s :: s' :: y :: R) ≫
      wordMap (kP (positions wt)) (a :: s :: s' :: y :: R)
  let E : ∀ a, a ⊗ (s ⊗ (s' ⊗ prodList (y :: R))) ⟶ a ⊗ (s ⊗ (s' ⊗ prodList (y :: R))) :=
    fun a => @inv _ _ _ _ (wordMap (kP (positions wt)) (a :: s :: s' :: y :: R))
        (isIso_wordMap (hpP hwt a)) ≫
      (wordMap (ky (positions wf)) (a :: s :: s' :: y :: R) ≫
        wordMap (kP (positions wg)) (a :: s :: s' :: y :: R)) ≫
      wordMap (kP (positions wt)) (a :: s :: s' :: y :: R)
  -- the rings pass
  have hby : ∀ {wd : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n →
      wordMap (positions wd) (Q :: y :: R) ≫ Q ◁ under η ev y R =
        Q ◁ under η ev y R ≫ wordMap (ky (positions wd)) (Q :: s :: s' :: y :: R) := fun h => by
    have k := wordMap_intoBlock [Q] [s, s', y] R (ringsBelow η ev y) (hpos h).1
    rw [intoBlock_ringsBelow] at k
    exact k
  have hab : ∀ {wd : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk wd) ∈ PureBraidGroup n →
      linkCap ev Q (prodList (y :: R)) ≫ wordMap (positions wd) (Q :: y :: R) =
        wordMap (kP (positions wd)) (Q :: s :: s' :: y :: R) ≫
          linkCap ev Q (prodList (y :: R)) := fun h => by
    have k := wordMap_outOfBlock [] [Q, s, s'] (y :: R) (ringsAbove ev Q) (hpos h).2
    rw [outOfBlock_ringsAbove] at k
    exact k
  have hA : SlotEq Ψ A (Q ◁ under η ev y R ≫ linkCap ev Q (prodList (y :: R))) :=
    monodromy_slotEq_rings hpair Q y R
  have hZ : ∀ (ws : List (ℕ × Bool)),
      permuteBy ws (List.range (R.length + 4)) = List.range (R.length + 4) →
      IsEventFamily Ψ fun a => (β_ (prodList (s :: s' :: y :: R)) a).hom ≫
        wordMap ws (a :: s :: s' :: y :: R) ≫ (β_ (prodList (s :: s' :: y :: R)) a).inv :=
    fun ws h => isEventFamily_headFamily hpair (L := s :: s' :: y :: R) (by simpa using h)
  have h1 := permuteBy_cableWord (b := 3) (hpos hwu).1
  have h2 := permuteBy_cableWord (b := 3) (hpos hwf).1
  have h3 := permuteBy_cableWord (b := 3) (hpos hwg).2
  have h4 := permuteBy_cableWord (b := 3) (hpos hwt).2
  rw [show 1 + (3 + R.length) = R.length + 4 by omega] at h1 h2
  rw [show 0 + (3 + (R.length + 1)) = R.length + 4 by omega] at h3 h4
  have hWev : IsEventFamily Ψ fun a => (β_ (prodList (s :: s' :: y :: R)) a).hom ≫ W a ≫
      (β_ (prodList (s :: s' :: y :: R)) a).inv := by
    refine (hZ (ky (positions wu) ++ kP (positions wt)) (by
      rw [permuteBy_append, h1, h4])).congr fun a => ?_
    rw [wordMap_append (hpy hwu a) (hpP hwt a)]
    rfl
  have hWEev : IsEventFamily Ψ fun a => (β_ (prodList (s :: s' :: y :: R)) a).hom ≫
      (W a ≫ E a) ≫ (β_ (prodList (s :: s' :: y :: R)) a).inv := by
    refine (hZ ((ky (positions wu) ++ (ky (positions wf) ++ kP (positions wg))) ++
      kP (positions wt)) (by
      rw [permuteBy_append, permuteBy_append, h1, permuteBy_append, h2, h3, h4])).congr fun a => ?_
    have hfg : permuteBy (ky (positions wf) ++ kP (positions wg)) (a :: s :: s' :: y :: R) =
        a :: s :: s' :: y :: R := by rw [permuteBy_append, hpy hwf, hpP hwg]
    rw [wordMap_append (by rw [permuteBy_append, hpy hwu, hfg]) (hpP hwt a),
      wordMap_append (hpy hwu a) hfg, wordMap_append (hpy hwf a) (hpP hwg a)]
    have := isIso_wordMap (hpP hwt a)
    have go : ∀ {P : C} (Wu F G T : P ⟶ P) [IsIso T],
        (Wu ≫ T) ≫ inv T ≫ (F ≫ G) ≫ T = (Wu ≫ F ≫ G) ≫ T := by
      intros; simp
    exact congrArg (fun m => _ ≫ m ≫ _) (go _ _ _ _).symm
  -- the part dies at the cap
  have hEcap : E s' ≫ bandCap ev s' (prodList (y :: R)) = bandCap ev s' (prodList (y :: R)) := by
    have k₁ := wordMap_outOfBlock [] [s', s, s'] (y :: R) (capBeside ev s') (hpos hwg).2
    have k₂ := wordMap_outOfBlock [s'] [s, s', y] R (capBlock ev y) (hpos hwf).1
    rw [outOfBlock_capBeside] at k₁
    rw [outOfBlock_capBlock] at k₂
    have e : wordMap (positions wf) (s' :: y :: R) ≫ wordMap (positions wg) (s' :: y :: R) =
        𝟙 _ := by
      rw [← hr wf hwf, ← hr wg hwg, hg']
      show ((bandsHom (s' :: y :: R) hn.symm (⟨_, hwf⟩ : ↥(PureBraidGroup n))⁻¹ *
        bandsHom (s' :: y :: R) hn.symm ⟨_, hwf⟩ : (End (prodList (s' :: y :: R)))ˣ) :
          End (prodList (s' :: y :: R))) = 𝟙 _
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have k₃ := wordMap_outOfBlock [] [s', s, s'] (y :: R) (capBeside ev s') (hpos hwt).2
    rw [outOfBlock_capBeside] at k₃
    have go : ∀ {P T : C} (F G V : P ⟶ P) (f g v : T ⟶ T) (x : P ⟶ T) [IsIso V],
        x ≫ g = G ≫ x → x ≫ f = F ≫ x → f ≫ g = 𝟙 T → x ≫ v = V ≫ x →
          (inv V ≫ (F ≫ G) ≫ V) ≫ x = x := by
      intro P T F G V f g v x _ h₁ h₂ h₃ h₄
      simp only [Category.assoc]
      rw [← h₄, ← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃, h₄, IsIso.inv_hom_id_assoc]
    exact @go _ _ _ _ _ _ _ _ _ (isIso_wordMap (hpP hwt s')) k₁ k₂ e k₃
  -- the part commutes with the family
  have hEdeep : IsDeepMap m (s' :: s :: s' :: y :: R) (E s') := by
    have hfg : IsDeepMap m (s' :: s :: s' :: y :: R)
        (wordMap (ky (positions wf)) (s' :: s :: s' :: y :: R) ≫
          wordMap (kP (positions wg)) (s' :: s :: s' :: y :: R)) :=
      (isDeepMap_cableWord [s'] [s, s', y] R (by simp; omega) hwf hf).comp
        (isDeepMap_cableWord [] [s', s, s'] (y :: R) (by simp; omega) hwg (hg' ▸ inv_mem hf))
    have := isIso_wordMap (hpP hwt s')
    refine hfg.carryTo (crossTo_eq_wordMap (hpP hwt s')) ?_
    exact IsIso.hom_inv_id_assoc (wordMap (kP (positions wt)) (s' :: s :: s' :: y :: R)) _
  let e := carryListIso s s' Lx (y :: R)
  have hD := isDeepMap_carriedOver (s := s) (s' := s') Lx hnx hvc hc (y :: R)
  have hE' := (((hEdeep.cons s).cons s').cons s).prepend Lx
  obtain ⟨h, hh, hcm⟩ := hE'.exists_comm hD
  have hh' : SlotEq Ψ h (𝟙 _) := hdeep _ _ (by rwa [show i + m + 1 = m + i + 1 by omega])
  set D := carriedOver (s := s) (headFamily (positions vc) Lx) (s' ⊗ (s ⊗ s'))
    (s' ⊗ prodList (y :: R))
  set P := prodList Lx ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ prodList (y :: R)))) ⊗≫
    (s' ⊗ s) ◁ E s' ⊗≫ 𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ prodList (y :: R))))) with hP
  have hEP : (appendIso Lx _).inv ≫ prodList Lx ◁ (s ◁ (s' ◁ (s ◁ E s'))) ≫
      (appendIso Lx _).hom = e.hom ≫ P ≫ e.inv := by
    have h1 : prodList Lx ◁ (s ◁ (s' ◁ (s ◁ E s'))) ≫
        prodList Lx ◁ (s ◁ (s' ◁ (α_ s s' _).inv ≫ (α_ s' (s ⊗ s') _).inv)) =
        prodList Lx ◁ (s ◁ (s' ◁ (α_ s s' _).inv ≫ (α_ s' (s ⊗ s') _).inv)) ≫ P := by
      rw [hP]; monoidal
    have go : ∀ {A O P' : C} (i : A ≅ P') (q : A ⟶ A) (k : A ≅ O) (P : O ⟶ O),
        q ≫ k.hom = k.hom ≫ P →
        i.inv ≫ q ≫ i.hom = (i.symm ≪≫ k).hom ≫ P ≫ (i.symm ≪≫ k).inv := by
      intro A O P' i q k P h
      have hq : q = k.hom ≫ P ≫ k.inv := by rw [← Category.assoc, ← h]; simp
      simp [hq]
    exact go (appendIso Lx (s :: s' :: s :: s' :: s :: s' :: y :: R)) _ _ P h1
  have hcomm : SlotEq Ψ (P ≫ D) (D ≫ P) := by
    have go : ∀ {A O : C} (i : A ≅ O) (P D : O ⟶ O) (E' h : A ⟶ A), E' = i.hom ≫ P ≫ i.inv →
        E' ≫ (i.hom ≫ D ≫ i.inv) = (i.hom ≫ D ≫ i.inv) ≫ E' ≫ h →
        P ≫ D = D ≫ P ≫ i.inv ≫ h ≫ i.hom ∧ D ≫ P = D ≫ P ≫ i.inv ≫ 𝟙 A ≫ i.hom := by
      intro A O i P D E' h hE hc
      refine ⟨?_, by simp⟩
      subst hE
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at hc
      have k := congrArg (fun m => i.inv ≫ m ≫ i.hom) hc
      simpa using k
    obtain ⟨e1, e2⟩ := go e P D _ h hEP hcm
    rw [e1, e2]
    exact (((hh'.comp_right e.hom).comp_left e.inv).comp_left P).comp_left D
  -- assemble
  have key := inEvent_slotEq_of_comm (R := prodList (y :: R)) U c hpair
    (headFamily (positions vc) Lx) hF (under η ev y R) W E hWev hWEev hEcap hcomm
  refine (SlotEq.inEvent U c ((((hA.comp_right _).comp_left _).comp_left _))).trans
    (SlotEq.trans (.of_eq ?_) (key.trans ((SlotEq.of_eq ?_).trans
      (SlotEq.inEvent U c (((hA.symm).comp_right _).comp_left _)))))
  · refine congrArg (inEvent U c) ?_
    have go : ∀ {T Z : C} (a f g t : T ⟶ T) (b : T ⟶ Z) (lk : Z ⟶ T) (Wu Wf Wg Wt : Z ⟶ Z)
        [IsIso Wt], a ≫ b = b ≫ Wu → f ≫ b = b ≫ Wf → lk ≫ g = Wg ≫ lk → lk ≫ t = Wt ≫ lk →
        a ≫ f ≫ (b ≫ lk) ≫ g ≫ t = b ≫ ((Wu ≫ Wt) ≫ inv Wt ≫ (Wf ≫ Wg) ≫ Wt) ≫ lk := by
      intro T Z a f g t b lk Wu Wf Wg Wt _ h₁ h₂ h₃ h₄
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      rw [reassoc_of% h₃, h₄, reassoc_of% h₂, reassoc_of% h₁]
    simp only [ρ]
    rw [hr wu hwu Q, hr wf hwf Q, ← hg', hr wg hwg Q, hr wt hwt Q]
    exact @go _ _ _ _ _ _ _ _ _ _ _ _ (isIso_wordMap (hpP hwt Q)) (hby hwu) (hby hwf) (hab hwg)
      (hab hwt)
  · refine congrArg (inEvent U c) ?_
    have go : ∀ {T Z : C} (a t : T ⟶ T) (b : T ⟶ Z) (lk : Z ⟶ T) (Wu Wt : Z ⟶ Z),
        a ≫ b = b ≫ Wu → lk ≫ t = Wt ≫ lk →
        b ≫ (Wu ≫ Wt) ≫ lk = a ≫ (b ≫ lk) ≫ t := by
      intro T Z a t b lk Wu Wt h₁ h₂
      simp only [Category.assoc]
      rw [h₂, reassoc_of% h₁]
    simp only [ρ]
    rw [hr wu hwu Q, hr wt hwt Q]
    exact go _ _ _ _ _ _ (hby hwu) (hab hwt)

end FiniteTypeFoundations.LinkedRings

end
