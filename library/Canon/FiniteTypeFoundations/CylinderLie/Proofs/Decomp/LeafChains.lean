/-
Each leaf of a generalised plat is split into straight pieces.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PlatMoves
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.CapArcs

/-!
# The chains of the leaves

The strand of a leaf in a generalised plat runs from its first leg through caps and cups to its
second leg.  Its last cap is moved next to the caps of the leaves already treated and the cup
before it between the legs, where it splits the leaf with a curl on the new piece.  So, when the
leaves are read apart, all of them are split into pieces each closed by one cap.

## Main results

* `FiniteTypeFoundations.LeafState.exists_split`: all the leaves are split into capped pieces.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen)
open FiniteTypeFoundations.LinkedRings (arcsObj splitArc IsSplitting)

noncomputable section

namespace FiniteTypeFoundations

/-- A cup between the legs of an arc is the splitting of the arc. -/
theorem ofWord_splitSlab : ∀ (k i : ℕ) (h : IsPath (pairSigns (k + 1 + i))
    [(⟨pairSigns i ++ [true], .cup false, false :: pairSigns k⟩ : Slab RibbonCat.sig)]
    (pairSigns (k + 1 + i + 1))),
    ofWord _ h = (arcsIso (k + 1 + i)).inv ≫
      splitArc (cup false) (⟨i, by omega⟩ : Fin (k + 1 + i)) ≫ (arcsIso (k + 1 + i + 1)).hom
  | k, 0, h => by
    have key : ∀ {s s' A B : RibbonCat} (e : A ≅ B) (η' : 𝟙_ RibbonCat ⟶ s' ⊗ s),
        (s ⊗ s') ◁ e.inv ≫ ((s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ A ⊗≫
          𝟙 ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ A))) ≫ (s ⊗ s') ◁ (s ⊗ s') ◁ e.hom =
        (α_ s s' B).hom ≫ s ◁ ((λ_ (s' ⊗ B)).inv ≫ η' ▷ (s' ⊗ B) ≫ (α_ s' s (s' ⊗ B)).hom) ≫
          (α_ s s' (s ⊗ (s' ⊗ B))).inv ≫ (s ⊗ s') ◁ (α_ s s' B).inv := by
      intro s s' A B e η'
      calc _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ e.inv ≫ (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ A) ⊗≫
            (s ⊗ s') ◁ (s ⊗ s') ◁ e.hom ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ B ⊗≫
            (s ⊗ s') ◁ (s ⊗ s') ◁ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    refine (ofWord_singleton [true] (.cup false) (false :: pairSigns k) h).trans ?_
    refine Eq.trans ?_ (key (arcsIso k) (cup false)).symm
    show _ = 𝟙 _ ≫ pt true ◁ (𝟙 _ ≫ cup false ▷ ofList (false :: pairSigns k) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  | k, i + 1, h => by
    have p : IsPath (pairSigns (k + 1 + i))
        [(⟨pairSigns i ++ [true], .cup false, false :: pairSigns k⟩ : Slab RibbonCat.sig)]
        (pairSigns (k + 1 + i + 1)) := by
      obtain ⟨h₁, h₂⟩ := h
      exact ⟨(List.cons.inj (List.cons.inj h₁).2).2, (List.cons.inj (List.cons.inj h₂).2).2⟩
    have key : ∀ {P A B A' B' : RibbonCat} (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A'),
        P ◁ (e.inv ≫ f ≫ e'.hom) = (whiskerLeftIso P e).inv ≫ P ◁ f ≫ (whiskerLeftIso P e').hom :=
      fun e e' f => by simp
    have e := ofWord_map_addLeft [true, false] p h
    refine e.trans ?_
    rw [ofWord_splitSlab k i p]
    exact key (arcsIso (k + 1 + i)) (arcsIso (k + 1 + i + 1))
      (splitArc (cup false) (⟨i, by omega⟩ : Fin (k + 1 + i)))

/-- An element of a list of pairs is an entry of one of them. -/
theorem mem_pairsList {α : Type*} {a : α} {l : List (α × α)} :
    a ∈ pairsList l ↔ ∃ p ∈ l, a = p.1 ∨ a = p.2 := by
  simp [pairsList, List.mem_flatMap]

/-- Curls on the first legs of arcs. -/
def tailTwists : List ℤ → List (Slab RibbonCat.sig)
  | [] => []
  | t :: ts => (tailTwists ts).map (Slab.addLeft [true, false]) ++
      twistSlabs t true [] (false :: pairSigns ts.length)

/-- Curls on first legs do not move the legs. -/
theorem isPath_tailTwists : ∀ ts : List ℤ,
    IsPath (pairSigns ts.length) (tailTwists ts) (pairSigns ts.length)
  | [] => rfl
  | t :: ts =>
    ((isPath_tailTwists ts).addLeft (S := RibbonCat.sig) [true, false]).append
      (isPath_twistSlabs t true [] (false :: pairSigns ts.length))

/-- A plat whose leaves, after the ends, are split, with curls on their last pieces. -/
def leafWord (g : ℕ) (J : List (Slab RibbonCat.sig)) (k : ℕ) (ts : List ℤ) (q : ℕ)
    (w : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  J.map (Slab.addLeft (pairSigns g)) ++
    (tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns k)) ++
    (cupSlabs q).map (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (k + ts.length))) ++
    crossingSlabs w (pairSigns g ++ pairSigns q ++ pairSigns (k + ts.length)) ++
    (capSlabs (q + k + ts.length)).map (Slab.addLeft (pairSigns g))

/-- **A cap on the row becomes the first of the last ones.** -/
theorem exists_capLast {g n : ℕ} {M : List Bool} {w : List (ℕ × Bool)}
    {α : Type} {bot U : List α} {A B D : List (α × α)} {p : α × α}
    (hU : U.length = 2 * g) (hn : D.length = n)
    (hM : permuteBy w M = pairSigns g ++ pairSigns (A.length + 1 + B.length + n))
    (hw : ∀ c ∈ w, c.1 + 1 < M.length)
    (hp : permuteBy w bot = U ++ pairsList (A ++ p :: B ++ D)) :
    ∃ w', (∀ c ∈ w', c.1 + 1 < M.length) ∧
      permuteBy w' bot = U ++ pairsList (A ++ B ++ p :: D) ∧
      permuteBy w' M = pairSigns g ++ pairSigns (A.length + 1 + B.length + n) ∧
      SameHom M (pairSigns g)
        (crossingSlabs w M ++
          (capSlabs (A.length + 1 + B.length + n)).map (Slab.addLeft (pairSigns g)))
        (crossingSlabs w' M ++
          (capSlabs (A.length + 1 + B.length + n)).map (Slab.addLeft (pairSigns g))) := by
  obtain ⟨x, hx, hxT, hxs⟩ := exists_capsMove A.length B.length
  generalize hb : A.length + 1 + B.length = b at hM hx hxs ⊢
  have hlen : M.length = 2 * g + 2 * (b + n) := by
    rw [← length_permuteBy w M, hM, List.length_append, length_pairSigns, length_pairSigns]
  have hxb : permuteBy x (pairSigns b) = pairSigns b := by
    have h := hxT (List.replicate A.length (true, false)) (List.replicate B.length (true, false))
      (true, false) List.length_replicate List.length_replicate
    have e : ∀ l, pairsList (List.replicate l (true, false)) = pairSigns l := fun l => by
      induction l with
      | zero => rfl
      | succ l ih => simp [List.replicate_succ, ih, pairSigns]
    simp only [pairsList_append, pairsList_cons, pairsList_nil, e] at h
    refine Eq.trans (congrArg _ ?_) (h.trans ?_)
    · simp [← hb, pairSigns_add, show pairSigns 1 = [true, false] from rfl]
    · rw [show b = A.length + B.length + 1 by omega, pairSigns_add, pairSigns_add]
      rfl
  have hxn : ∀ c ∈ x, c.1 + 1 < (pairSigns (b + n)).length := fun c hc => by
    have := hx c hc
    simp only [length_pairSigns] at this ⊢
    omega
  have hshift : ∀ c ∈ shiftBy (pairSigns g).length x, c.1 + 1 < M.length := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := hx d hd
    simp only [length_pairSigns] at this ⊢
    omega
  obtain ⟨hlift, hxp⟩ := crossingSlabs_append_right (pairSigns n) x (pairSigns b) hx
  rw [hxb, ← pairSigns_add] at hxp
  rw [← pairSigns_add] at hlift
  have hxU : ∀ L : List α, L.length = 2 * g →
      permuteBy (shiftBy (pairSigns g).length x) (L ++ pairsList (A ++ p :: B ++ D)) =
        L ++ pairsList (A ++ B ++ p :: D) := fun L hL => by
    rw [length_pairSigns, ← hL, permuteBy_shiftBy, pairsList_append,
      (permuteBy_append_of_lt (G := fun _ _ => 0) _ fun c hc => by
        have := hx c hc
        simp [length_pairSigns, length_pairsList] at this ⊢
        omega).1, hxT A B p rfl rfl]
    simp
  refine ⟨w ++ shiftBy (pairSigns g).length x, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [hw c hc, hshift c hc]
  · rw [permuteBy_append, hp, hxU U hU]
  · rw [permuteBy_append, hM, permuteBy_shiftBy, hxp]
  · have hX : IsPath (pairSigns b) (crossingSlabs x (pairSigns b)) (pairSigns b) := by
      have := isPath_crossingSlabs x hx
      rwa [hxb] at this
    have hex := SameHom.exchange hX (isPath_capSlabs n)
    erw [Slab.addRight_nil, List.map_id] at hex
    rw [← hlift, ← pairSigns_add, List.append_nil] at hex
    have hN : IsPath (pairSigns (b + n)) ((capSlabs n).map (Slab.addLeft (pairSigns b)))
        (pairSigns b) := by
      simpa [pairSigns_add] using (isPath_capSlabs n).addLeft (pairSigns b)
    have h₁ := (SameHom.refl hN).append hxs
    have h₂ := hex.symm.append (SameHom.refl (isPath_capSlabs b))
    have h := (h₁.trans (by simpa [List.append_assoc] using h₂)).addLeft (pairSigns g)
    rw [List.map_append, List.map_append, List.append_nil, ← capSlabs_add,
      ← crossingSlabs_append_left _ _ _ hxn] at h
    have hpath : IsPath M (crossingSlabs w M) (pairSigns g ++ pairSigns (b + n)) :=
      hM ▸ isPath_crossingSlabs w hw
    rw [crossingSlabs_append, hM]
    simpa [List.append_assoc, capSlabs_add] using (SameHom.refl hpath).append h

/-- **The cup between the legs splits the leaf.** -/
theorem sameHom_cupSplit {g m k i i' n : ℕ} {J : List (Slab RibbonCat.sig)} {ts : List ℤ}
    {w w' u : List (ℕ × Bool)} (hts : ts.length = n)
    (hJ : IsPath (pairSigns m) J (pairSigns (k + 1 + n)))
    (hu : SameHom (pairSigns g ++ pairSigns i ++ (pairSigns i' ++ pairSigns (k + 1 + n)))
      (pairSigns g ++ pairSigns i ++ true :: false :: (pairSigns i' ++ pairSigns (k + 1 + n)))
      [⟨pairSigns g ++ pairSigns i, .cup true, pairSigns i' ++ pairSigns (k + 1 + n)⟩]
      (⟨pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true], .cup true,
          false :: pairSigns n⟩ ::
        crossingSlabs u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
          true :: false :: false :: pairSigns n)))
    (hcross : SameHom (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) (pairSigns g)
      (crossingSlabs w (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) ++
        (capSlabs (i + 1 + i' + (k + 1) + n)).map (Slab.addLeft (pairSigns g)))
      (crossingSlabs w' (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) ++
        (capSlabs (i + 1 + i' + (k + 1) + n)).map (Slab.addLeft (pairSigns g))))
    (huu : permuteBy u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
        true :: false :: false :: pairSigns n) =
      pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) :
    SameHom (pairSigns (g + m)) (pairSigns g)
      (leafWord g J (k + 1) ts (i + 1 + i') w)
      (leafWord g (J ++ [⟨pairSigns k ++ [true], .cup false, false :: pairSigns n⟩]) (k + 1)
        (-1 :: ts) (i + i')
        ((2 * (g + (i + i') + k) + 1, false) :: (u ++ w'))) := by
  have p1 : pairSigns 1 = [true, false] := rfl
  have p2 : pairSigns 2 = [true, false, true, false] := rfl
  have hk1 : pairSigns k ++ true :: false :: pairSigns n = pairSigns (k + 1 + n) := by
    simp [pairSigns_add, p1]
  have hk2 : pairSigns k ++ true :: false :: true :: false :: pairSigns n =
      pairSigns (k + 2 + n) := by
    simp [pairSigns_add, p2]
  have hT := isPath_tailTwists ts
  rw [hts] at hT
  -- the splitting passes the curls
  have s₀ : IsPath (S := RibbonCat.sig) (pairSigns (k + 1))
      [⟨pairSigns k ++ [true], .cup false, [false]⟩] (pairSigns (k + 2)) :=
    ⟨by simp [Slab.src, Gen.dom, pairSigns_add, p1],
      by simp [IsPath, Slab.tgt, Gen.cod, pairSigns_add, p2]⟩
  have hpassT : SameHom (pairSigns g ++ pairSigns (k + 1 + n))
      (pairSigns g ++ pairSigns (k + 2 + n))
      ((tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (k + 1))) ++
        [⟨pairSigns g ++ pairSigns k ++ [true], .cup false, false :: pairSigns n⟩])
      (⟨pairSigns g ++ pairSigns k ++ [true], .cup false, false :: pairSigns n⟩ ::
        (tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (k + 2)))) := by
    have h := (SameHom.exchange s₀ hT).symm.addLeft (pairSigns g)
    simp only [List.map_append, List.map_map, Slab.addLeft_comp_addLeft] at h
    simpa [Slab.addLeft, Slab.addRight, pairSigns_add, List.append_assoc, p1, p2] using h
  -- the cup becomes a splitting, a curl and a crossing, and the crossing passes the cups
  have e3 : pairSigns k ++ [true] ++ (false :: pairSigns n) = pairSigns (k + 1 + n) := by
    simpa using hk1
  have eD : pairSigns k ++ [true] ++ false :: true :: false :: pairSigns n =
      pairSigns (k + 2 + n) := by
    simpa using hk2
  have hkink := sameHom_cup_kink (pairSigns k ++ [true]) (false :: pairSigns n)
  rw [e3] at hkink
  have hQ := isPath_cupSlabs (i + i')
  have hbox : IsPath (S := RibbonCat.sig) (pairSigns (k + 2 + n))
      [⟨pairSigns k ++ [true], .box (false, false, true), false :: pairSigns n⟩]
      (pairSigns k ++ [true] ++ true :: false :: false :: pairSigns n) := by
    rw [← eD]; exact ⟨rfl, rfl⟩
  have hex₁ := SameHom.exchange hQ hkink.left
  have hex₂ := SameHom.exchange hQ hbox
  have hsplit : IsPath (S := RibbonCat.sig) (pairSigns (k + 1 + n))
      [⟨pairSigns k ++ [true], .cup false, false :: pairSigns n⟩] (pairSigns (k + 2 + n)) := by
    rw [← e3, ← eD]; exact ⟨rfl, rfl⟩
  have hcurl : IsPath (pairSigns (k + 2 + n))
      (twistSlabs (-1) true (pairSigns k ++ [true] ++ [false]) (false :: pairSigns n))
      (pairSigns (k + 2 + n)) := by
    rw [← eD]
    simpa using
      isPath_twistSlabs (-1) true (pairSigns k ++ [true] ++ [false]) (false :: pairSigns n)
  have hrowY := (isPath_cupSlabs (i + i')).addRight (S := RibbonCat.sig)
    (pairSigns k ++ [true] ++ true :: false :: false :: pairSigns n)
  have hmid : SameHom (pairSigns (k + 1 + n))
      (pairSigns (i + i') ++ (pairSigns k ++ [true] ++ true :: false :: false :: pairSigns n))
      ((cupSlabs (i + i')).map (Slab.addRight (pairSigns (k + 1 + n))) ++
        [⟨pairSigns (i + i') ++ pairSigns k ++ [true], .cup true, false :: pairSigns n⟩])
      (⟨pairSigns k ++ [true], .cup false, false :: pairSigns n⟩ ::
        (twistSlabs (-1) true (pairSigns k ++ [true] ++ [false]) (false :: pairSigns n) ++
          ((cupSlabs (i + i')).map (Slab.addRight (pairSigns (k + 2 + n))) ++
            [⟨pairSigns (i + i') ++ pairSigns k ++ [true], .box (false, false, true),
              false :: pairSigns n⟩]))) := by
    have h₁ := hkink.append (SameHom.refl hrowY)
    have h₂ := ((SameHom.refl hsplit).append (SameHom.refl hcurl)).append hex₂.symm
    simp only [List.map_cons, List.map_nil, Slab.addLeft, List.append_assoc, List.cons_append,
      List.nil_append] at hex₁ h₁ h₂
    simpa [Slab.addLeft, List.append_assoc] using
      (hex₁.trans (by simpa [List.append_assoc] using h₁)).trans
        (by simpa [List.append_assoc] using h₂)
  have hall := (sameHom_cupsMove i i').addRight (pairSigns (k + 1 + n)) |>.addLeft (pairSigns g)
  rw [List.map_map, List.map_map] at hall
  -- assembly
  have hJ' := hJ.addLeft (pairSigns g)
  rw [← pairSigns_add g m] at hJ'
  have hT' : IsPath (pairSigns g ++ pairSigns (k + 1 + n))
      ((tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (k + 1))))
      (pairSigns g ++ pairSigns (k + 1 + n)) := by
    simpa [pairSigns_add] using hT.addLeft (pairSigns g ++ pairSigns (k + 1))
  have hQrow : IsPath (pairSigns g ++ pairSigns (k + 1 + n))
      ((cupSlabs (i + i')).map
        (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (k + 1 + n))))
      (pairSigns g ++ pairSigns i ++ (pairSigns i' ++ pairSigns (k + 1 + n))) := by
    have := (hQ.addRight (pairSigns (k + 1 + n))).addLeft (pairSigns g)
    simpa [List.map_map, pairSigns_add] using this
  have hU : IsPath (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
      true :: false :: false :: pairSigns n)
      (crossingSlabs u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
        true :: false :: false :: pairSigns n))
      (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) := by
    have := hu.right.2
    simpa [Slab.tgt, Gen.cod, pairSigns_add, p1] using this
  have hM₁ : pairSigns g ++ pairSigns i ++ true :: false :: (pairSigns i' ++
      pairSigns (k + 1 + n)) =
      pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n) := by
    simp [pairSigns_add, p1]
  rw [hM₁] at hu
  -- the row of cups, the cup moved
  have hfull : SameHom (pairSigns g ++ pairSigns (k + 1 + n))
      (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n))
      ((cupSlabs (i + 1 + i')).map
        (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (k + 1 + n))))
      (⟨pairSigns g ++ pairSigns k ++ [true], .cup false, false :: pairSigns n⟩ ::
        (twistSlabs (-1) true (pairSigns g ++ pairSigns k ++ [true] ++ [false])
            (false :: pairSigns n) ++
          ((cupSlabs (i + i')).map
              (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (k + 2 + n))) ++
            ⟨pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true],
              .box (false, false, true), false :: pairSigns n⟩ ::
            crossingSlabs u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
              true :: false :: false :: pairSigns n)))) := by
    have h₁ := (SameHom.refl hQrow).append hu
    have h₂ := (hmid.addLeft (pairSigns g)).append (SameHom.refl (by simpa using hU))
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, twistSlabs_map_addLeft]
      at h₂
    refine (SameHom.trans ?_ h₁).trans ?_
    · simpa [Slab.addLeft, Slab.addRight, List.append_assoc] using hall
    · simpa [Slab.addLeft, List.append_assoc, pairSigns_add, p1] using h₂
  have hrest := hcross.left
  obtain ⟨_, hC, hcapsP⟩ := Autonomous.WordCat.isPath_append_iff.1 hcross.right
  have hnew : IsPath (pairSigns g ++ pairSigns (k + 2 + n))
      (twistSlabs (-1) true (pairSigns g ++ pairSigns k ++ [true] ++ [false])
        (false :: pairSigns n)) (pairSigns g ++ pairSigns (k + 2 + n)) := by
    rw [← hk2]
    simpa using isPath_twistSlabs (-1) true (pairSigns g ++ pairSigns k ++ [true] ++ [false])
      (false :: pairSigns n)
  have hafter : IsPath (pairSigns g ++ pairSigns (k + 2 + n))
      (twistSlabs (-1) true (pairSigns g ++ pairSigns k ++ [true] ++ [false])
          (false :: pairSigns n) ++
        ((cupSlabs (i + i')).map
            (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (k + 2 + n))) ++
          ⟨pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true],
            .box (false, false, true), false :: pairSigns n⟩ ::
          crossingSlabs u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
            true :: false :: false :: pairSigns n)))
      (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n)) := by
    simpa [Slab.tgt, Gen.cod, ← hk2] using hfull.right.2
  have s₁ := (((SameHom.refl hJ').append (SameHom.refl hT')).append hfull).append hcross
  have s₂ := ((SameHom.refl hJ').append
    (hpassT.append (SameHom.refl hafter))).append
      (SameHom.refl hcross.right)
  have htail : (tailTwists (-1 :: ts)).map (Slab.addLeft (pairSigns g ++ pairSigns (k + 1))) =
      (tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (k + 2))) ++
        twistSlabs (-1) true (pairSigns g ++ pairSigns k ++ [true] ++ [false])
          (false :: pairSigns n) := by
    simp [tailTwists, List.map_map, Slab.addLeft_comp_addLeft, twistSlabs_map_addLeft, hts,
      pairSigns_add, p1, p2]
  have hpos : crossingSlabs ((2 * (g + (i + i') + k) + 1, false) :: (u ++ w'))
      (pairSigns g ++ pairSigns (i + i') ++ pairSigns (k + 2 + n)) =
      (⟨pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true], .box (false, false, true),
          false :: pairSigns n⟩ : Slab RibbonCat.sig) ::
        (crossingSlabs u (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
          true :: false :: false :: pairSigns n) ++
        crossingSlabs w' (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + n))) := by
    have hl : (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true]).length =
        2 * (g + (i + i') + k) + 1 := by
      simp [length_pairSigns]; omega
    have e : pairSigns g ++ pairSigns (i + i') ++ pairSigns (k + 2 + n) =
        pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
          false :: true :: false :: pairSigns n := by
      rw [← hk2]; simp
    rw [e, crossingSlabs, crossingSlab_eq _ hl, ← hl, swapAt_append, crossingSlabs_append, huu]
  have hall' := s₁.trans (by simpa [List.append_assoc] using s₂)
  simp only [leafWord, List.length_cons, hts]
  rw [show k + 1 + (n + 1) = k + 2 + n by omega, htail, hpos,
    show i + i' + (k + 1) + (n + 1) = i + 1 + i' + (k + 1) + n by omega, List.map_append]
  simpa [Slab.addLeft, List.append_assoc] using hall'

/-- The data of a plat whose leaves are partly split: the tags of the ends, of the cups, of the
leaves which wait, of the capped pieces and of the caps. -/
structure LeafState {κ : Type*} (g m : ℕ) (W : List (Slab RibbonCat.sig)) (σ : ℕ → Bool)
    (f : ℕ → κ) (Z U : List ℕ) (cs ls ds ks : List (ℕ × ℕ)) : Prop where
  /-- The tags are distinct. -/
  nodup : (Z ++ pairsList cs ++ pairsList (ls ++ ds)).Nodup
  /-- There are two lower ends for each arc of the product. -/
  length_Z : Z.length = 2 * g
  /-- There are two upper ends for each arc of the product. -/
  length_U : U.length = 2 * g
  /-- There is a cap for each cup and each waiting leaf. -/
  length_ks : ks.length = cs.length + ls.length
  /-- The first of two paired tags has the sign `+`. -/
  signs : ∀ p ∈ cs ++ ls ++ ks, σ p.1 = true ∧ σ p.2 = false
  /-- Paired tags have one name. -/
  names : ∀ p ∈ cs ++ ls ++ ks, f p.1 = f p.2
  /-- The waiting leaves have different names. -/
  apart : (ls.map fun p => f p.1).Nodup
  /-- The ends do not have the name of a waiting leaf. -/
  ends : ∀ z ∈ Z ++ U, ∀ p ∈ ls, f z ≠ f p.1
  /-- Everything is joined to an end or to a leaf by cups and caps. -/
  spans : ∀ h : ℕ → Prop, (∀ z ∈ Z ++ U ++ pairsList (ls ++ ds), h z) →
    (∀ p ∈ cs ++ ks, h p.1 ↔ h p.2) → ∀ z ∈ Z ++ pairsList cs, h z
  /-- The word is that of a plat with these tags. -/
  plat : ∃ (J : List (Slab RibbonCat.sig)) (ts : List ℤ) (w : List (ℕ × Bool)),
    ts.length = ds.length ∧
    (∀ c ∈ w, c.1 + 1 < 2 * (g + cs.length + (ls.length + ds.length))) ∧
    permuteBy w (Z ++ pairsList cs ++ pairsList (ls ++ ds)) = U ++ pairsList (ks ++ ds) ∧
    permuteBy w (pairSigns g ++ pairSigns cs.length ++ pairSigns (ls.length + ds.length)) =
      pairSigns g ++ pairSigns (ks.length + ds.length) ∧
    (∃ N, ∃ j : arcsObj (pt true) (pt false) m ⟶ arcsObj (pt true) (pt false) N,
      N = ls.length + ds.length ∧ IsSplitting (cup false) j ∧
      ∃ h : IsPath (pairSigns m) J (pairSigns N),
        ofWord J h = (arcsIso m).inv ≫ j ≫ (arcsIso N).hom) ∧
    SameHom (pairSigns (g + m)) (pairSigns g) W (leafWord g J ls.length ts cs.length w)

namespace LeafState

variable {κ : Type*} {g m : ℕ} {W : List (Slab RibbonCat.sig)} {σ : ℕ → Bool} {f : ℕ → κ}
  {Z U : List ℕ} {cs ls ds ks : List (ℕ × ℕ)} {x y : ℕ}

/-- The second leg of the last waiting leaf is capped with a first leg of the leaf or of a cup. -/
theorem exists_cap (h : LeafState g m W σ f Z U cs (ls ++ [(x, y)]) ds ks) :
    ∃ A p B, ks = A ++ p :: B ∧ p.2 = y ∧ (p.1 = x ∨ ∃ c ∈ cs, p.1 = c.1) := by
  obtain ⟨J, ts, w, -, -, hperm, -⟩ := h.plat
  have htop : (U ++ pairsList (ks ++ ds)).Perm
      (Z ++ pairsList cs ++ pairsList (ls ++ [(x, y)] ++ ds)) :=
    hperm ▸ permuteBy_perm w _
  have hnd := h.nodup
  have hnd' := htop.nodup_iff.2 hnd
  simp only [pairsList_append, pairsList_cons, pairsList_nil] at hnd hnd'
  have hcur : (x, y) ∈ cs ++ (ls ++ [(x, y)]) ++ ks := by simp
  have hσ := h.signs _ hcur
  have hf := h.names _ hcur
  have hy : y ∈ U ++ pairsList (ks ++ ds) := htop.mem_iff.2 (by simp)
  simp only [pairsList_append, List.mem_append] at hy
  rcases hy with hy | hy | hy
  · exact absurd hf.symm (h.ends y (List.mem_append_right _ hy) (x, y) (by simp))
  swap
  · exact absurd hy (by
      simp only [List.nodup_append, List.mem_append, List.mem_cons] at hnd
      grind)
  obtain ⟨p, hp, hpy⟩ := mem_pairsList.1 hy
  have hps := h.signs p (by simp [hp])
  obtain rfl : y = p.2 := hpy.resolve_left fun e => by
    have := hσ.2; rw [e, hps.1] at this; exact Bool.noConfusion this
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
  refine ⟨A, p, B, rfl, rfl, ?_⟩
  have hfz : f p.1 = f x := (h.names p (by simp)).trans hf.symm
  have hz : p.1 ∈ Z ++ pairsList cs ++ pairsList (ls ++ [(x, p.2)] ++ ds) :=
    htop.mem_iff.1 (by simp)
  simp only [pairsList_append, pairsList_cons, pairsList_nil, List.mem_append] at hz
  rcases hz with (hz | hz) | (hz | hz) | hz
  · exact absurd hfz (h.ends _ (List.mem_append_left _ hz) (x, p.2) (by simp))
  · obtain ⟨c, hc, hzc⟩ := mem_pairsList.1 hz
    refine Or.inr ⟨c, hc, hzc.resolve_right fun e => ?_⟩
    have := (h.signs c (by simp [hc])).2
    rw [← e, hps.1] at this
    exact Bool.noConfusion this
  · obtain ⟨c, hc, hzc⟩ := mem_pairsList.1 hz
    have hc' : c ∈ cs ++ (ls ++ [(x, p.2)]) ++ (A ++ p :: B) := by simp [hc]
    have e : p.1 = c.1 := hzc.resolve_right fun e => by
      have := (h.signs c hc').2
      rw [← e, hps.1] at this
      exact Bool.noConfusion this
    have hcx : c = (x, p.2) := List.inj_on_of_nodup_map h.apart (by simp [hc]) (by simp)
      (e ▸ hfz)
    exact Or.inl (by rw [e, hcx])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rw [hz, hσ.2] at hps
      exact Bool.noConfusion hps.1
  · simp only [List.nodup_append] at hnd'
    exact absurd rfl (hnd'.2.1.2.2 p.1 (mem_pairsList.2 ⟨p, by simp, Or.inl rfl⟩) p.1 hz)

/-- A leaf which ends in the cap of its own first leg is done. -/
theorem of_self {A B : List (ℕ × ℕ)}
    (h : LeafState g m W σ f Z U cs (ls ++ [(x, y)]) ds (A ++ (x, y) :: B)) :
    LeafState g m W σ f Z U cs ls ((x, y) :: ds) (A ++ B) := by
  obtain ⟨J, ts, w, hts, hw, hperm, hsign, ⟨N, j, hN, hj, hJ, hJj⟩, hW⟩ := h.plat
  have hks := h.length_ks
  simp only [List.length_append, List.length_cons, List.length_nil] at hks hw hN hW hsign
  have hdata : ls ++ [(x, y)] ++ ds = ls ++ (x, y) :: ds := by simp
  rw [hdata] at hperm
  refine ⟨hdata ▸ h.nodup, h.length_Z, h.length_U,
    by simp only [List.length_append]; omega,
    fun p hp => h.signs p (by simp at hp ⊢; tauto), fun p hp => h.names p (by simp at hp ⊢; tauto),
    (List.nodup_append.1 (List.map_append ▸ h.apart)).1,
    fun z hz p hp => h.ends z hz p (List.mem_append_left _ hp), ?_, ?_⟩
  · intro r hr hr' z hz
    refine h.spans r (hdata ▸ hr) (fun p hp => ?_) z hz
    by_cases hpx : p = (x, y)
    · subst hpx
      exact iff_of_true (hr x (by simp)) (hr y (by simp))
    · exact hr' p (by simp at hp ⊢; tauto)
  obtain ⟨w', hw', hperm', hsign', hcaps⟩ := exists_capLast (g := g)
    (M := pairSigns g ++ pairSigns cs.length ++ pairSigns (ls.length + 1 + ds.length)) (U := U)
    (A := A) (B := B) (D := ds) (p := (x, y)) h.length_U rfl
    (by rw [hsign]; congr 2; omega)
    (fun c hc => by have := hw c hc; simp [length_pairSigns]; omega) (by simpa using hperm)
  refine ⟨J, 0 :: ts, w', by simp [hts], fun c hc => ?_, by simpa using hperm', ?_,
    ⟨N, j, by simp only [List.length_cons]; omega, hj, hJ, hJj⟩, ?_⟩
  · have := hw' c hc
    simp [length_pairSigns] at this ⊢
    omega
  · rw [List.length_cons, show ls.length + (ds.length + 1) = ls.length + 1 + ds.length by omega,
      hsign']
    simp only [List.length_append]
    congr 2; omega
  · refine hW.trans ?_
    obtain ⟨M₀, hpre, hrest⟩ := (Autonomous.WordCat.isPath_append_iff
      (w := J.map (Slab.addLeft (pairSigns g)) ++
      (tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (ls.length + 1))) ++
      (cupSlabs cs.length).map
        (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns (ls.length + 1 + ts.length))))
      (w' := _)).1 (by simpa [leafWord, List.append_assoc] using hW.right)
    obtain rfl : M₀ = pairSigns g ++ pairSigns cs.length ++ pairSigns (ls.length + 1 + ds.length) :=
      isPath_src_unique hrest (hts ▸ hcaps.left |> fun q => by
        simpa [hts, show A.length + 1 + B.length + ds.length =
          cs.length + (ls.length + 1) + ds.length by omega] using q)
    have h' := (SameHom.refl hpre).append hcaps
    have eT : (tailTwists (0 :: ts)).map (Slab.addLeft (pairSigns g ++ pairSigns ls.length)) =
        (tailTwists ts).map (Slab.addLeft (pairSigns g ++ pairSigns (ls.length + 1))) := by
      rw [tailTwists, twistSlabs_zero, List.append_nil, List.map_map, Slab.addLeft_comp_addLeft,
        pairSigns_add ls.length 1, List.append_assoc]
      rfl
    simp only [leafWord, eT, List.length_cons, hts, zero_add] at h' ⊢
    rw [show ls.length + (ds.length + 1) = ls.length + 1 + ds.length by omega,
      show cs.length + ls.length + (ds.length + 1) = A.length + 1 + B.length + ds.length by omega,
      show cs.length + (ls.length + 1) + ds.length = A.length + 1 + B.length + ds.length by omega]
    simpa [List.append_assoc] using h'

/-- The leaf which ends in the cap of a cup is split by that cup. -/
theorem of_cup {C D A B : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (h : LeafState g m W σ f Z U (C ++ c :: D) (ls ++ [(x, y)]) ds (A ++ (c.1, y) :: B)) :
    LeafState g m W σ f Z U (C ++ D) (ls ++ [(x, c.2)]) ((c.1, y) :: ds) (A ++ B) := by
  obtain ⟨J, ts, w, hts, hw, hperm, hsign, ⟨N, j, hN, hj, hJ, hJj⟩, hW⟩ := h.plat
  have hks := h.length_ks
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hks hw hN hW hsign
  have hcx := h.names (x, y) (by simp)
  have hcc := h.names c (by simp)
  have hcy := h.names (c.1, y) (by simp)
  have hsx := h.signs (x, y) (by simp)
  have hsc := h.signs c (by simp)
  have hmem : ∀ z, z ∈ Z ++ pairsList (C ++ D) ++ pairsList (ls ++ [(x, c.2)] ++ (c.1, y) :: ds) ↔
      z ∈ Z ++ pairsList (C ++ c :: D) ++ pairsList (ls ++ [(x, y)] ++ ds) := fun z => by
    simp only [pairsList_append, pairsList_cons, pairsList_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  have hperm₀ : (Z ++ pairsList (C ++ D) ++ pairsList (ls ++ [(x, c.2)] ++ (c.1, y) :: ds)).Perm
      (Z ++ pairsList (C ++ c :: D) ++ pairsList (ls ++ [(x, y)] ++ ds)) := by
    refine List.perm_iff_count.2 fun z => ?_
    simp only [pairsList_append, pairsList_cons, pairsList_nil, List.count_append, List.count_cons,
      List.count_nil]
    omega
  refine ⟨hperm₀.nodup_iff.2 h.nodup, h.length_Z, h.length_U,
    by simp only [List.length_append, List.length_cons, List.length_nil] at hks ⊢; omega,
    ?_, ?_, by simpa [List.map_append] using h.apart, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((hp | hp) | hp | rfl) | hp | hp
    iterate 3 exact h.signs p (by simp [hp])
    · exact ⟨hsx.1, hsc.2⟩
    iterate 2 exact h.signs p (by simp [hp])
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((hp | hp) | hp | rfl) | hp | hp
    iterate 3 exact h.names p (by simp [hp])
    · exact (hcx.trans hcy.symm).trans hcc
    iterate 2 exact h.names p (by simp [hp])
  · intro z hz p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.ends z hz p (by simp [hp])
    · exact h.ends z hz (x, y) (by simp)
  · intro r hr hr' z hz
    have hnew : ∀ v, v ∈ [x, c.2, c.1, y] → r v := fun v hv => hr v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [pairsList_append, pairsList_cons, pairsList_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto)
    refine h.spans r (fun v hv => ?_) (fun p hp => ?_) z ?_
    · simp only [pairsList_append, pairsList_cons, pairsList_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with hv | (hv | rfl | rfl) | hv
      · exact hr v (List.mem_append_left _ (List.mem_append.2 hv))
      · exact hr v (by simp [hv])
      · exact hnew _ (by simp)
      · exact hnew _ (by simp)
      · exact hr v (by simp [hv])
    · by_cases hpc : p = c
      · subst hpc
        exact iff_of_true (hnew _ (by simp)) (hnew _ (by simp))
      by_cases hpy : p = (c.1, y)
      · subst hpy
        exact iff_of_true (hnew _ (by simp)) (hnew _ (by simp))
      exact hr' p (by simp at hp ⊢; tauto)
    · simp only [pairsList_append, pairsList_cons, List.mem_append, List.mem_cons] at hz ⊢
      tauto
  -- the word: the cap becomes the first of the last ones
  obtain ⟨w', hw', hperm', hsign', hcaps⟩ := exists_capLast (g := g)
    (M := pairSigns g ++ pairSigns (C.length + 1 + D.length) ++
      pairSigns (ls.length + 1 + ds.length)) (U := U)
    (bot := Z ++ pairsList (C ++ c :: D) ++ pairsList (ls ++ [(x, y)] ++ ds))
    (A := A) (B := B) (D := ds) (p := (c.1, y)) h.length_U rfl
    (by rw [show C.length + 1 + D.length = C.length + (D.length + 1) by omega, hsign]
        congr 2; omega)
    (fun e he => by have := hw e he; simp [length_pairSigns]; omega) hperm
  generalize hi : C.length = i at *
  generalize hi' : D.length = i' at *
  generalize hk : ls.length = k at *
  -- the cup goes between the legs
  obtain ⟨u, hu, huT, hus⟩ := exists_cupMove true (pairSigns g ++ pairSigns i)
    (pairSigns i' ++ pairSigns (k + 1 + ds.length))
    (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true]) (false :: pairSigns ds.length)
    (by simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl])
  simp only [Bool.not_true] at hu hus
  let pos := 2 * (g + (i + i') + k) + 1
  let w₁ : List (ℕ × Bool) := (pos, false) :: (u ++ w')
  let L'' := pairSigns g ++ pairSigns (i + i') ++ pairSigns (k + 2 + ds.length)
  have hbottom : pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true] ++
      true :: false :: false :: pairSigns ds.length =
      swapAt pos L'' := by
    have e : L'' = (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true]) ++
        false :: true :: false :: pairSigns ds.length := by
      simp [L'', pairSigns_add, show pairSigns 2 = [true, false, true, false] from rfl]
    have h := swapAt_append (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true])
      false true (false :: pairSigns ds.length)
    rw [show (pairSigns g ++ pairSigns (i + i') ++ pairSigns k ++ [true]).length = pos by
      simp [pos, length_pairSigns]; omega, ← e] at h
    exact h.symm
  have huu : permuteBy u (swapAt pos L'') =
      pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + ds.length) := by
    rw [← hbottom, huT _ _ (pairSigns g ++ pairSigns i)
      (pairSigns i' ++ pairSigns (k + 1 + ds.length)) true false rfl rfl rfl rfl
      (by simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl])]
    simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl]
  have hlen : (swapAt pos L'').length =
      (pairSigns g ++ pairSigns (i + 1 + i') ++ pairSigns (k + 1 + ds.length)).length := by
    rw [← huu, length_permuteBy]
  have hu' : ∀ e ∈ u, e.1 + 1 < L''.length := fun e he => by
    rw [← length_swapAt pos L'', ← hbottom]
    exact hu e he
  have hlast : ∀ e ∈ w', e.1 + 1 < L''.length := fun e he => by
    rw [← length_swapAt pos L'', hlen]
    exact hw' e he
  have hpos : pos + 1 < L''.length := by
    simp [pos, L'', length_pairSigns]; omega
  refine ⟨J ++ [⟨pairSigns k ++ [true], .cup false, false :: pairSigns ds.length⟩], -1 :: ts, w₁,
    by simp [hts], fun e he => ?_, ?_, ?_, ?_, ?_⟩
  · have : e.1 + 1 < L''.length := by
      rcases List.mem_cons.1 he with rfl | he
      · exact hpos
      · rcases List.mem_append.1 he with he | he
        exacts [hu' e he, hlast e he]
    simp [L'', length_pairSigns] at this ⊢
    omega
  · have hswap := swapAt_append (Z ++ pairsList (C ++ D) ++ pairsList ls ++ [x]) c.2 c.1
      (y :: pairsList ds)
    rw [show (Z ++ pairsList (C ++ D) ++ pairsList ls ++ [x]).length = pos by
      simp [pos, length_pairsList, h.length_Z, hi, hi', hk]; omega] at hswap
    show permuteBy (u ++ w') (swapAt pos _) = _
    rw [show Z ++ pairsList (C ++ D) ++ pairsList (ls ++ [(x, c.2)] ++ (c.1, y) :: ds) =
      (Z ++ pairsList (C ++ D) ++ pairsList ls ++ [x]) ++ c.2 :: c.1 :: y :: pairsList ds by simp,
      hswap, permuteBy_append, huT (Z ++ pairsList (C ++ D) ++ pairsList ls ++ [x])
        (y :: pairsList ds) (Z ++ pairsList C) (pairsList D ++ pairsList (ls ++ [(x, y)] ++ ds))
        c.1 c.2 (by simp [length_pairsList, length_pairSigns, h.length_Z, hi, hi', hk]; omega)
        (by simp [length_pairsList, length_pairSigns])
        (by simp [length_pairsList, length_pairSigns, h.length_Z, hi])
        (by simp [length_pairsList, length_pairSigns, hi', hk]; omega) (by simp)]
    simpa using hperm'
  · show permuteBy (u ++ w') (swapAt pos _) = _
    simp only [List.length_append, List.length_cons, List.length_nil, hi, hi', hk]
    rw [show k + (0 + 1) + (ds.length + 1) = k + 2 + ds.length by omega, permuteBy_append, huu,
      hsign']
    congr 2; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, zero_add, hk]
    obtain rfl : N = ds.length + 1 + k := by omega
    have hs : IsPath (pairSigns (ds.length + 1 + k))
        [(⟨pairSigns k ++ [true], .cup false, false :: pairSigns ds.length⟩ : Slab RibbonCat.sig)]
        (pairSigns (ds.length + 1 + k + 1)) := by
      refine ⟨?_, ?_⟩
      · rw [show ds.length + 1 + k = k + 1 + ds.length by omega]
        simp [Slab.src, Gen.dom, pairSigns_add, show pairSigns 1 = [true, false] from rfl]
      · show Slab.tgt _ = _
        rw [show ds.length + 1 + k + 1 = k + 2 + ds.length by omega]
        simp [Slab.tgt, Gen.cod, pairSigns_add,
          show pairSigns 2 = [true, false, true, false] from rfl]
    refine ⟨_, _, by omega, hj.step ⟨k, by omega⟩, hJ.append hs, ?_⟩
    rw [ofWord_append hJ hs, hJj, ofWord_splitSlab ds.length k hs]
    simp
  · refine hW.trans ?_
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, hi, hi', hk]
    rw [show i + (i' + 1) = i + 1 + i' by omega]
    rw [show A.length + 1 + B.length + ds.length = i + 1 + i' + (k + 1) + ds.length by omega]
      at hcaps
    refine sameHom_cupSplit hts (hN ▸ hJ) hus hcaps ?_
    rw [hbottom]
    exact huu

/-- **All the leaves are split into pieces closed by one cap each.** -/
theorem exists_split {cs ls ds ks : List (ℕ × ℕ)} (h : LeafState g m W σ f Z U cs ls ds ks) :
    ∃ cs' ds' ks', LeafState g m W σ f Z U cs' [] ds' ks' := by
  induction hn : cs.length + ls.length using Nat.strong_induction_on
    generalizing cs ls ds ks with | _ n ih =>
  rcases List.eq_nil_or_concat ls with rfl | ⟨ls', ⟨x, y⟩, rfl⟩
  · exact ⟨cs, ds, ks, h⟩
  simp only [List.concat_eq_append] at h hn
  simp only [List.length_append, List.length_cons, List.length_nil] at hn
  obtain ⟨A, ⟨z, y'⟩, B, rfl, hy, hz⟩ := h.exists_cap
  dsimp only at hy hz
  subst hy
  rcases hz with rfl | ⟨c, hc, rfl⟩
  · exact ih _ (by omega) h.of_self rfl
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem hc
    refine ih _ ?_ h.of_cup rfl
    simp at hn ⊢
    omega

end LeafState

end FiniteTypeFoundations

end
