/-
The plat of a frame as a normal plat.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.NormalPlat

/-!
# Frames as normal plats

The plat of a frame caps the ends of the bottom and sends the cups to the top: carried across by
one crossing of the two blocks, it is a normal plat, the cups on the right.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_platTop_eq_frameTops`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Nothing after a list of bands. -/
theorem eqToHom_appendIso_nil_inv : ∀ A : List C,
    eqToHom (congrArg prodList (List.append_nil A).symm) ≫ (appendIso A []).inv =
      (ρ_ (prodList A)).inv
  | [] => by
    show 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv
    simp [unitors_inv_equal]
  | a :: A => by
    have key : ∀ {L : List C} (e : A = L),
        eqToHom (congrArg (fun L => prodList (a :: L)) e) = a ◁ eqToHom (congrArg prodList e) := by
      rintro L rfl
      exact (MonoidalCategory.whiskerLeft_id a (prodList A)).symm
    show eqToHom (congrArg (fun L => prodList (a :: L)) (List.append_nil A).symm) ≫
      a ◁ (appendIso A []).inv ≫ (α_ a (prodList A) (𝟙_ C)).inv = _
    rw [key (List.append_nil A).symm]
    refine (MonoidalCategory.whiskerLeft_comp_assoc a _ _ _).symm.trans ?_
    rw [eqToHom_appendIso_nil_inv A]
    exact (rightUnitor_tensor_inv a (prodList A)).symm

variable [BraidedCategory C]

/-- A block swapped with another, then capped on the right, is capped on the left. -/
theorem crossWord_blockWord_caps {T : C} (A B : List C) (c : prodList A ⟶ 𝟙_ C)
    (K : prodList B ⟶ T) (hb : permuteBy (blockWord true A.length B.length) (A ++ B) = B ++ A) :
    crossWord (blockWord true A.length B.length) (A ++ B) ≫ eqToHom (congrArg prodList hb) ≫
        (appendIso B A).inv ≫ (K ⊗ₘ c) ≫ (ρ_ T).hom =
      (appendIso A B).inv ≫ (c ⊗ₘ K) ≫ (λ_ T).hom := by
  have snd : ∀ {L : List C} {x y : Σ M : List C, prodList L ⟶ prodList M} (h : x = y),
      x.2 = y.2 ≫ eqToHom (congrArg prodList (congrArg Sigma.fst h).symm) := by
    rintro L x y rfl
    simp
  have cast : ∀ {L L' : List C} (w : List (ℕ × Bool)) (eL : L = L') {M : List C}
      (h : permuteBy w L = M), crossWord w L ≫ eqToHom (congrArg prodList h) =
        eqToHom (congrArg prodList eL) ≫ crossWord w L' ≫
          eqToHom (congrArg prodList (eL ▸ h)) := by
    intro L L' w eL M h
    subst eL
    simp
  have hw := snd (crossTo_blockWord true A B [])
  simp only [crossTo] at hw
  rw [← Category.assoc (crossWord _ _), cast _ (congrArg (A ++ ·) (List.append_nil B).symm) hb, hw]
  have w₁ : ∀ {L : List C} (e : B = L),
      eqToHom (congrArg prodList (congrArg (A ++ ·) e)) ≫ (appendIso A L).inv =
        (appendIso A B).inv ≫ prodList A ◁ eqToHom (congrArg prodList e) := by
    rintro L rfl
    simp
  have w₂ : ∀ {L : List C} (e : L = A),
      (appendIso B L).hom ≫ eqToHom (congrArg prodList (congrArg (B ++ ·) e)) =
        prodList B ◁ eqToHom (congrArg prodList e) ≫ (appendIso B A).hom := by
    rintro L rfl
    simp
  have h₀ : ∀ D : List C, (appendIso D []).hom ≫ eqToHom (congrArg prodList (List.append_nil D)) =
      (ρ_ (prodList D)).hom := fun D => by
    refine (cancel_epi (ρ_ (prodList D)).inv).1 ?_
    rw [Iso.inv_hom_id, ← eqToHom_appendIso_nil_inv D]
    refine (Category.assoc (eqToHom _) _ _).trans ?_
    refine (congrArg (eqToHom _ ≫ ·) (Iso.inv_hom_id_assoc (appendIso D []) _)).trans ?_
    simp
  simp only [Category.assoc]
  rw [reassoc_of% (w₁ (List.append_nil B).symm)]
  erw [eqToHom_trans_assoc, reassoc_of% (w₂ (List.append_nil A)), Iso.hom_inv_id_assoc]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_appendIso_nil_inv B,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₀ A]
  obtain ⟨e, he⟩ : ∃ e, e = (β_ (prodList A) (prodList B)).hom := ⟨_, rfl⟩
  have hn : e ≫ (K ⊗ₘ c) = (c ⊗ₘ K) ≫ (β_ (𝟙_ C) T).hom := by
    rw [he]; exact (BraidedCategory.braiding_naturality c K).symm
  simp only [crossPair, if_true, ← he]
  refine congrArg ((appendIso A B).inv ≫ ·) ?_
  calc _ = (e ≫ (K ⊗ₘ c)) ≫ (ρ_ T).hom := by monoidal
    _ = _ := by rw [hn, braiding_tensorUnit_left]; simp

end FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations.CylinderLie

open TangleB TangleB.RibbonCat LinkedRings

/-- **The top of a frame is that of a normal plat** whose permutation exchanges the two blocks. -/
theorem exists_platTop_eq_frameTops (g : ℕ) :
    ∃ (w : List (ℕ × Bool)) (hb : permuteBy w (endBands g g) = endBands g g),
      (∀ c ∈ w, c.1 + 1 < 2 * (g + g)) ∧
      (∀ i < 2 * g, (permuteBy w (List.range (2 * (g + g)))).getD i 0 = 2 * g + i) ∧
      platTop g g w hb = frameTops g := by
  have hl : (legsList (pt true) (pt false) g).length = 2 * g := length_legsList _ _ _
  let Q := legsList (pt true) (pt false) g
  have hb : permuteBy (blockWord true Q.length Q.length) (Q ++ Q) = Q ++ Q := by
    have h := permuteBy_blockWord true Q Q ([] : List RibbonCat)
    simpa using h
  refine ⟨blockWord true Q.length Q.length, hb, fun c hc => ?_, fun i hi => ?_, ?_⟩
  · have key : ∀ a b : ℕ, ∀ d ∈ blockWord true a b, d.1 + 1 < a + b := by
      intro a b
      induction a with
      | zero => simp [blockWord]
      | succ a ih =>
        intro d hd
        simp only [blockWord, shiftBy, moveWord, List.mem_append, List.mem_map,
          List.mem_range] at hd
        rcases hd with ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
        · have := ih e he
          simp only
          omega
        · simp only
          omega
    have := key _ _ c hc
    simp only [Q, hl] at this
    omega
  · have h := permuteBy_blockWord true (List.range (2 * g))
      ((List.range (2 * g)).map (2 * g + ·)) []
    simp only [List.append_nil, List.length_map, List.length_range, ← List.range_add] at h
    simp only [Q, hl, show 2 * (g + g) = 2 * g + 2 * g by omega, h]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi)]
    simp
  · have hcaps : ∀ k : ℕ, (capsList fun _ : Fin k => cap' true) = capsMany (cap' true) k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [capsList, capsMany, ih]
    rw [frameTops, hcaps]
    exact crossWord_blockWord_caps Q Q ((legsIso _ _ g).hom ≫ capsMany (cap' true) g)
      ((legsIso _ _ g).hom ≫ (arcsIso g).hom) hb

end FiniteTypeFoundations.CylinderLie

end
