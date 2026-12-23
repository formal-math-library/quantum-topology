/-
Moves which do nothing, also behind further colours and with further pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideInverse
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried

/-!
# Doing nothing behind colours

Pairs pass the identity of the colours trivially, as its passage is idempotent.  So doing nothing
with further pairs pushes by the identity; so does doing nothing behind further colours, compared
by a square with doing nothing.

## Main definitions

* `Push.TailMove.IsNeutral`: doing nothing behind some number of colours.

## Main results

* `Push.pairPass_id`, `Push.TailMove.IsNeutral.pushAt_eq`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorId)

noncomputable section

namespace BordismPresentation.Push

namespace Forest

open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorIso swapHead swapHeadNat)

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a X : M}

/-- Two squares of identities read along changed sides are natural along their comparison. -/
theorem isNatural_changed {B : Type*} [Bicategory B] {b c b' c' : B} {u : b ⟶ c} {v : b' ⟶ c'}
    {f f₁ f₂ : b ⟶ b'} {g g₁ g₂ : c ⟶ c'} (s : BicatSquare u v f g) (p₁ : f ≅ f₁) (q₁ : g ≅ g₁)
    (p₂ : f ≅ f₂) (q₂ : g ≅ g₂) {x : f₁ ⟶ f₂} {y : g₁ ⟶ g₂} (hx : x = p₁.inv ≫ p₂.hom)
    (hy : y = q₁.inv ≫ q₂.hom) :
    BicatSquare.IsNatural (BicatSquare.changeSides p₁ q₁ s) (BicatSquare.changeSides p₂ q₂ s)
      x y := by
  subst hx hy
  exact (BicatSquare.isNatural_changeSides s p₁ q₁).inv_cells.trans
    (BicatSquare.isNatural_changeSides s p₂ q₂)

/-- The identity behind a slot respects the pants. -/
theorem respects_tensorId_pants (m : tensorObj a a ⟶ a) :
    Respects (tensorId a X)
      (show Carries (pantsHead m X) (pantsHead m X) (tensorHom (𝟙 a) (𝟙 X)) from
        pantsHeadNat m (𝟙 X))
      (Carries.id (pantsHead m X)) := by
  simp only [Respects]
  rw [pantsHeadNat_id]
  exact isNatural_changed _ _ _ _ _ (by simp) (by simp)

end Forest

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q : B}

/-- An idempotent square between identities is that of the identities. -/
theorem eq_idSides_of_idempotent {P : Q ⟶ Q} {s : BicatSquare P P (𝟙 Q) (𝟙 Q)}
    (h : BicatSquare.IsNatural (BicatSquare.comp s s) s (λ_ (𝟙 Q)).hom (λ_ (𝟙 Q)).hom) :
    s = BicatSquare.idSides P := by
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h
  obtain ⟨z, hs⟩ : ∃ z : P ≅ P, s = λ_ P ≪≫ z ≪≫ (ρ_ P).symm :=
    ⟨(λ_ P).symm ≪≫ s ≪≫ ρ_ P, by simp⟩
  have hz : z.hom ≫ z.hom = z.hom := by
    rw [hs] at h
    simp only [Iso.trans_hom, Iso.symm_hom] at h
    calc
      _ = 𝟙 _ ⊗≫ z.hom ⊗≫ z.hom ⊗≫ 𝟙 _ := by bicategory
      _ = (λ_ P).inv ≫ (λ_ (𝟙 Q ≫ P)).inv ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ 𝟙 Q ◁ ((λ_ P).hom ≫ z.hom ≫ (ρ_ P).inv) ≫ (α_ _ _ _).inv ≫
            ((λ_ P).hom ≫ z.hom ≫ (ρ_ P).inv) ▷ 𝟙 Q ≫ (α_ _ _ _).hom ≫
              P ◁ (λ_ (𝟙 Q)).hom) ≫ (ρ_ P).hom := by bicategory
      _ = _ := by rw [← h]; bicategory
  have he : z.hom = 𝟙 P := (cancel_epi z.hom).1 (hz.trans (Category.comp_id _).symm)
  ext
  rw [hs]
  simp [he]

variable {Q₁ Z : B}

/-- The cell of doing nothing behind a colour against that of doing nothing. -/
theorem idle_behind_eq {T : Q₁ ⟶ Q₁} (c : T ≅ 𝟙 Q₁) {x : Q₁ ⟶ Q} (d : Q ⟶ Z)
    {n : BicatSquare x x T (𝟙 Q)}
    (hn : n = BicatSquare.changeSides c.symm (Iso.refl _) (BicatSquare.idSides x)) :
    (((α_ (𝟙 Q₁) x d).symm ≪≫ whiskerRightIso (ρ_ x ≪≫ (λ_ x).symm).symm d ≪≫
          α_ x (𝟙 Q) d).hom ≫
        x ◁ (λ_ (𝟙 Q ≫ d)).inv ≫ (α_ _ _ _).inv ≫ n.inv ▷ (𝟙 Q ≫ d) ≫ (α_ _ _ _).hom ≫
          T ◁ ((α_ (𝟙 Q₁) x d).symm ≪≫ whiskerRightIso (ρ_ x ≪≫ (λ_ x).symm).symm d ≪≫
            α_ x (𝟙 Q) d).inv) ≫
        T ◁ (λ_ (𝟙 Q₁ ≫ x ≫ d)).inv ≫ (α_ _ _ _).inv ≫
          (whiskerRightIso c (𝟙 Q₁)).hom ▷ (𝟙 Q₁ ≫ x ≫ d) ≫ (α_ _ _ _).hom =
      (λ_ (𝟙 Q₁ ≫ x ≫ d)).inv ≫ 𝟙 Q₁ ◁ (λ_ (𝟙 Q₁ ≫ x ≫ d)).inv := by
  subst hn
  dsimp [BicatSquare.changeSides, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (c.inv ≫ c.hom) ▷ (x ≫ d) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- Pairs pass the identity of the colours trivially. -/
theorem pairPass_id (a b : Fin q) :
    ColourMap.pairNat (Forest.ColourMap.id q : ColourMap D q q) a b = BicatSquare.idSides _ := by
  apply eq_idSides_of_idempotent
  have h := pairPass_congr D
    (Forest.respects_leftUnitor (Forest.Carries.id (Forest.act D.mul q a)))
    (Forest.respects_leftUnitor (Forest.Carries.id (Forest.act D.mul q b)))
  rw [pairPass_comp] at h
  exact h

/-- Doing nothing with a further pair does nothing. -/
theorem TailMove.idle_cons (ps : List (Fin q × Fin q)) (a b : Fin q) :
    (TailMove.idle D q ps).cons a b = TailMove.idle D q ((a, b) :: ps) := by
  simp only [TailMove.idle, TailMove.cons]
  rw [pairPass_id]
  have k : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q Z : B} (P R : Q ⟶ Q) (d : Q ⟶ Z),
      ((α_ P R d).hom ≫ P ◁ (λ_ (R ≫ d)).inv ≫ (α_ _ _ _).inv ≫
          (BicatSquare.idSides P).inv ▷ (R ≫ d) ≫ (α_ _ _ _).hom ≫ 𝟙 Q ◁ (α_ P R d).inv =
        (λ_ ((P ≫ R) ≫ d)).inv) ∧
      (𝟙 Q ◁ (α_ P R d).hom ≫ (α_ _ _ _).inv ≫ (BicatSquare.idSides P).hom ▷ (R ≫ d) ≫
          (α_ _ _ _).hom ≫ P ◁ (λ_ (R ≫ d)).hom ≫ (α_ P R d).inv = (λ_ ((P ≫ R) ≫ d)).hom) := by
    intro B _ Q Z P R d
    simp only [BicatSquare.idSides, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
    constructor <;> bicategory
  congr 1
  · exact (k _ _ _).1
  · exact (k _ _ _).2

/-- Doing nothing carrying pairs does nothing. -/
theorem TailMove.idle_withPairs :
    ∀ ps : List (Fin q × Fin q), (TailMove.idle D q []).withPairs ps = TailMove.idle D q ps
  | [] => rfl
  | (a, b) :: ps => by rw [TailMove.withPairs, idle_withPairs ps, TailMove.idle_cons]

/-- Doing nothing behind a colour against doing nothing. -/
def TailMove.idleBehindSquare (q : ℕ) :
    MoveSquare (TailMove.idle D q []).behind (TailMove.idle D (q + 1) [])
      (TailMove.idle D (q + 1) []) (TailMove.idle D (q + 1) []) where
  source := rfl
  right := rfl
  down := rfl
  target := rfl
  iso := whiskerRightIso (tensorId D.obj (Forest.slots D.obj q)) _
  colours c := by cases c using Fin.cases <;> rfl
  respects c := by
    induction c using Fin.cases with
    | zero =>
      refine Forest.Respects.whiskerRight ?_ (Forest.Carries.id _)
      exact Forest.respects_tensorId_pants D.mul
    | succ c =>
      refine Forest.Respects.whiskerRight ?_ (Forest.Carries.id _)
      exact Forest.respects_shift_id _
  cups := by
    ext
    simp [TailMove.idle, TailMove.behind, Forest.addBehind, Forest.ColourMap.id,
      Forest.cupHeadNat_id]
    dsimp [whiskerLeftIso, whiskerRightIso, Forest.ColourMap.behind]
    bicategory

/-- Doing nothing behind some number of colours. -/
inductive TailMove.IsNeutral : ℕ → ∀ {q : ℕ}, TailMove D q q → Prop
  /-- Doing nothing. -/
  | idle (q : ℕ) : IsNeutral 0 (TailMove.idle D q [])
  /-- A further colour. -/
  | behind {n q : ℕ} {W : TailMove D q q} : IsNeutral n W → IsNeutral (n + 1) W.behind

variable {D}

/-- Doing nothing behind colours has inverse cells. -/
theorem TailMove.IsNeutral.isInverse {n : ℕ} {W : TailMove D q q} (h : IsNeutral D n W) :
    W.IsInverse := by
  induction h with
  | idle => exact TailMove.isInverse_idle _
  | behind _ ih => exact ih.behind

/-- Doing nothing behind colours keeps the colours. -/
theorem TailMove.IsNeutral.toFun_eq {n : ℕ} {W : TailMove D q q} (h : IsNeutral D n W) :
    W.map.toFun = id := by
  induction h with
  | idle => rfl
  | @behind n q W _ ih =>
    change Forest.behindFun W.map.toFun = id
    rw [ih]
    funext i
    cases i using Fin.cases <;> rfl

/-- Doing nothing behind colours has no pairs. -/
theorem TailMove.IsNeutral.source_eq {n : ℕ} {W : TailMove D q q} (h : IsNeutral D n W) :
    W.source = [] ∧ W.target = [] := by
  induction h with
  | idle => exact ⟨rfl, rfl⟩
  | behind _ ih => simp [TailMove.behind, ih.1, ih.2]

/-- A move behind a colour of those doing nothing compares with one behind one fewer. -/
theorem TailMove.IsNeutral.exists_square {n : ℕ} {W : TailMove D q q}
    (h : IsNeutral D (n + 1) W) :
    ∃ W' : TailMove D q q, IsNeutral D n W' ∧ ∃ S : MoveSquare W W' W' W', S.IsPush := by
  induction n generalizing q W with
  | zero =>
    cases h with
    | behind h' =>
      cases h'
      refine ⟨_, .idle _, TailMove.idleBehindSquare D _, ?_⟩
      rename_i m
      have e := TailMove.homAt_rfl (TailMove.idle D (m + 1) [])
      simp only [MoveSquare.IsPush, TailMove.idleBehindSquare]
      refine (congrArg (fun y => (TailMove.idle D m []).behind.hom ≫
        tensorHom (𝟙 D.obj) (𝟙 (Forest.slots D.obj m)) ◁ y ≫ _) e).trans
        (Eq.trans ?_ (congrArg₂ (fun x y => x ≫ 𝟙 (Forest.slots D.obj (m + 1)) ◁ y) e e).symm)
      exact idle_behind_eq _ _ (Forest.capHeadNat_id _ _)
  | succ n ih =>
    cases h with
    | behind h' =>
      obtain ⟨W', hW', S, hS⟩ := ih h'
      exact ⟨W'.behind, hW'.behind, S.behind, hS.behind⟩

/-- **Doing nothing behind colours pushes by the identity.** -/
theorem TailMove.IsNeutral.pushAt_eq {n : ℕ} {W : TailMove D q q} (h : IsNeutral D n W)
    (ps : List (Fin q × Fin q)) (e : (W.withPairs ps).source = ps)
    (e' : (W.withPairs ps).target = ps) :
    (W.withPairs ps).pushAt.{w, v, u₁, u} e e' = 𝟙 _ := by
  induction n generalizing q W with
  | zero =>
    cases h
    revert e e'
    rw [TailMove.idle_withPairs]
    intro e e'
    exact TailMove.pushAt_idle ps
  | succ n ih =>
    obtain ⟨W', hW', S, hS⟩ := h.exists_square
    obtain ⟨S', hS'⟩ := hS.withPairs ps
    have hm : W.map.mapPairs ps = ps := by simp [ColourMap.mapPairs, h.toFun_eq]
    have hm' : W'.map.mapPairs ps = ps := by simp [ColourMap.mapPairs, hW'.toFun_eq]
    have k := hS'.push_eq.{w, v, u₁, u}
    revert k
    generalize S'.right = e₁, S'.source = e₂, S'.down = e₃, S'.target = e₄
    revert e₁ e₂ e₃ e₄
    rw [hm, hm']
    intro e₁ e₂ e₃ e₄ k
    have t' : (W'.withPairs ps).target = ps := by
      rw [TailMove.withPairs_target, hW'.source_eq.2, hm', List.append_nil]
    have s' : (W'.withPairs ps).source = ps := e₂.trans e
    have key : ∀ {a b c d : List (Fin q × Fin q)} (ha : a = ps) (hb : b = ps) (hc : c = ps)
        (hd : d = ps) {M M' : TailMove D q q} (h₀ : M.source = a) (h₁ : M.target = b)
        (h₂ : M'.source = b) (h₃ : M'.target = d) (h₄ : M'.source = a) (h₅ : M'.target = c)
        (h₆ : M'.source = c),
        M.pushAt.{w, v, u₁, u} h₀ h₁ ≫ M'.pushAt h₂ h₃ = M'.pushAt h₄ h₅ ≫ M'.pushAt h₆ h₃ →
        M'.pushAt.{w, v, u₁, u} (h₄.trans ha) (h₅.trans hc) = 𝟙 _ →
        M.pushAt.{w, v, u₁, u} (h₀.trans ha) (h₁.trans hb) = 𝟙 _ := by
      intro a b c d ha hb hc hd
      subst ha hb hc hd
      intro M M' h₀ h₁ h₂ h₃ h₄ h₅ h₆ k k'
      rw [k', Category.comp_id, Category.comp_id] at k
      exact k
    exact key e e' t' t' rfl rfl e₁ rfl e₂ rfl e₃ k (ih hW' ps s' t')

end BordismPresentation.Push
