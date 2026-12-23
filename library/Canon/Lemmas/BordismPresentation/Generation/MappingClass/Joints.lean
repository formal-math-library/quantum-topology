/-
The handles of a standard component and the seams inside and between them.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.StandardAlgebra
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves

/-!
# Seams in a standard component

The component `e ∘ T^g ∘ u` with `T = m ∘ Δ` has a copy of the copants and one of the pants in
each of its `g` handles.  Reassociating, which is an isomorphism exact on all points, shows the
component as a composite over any seam: over the two legs of a handle as `(X ∘ m) ∘ (Δ ∘ S)`, and
over the junction of two neighbouring handles as `X ∘ ((Δ ∘ m) ∘ S)`.  A realised isomorphism of
`Δ ∘ m` with another composite shows the seam of that composite in the component.

## Main definitions

* `BordismPresentation.Generation.beforeSeam p`: `p` handles after the cup, the last on the
  outside.

## Main results

* `BordismPresentation.Generation.exists_isRealised_openComposite`: a composite in the middle is
  opened at its seam.
* `BordismPresentation.Generation.exists_isRealised_legSeam`: the legs of a handle.
* `BordismPresentation.Generation.exists_isRealised_junction`: the junction of two handles.
-/

open CategoryTheory Bicategory BordismB
open CategoryTheory.Bicategory.RibbonGen₁ (A)
open BordismB.BordismBicat (monoidalCells)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

section Composites

universe u

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b c d : FreeMonoidalCategory G₀}

variable (o m) in
/-- A point of the part applied first, in the value of a composite. -/
abbrev firstPart (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (w : (valueBordism o m f).carrier) : (valueBordism o m (g.comp f)).carrier :=
  glueL (valueBordism o m f) (valueBordism o m g) w

variable (o m) in
/-- A point of the part applied last, in the value of a composite. -/
abbrev secondPart (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (w : (valueBordism o m g).carrier) : (valueBordism o m (g.comp f)).carrier :=
  glueR (valueBordism o m f) (valueBordism o m g) w

/-- A composite of realised isomorphisms, point by point. -/
theorem exists_isRealised_trans {f g h : BinarySentence G₁ a b}
    {p : CollarDiffeo (valueBordism o m f) (valueBordism o m g)}
    {q : CollarDiffeo (valueBordism o m g) (valueBordism o m h)}
    (hp : IsRealised o m t f g p) (hq : IsRealised o m t g h q) :
    ∃ r, IsRealised o m t f h r ∧ ∀ x, r x = q (p x) :=
  ⟨_, hp.trans hq, fun _ => rfl⟩

/-- A realised isomorphism of the part applied last extends to the composite. -/
theorem exists_isRealised_glue_last (S : BinarySentence G₁ a b) {g g' : BinarySentence G₁ b c}
    {q : CollarDiffeo (valueBordism o m g) (valueBordism o m g')} (hq : IsRealised o m t g g' q) :
    ∃ r, IsRealised o m t (g.comp S) (g'.comp S) r ∧
      ∀ w, r (secondPart o m S g w) = secondPart o m S g' (q w) :=
  ⟨_, (IsRealised.refl S).glue hq, glueDiffeo_glueR (CollarDiffeo.refl (valueBordism o m S)) q⟩

/-- A realised isomorphism of the part applied first extends to the composite. -/
theorem exists_isRealised_glue_first {f f' : BinarySentence G₁ a b}
    {p : CollarDiffeo (valueBordism o m f) (valueBordism o m f')} (hp : IsRealised o m t f f' p)
    (X : BinarySentence G₁ b c) :
    ∃ r, IsRealised o m t (X.comp f) (X.comp f') r ∧
      (∀ w, r (firstPart o m f X w) = firstPart o m f' X (p w)) ∧
      ∀ x, r (secondPart o m f X x) = secondPart o m f' X x :=
  ⟨_, hp.glue (IsRealised.refl X), glueDiffeo_glueL p (CollarDiffeo.refl (valueBordism o m X)),
    fun x => (glueDiffeo_glueR p (CollarDiffeo.refl (valueBordism o m X)) x).trans rfl⟩

/-- The associator is realised by an isomorphism which keeps the points of the three parts. -/
theorem exists_isRealised_assoc_apply (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) :
    ∃ p, IsRealised o m t (h.comp (g.comp f)) ((h.comp g).comp f) p ∧
      (∀ w, p (firstPart o m (g.comp f) h (firstPart o m f g w)) =
        firstPart o m f (h.comp g) w) ∧
      (∀ w, p (firstPart o m (g.comp f) h (secondPart o m f g w)) =
        secondPart o m f (h.comp g) (firstPart o m g h w)) ∧
      ∀ w, p (secondPart o m (g.comp f) h w) =
        secondPart o m f (h.comp g) (secondPart o m g h w) := by
  obtain ⟨Θ, hΘ, hl, hm, hr⟩ := (monoidalCells 1).associator
    ((BordismBicat 1).evalSentence o m f) ((BordismBicat 1).evalSentence o m g)
    ((BordismBicat 1).evalSentence o m h)
  obtain ⟨p, hp, hpΘ⟩ := exists_isRealised_of_symbol_inv (t := t) (.assocComp h g f) hΘ
  exact ⟨p, hp, fun w => (hpΘ _).trans (hl w), fun w => (hpΘ _).trans (hm w),
    fun w => (hpΘ _).trans (hr w)⟩

/-- The inverse associator, point by point. -/
theorem exists_isRealised_assocInv_apply (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) :
    ∃ p, IsRealised o m t ((h.comp g).comp f) (h.comp (g.comp f)) p ∧
      (∀ w, p (secondPart o m f (h.comp g) (firstPart o m g h w)) =
        firstPart o m (g.comp f) h (secondPart o m f g w)) ∧
      ∀ w, p (secondPart o m f (h.comp g) (secondPart o m g h w)) =
        secondPart o m (g.comp f) h w := by
  obtain ⟨p, hp, -, pm, pr⟩ := exists_isRealised_assoc_apply (t := t) f g h
  exact ⟨p.symm, hp.symm, fun w => (congrArg p.symm (pm w)).symm.trans (p.symm_apply_apply _),
    fun w => (congrArg p.symm (pr w)).symm.trans (p.symm_apply_apply _)⟩

/-- **A composite in the middle opened at its seam.**  Given a realised isomorphism `ψ` of `W`
with `Y ∘ Z`, the composite `X ∘ (W ∘ S)` is `(X ∘ Y) ∘ (Z ∘ S)`, and the points of `Y ∘ Z` read
through `ψ`, and those of `X`, keep their places. -/
theorem exists_isRealised_openComposite {a₀ a₁ a₂ a₃ a₄ : FreeMonoidalCategory G₀}
    (S : BinarySentence G₁ a₀ a₁) {Z : BinarySentence G₁ a₁ a₂} {Y : BinarySentence G₁ a₂ a₃}
    {W : BinarySentence G₁ a₁ a₃} (X : BinarySentence G₁ a₃ a₄)
    {ψ : CollarDiffeo (valueBordism o m (Y.comp Z)) (valueBordism o m W)}
    (hψ : IsRealised o m t (Y.comp Z) W ψ) :
    ∃ e, IsRealised o m t (X.comp (W.comp S)) ((X.comp Y).comp (Z.comp S)) e ∧
      (∀ z, e (firstPart o m (W.comp S) X
          (secondPart o m S W (ψ (firstPart o m Z Y z)))) =
        firstPart o m (Z.comp S) (X.comp Y) (secondPart o m S Z z)) ∧
      (∀ y, e (firstPart o m (W.comp S) X
          (secondPart o m S W (ψ (secondPart o m Z Y y)))) =
        secondPart o m (Z.comp S) (X.comp Y) (firstPart o m Y X y)) ∧
      ∀ x, e (secondPart o m (W.comp S) X x) =
        secondPart o m (Z.comp S) (X.comp Y) (secondPart o m Y X x) := by
  obtain ⟨α, hα, -, αm, αr⟩ := exists_isRealised_assoc_apply (t := t) S W X
  obtain ⟨β, hβ, βl, βm, βr⟩ := exists_isRealised_assoc_apply (t := t) Z Y X
  obtain ⟨γ, hγ, γm, γr⟩ := exists_isRealised_assocInv_apply (t := t) S Z (X.comp Y)
  obtain ⟨ξ, hξ, ξl, ξr⟩ := exists_isRealised_glue_first hψ.symm X
  obtain ⟨ζ, hζ, ζa⟩ := exists_isRealised_trans hξ hβ
  obtain ⟨δ, hδ, δr⟩ := exists_isRealised_glue_last S hζ
  obtain ⟨η, hη, ηa⟩ := exists_isRealised_trans hα hδ
  obtain ⟨e, he, ea⟩ := exists_isRealised_trans hη hγ
  refine ⟨e, he, fun z => ?_, fun y => ?_, fun x => ?_⟩
  · rw [ea, ηa, αm, δr, ζa, ξl, ψ.symm_apply_apply, βl, γm]
  · rw [ea, ηa, αm, δr, ζa, ξl, ψ.symm_apply_apply, βm, γr]
  · rw [ea, ηa, αr, δr, ζa, ξr, βr, γr]

end Composites

variable {I : BuildInput}

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁.{0} a b →
    BinarySentence RibbonGen₁.{0} a b → Type}
  {t : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
    G₂ f g → ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) f ⟶
      (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) g)}

/-- One handle `handleSentence = m ∘ Δ` on the circle. -/
abbrev handleSentence : BinarySentence RibbonGen₁.{0} A A :=
  RibbonGen₁.m.comp RibbonGen₁.Δ

variable (I) in
/-- The value of a sentence in the generators of the built data. -/
abbrev dataBordism {a b : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence RibbonGen₁.{0} a b) :=
  valueBordism (fun _ => I.data.obj) (dataHom I.data) f

variable (I) in
/-- A point of the part applied first, for the built data. -/
abbrev dataFirst {a b c : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence RibbonGen₁.{0} a b)
    (g : BinarySentence RibbonGen₁.{0} b c) :=
  firstPart (fun _ => I.data.obj) (dataHom I.data) f g

variable (I) in
/-- A point of the part applied last, for the built data. -/
abbrev dataSecond {a b c : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence RibbonGen₁.{0} a b)
    (g : BinarySentence RibbonGen₁.{0} b c) :=
  secondPart (fun _ => I.data.obj) (dataHom I.data) f g

/-- The cup and `p` handles after it, each composed on the outside. -/
def beforeSeam : ℕ → BinarySentence RibbonGen₁.{0} .unit A
  | 0 => RibbonGen₁.u
  | p + 1 => handleSentence.comp (beforeSeam p)

/-- The first handle. -/
theorem handlesPiece_zero (g : ℕ) (h : 0 < g + 1) (w : (dataBordism I handleSentence).carrier) :
    handlesPiece I (g + 1) ⟨0, h⟩ w = dataFirst I handleSentence (handles g) w := rfl

/-- The later handles are those of the other composite. -/
theorem handlesPiece_succ (g i : ℕ) (h : i + 1 < g + 1)
    (w : (dataBordism I handleSentence).carrier) :
    handlesPiece I (g + 1) ⟨i + 1, h⟩ w =
      dataSecond I handleSentence (handles g)
        (handlesPiece I g ⟨i, Nat.lt_of_succ_lt_succ h⟩ w) := rfl

/-- The first handle after a seam is moved before it: the other handles after it keep their
places. -/
theorem exists_isRealised_moveHandle (S : BinarySentence RibbonGen₁.{0} .unit A) (q : ℕ) :
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t ((afterJoin (q + 1)).comp S)
        ((afterJoin q).comp (handleSentence.comp S)) e ∧
      (∀ w, e (dataSecond I S ((afterJoin (q + 1))) (dataFirst I ((handles (q + 1)))
          RibbonGen₁.e (dataFirst I handleSentence (handles q) w))) =
        dataFirst I ((handleSentence.comp S)) (afterJoin q) (dataSecond I S handleSentence w)) ∧
      ∀ x, e (dataSecond I S ((afterJoin (q + 1))) (dataFirst I ((handles (q + 1)))
          RibbonGen₁.e (dataSecond I handleSentence (handles q) x))) =
        dataSecond I ((handleSentence.comp S)) (afterJoin q)
          (dataFirst I (handles q) RibbonGen₁.e x) := by
  obtain ⟨α, hα, αl, αm, -⟩ := exists_isRealised_assoc_apply (t := t) handleSentence
    (handles q) RibbonGen₁.e
  obtain ⟨δ, hδ, δr⟩ := exists_isRealised_glue_last S hα
  obtain ⟨β, hβ, βm, βr⟩ := exists_isRealised_assocInv_apply (t := t) S handleSentence
    (afterJoin q)
  obtain ⟨e, he, ea⟩ := exists_isRealised_trans hδ hβ
  refine ⟨e, he, fun w => ?_, fun x => ?_⟩
  · exact (ea _).trans ((congrArg β ((δr _).trans (congrArg _ (αl w)))).trans (βm w))
  · exact (ea _).trans ((congrArg β ((δr _).trans (congrArg _ (αm x)))).trans (βr _))

/-- **A component split over a seam between handles**: `q` handles stay after the seam, and
each keeps its place. -/
theorem exists_isRealised_split : ∀ (p q g : ℕ) (hg : p + q = g),
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t (closedComponentSentence g)
        ((afterJoin q).comp (beforeSeam p)) e ∧
      ∀ (j : Fin q) w, e (componentHandle I g ⟨p + j, by omega⟩ w) =
        dataSecond I (beforeSeam p) (afterJoin q)
          (dataFirst I (handles q) RibbonGen₁.e (handlesPiece I q j w))
  | 0, q, g, hg => by
    obtain rfl : q = g := (Nat.zero_add q).symm.trans hg
    refine ⟨_, IsRealised.refl (closedComponentSentence q), fun j w => ?_⟩
    have hj : (⟨0 + j, by omega⟩ : Fin q) = j := Fin.ext (Nat.zero_add _)
    rw [hj]
    rfl
  | p + 1, q, g, hg => by
    obtain ⟨e, he, hej⟩ := exists_isRealised_split p (q + 1) g (by omega)
    obtain ⟨e', he', -, he'j⟩ := exists_isRealised_moveHandle (t := t) (beforeSeam p) q
    obtain ⟨f, hf, fa⟩ := exists_isRealised_trans he he'
    refine ⟨f, hf, fun j w => ?_⟩
    have hj : (⟨p + 1 + j, by omega⟩ : Fin g) = ⟨p + (⟨j + 1, by omega⟩ : Fin (q + 1)), by
        simp only; omega⟩ := Fin.ext (by simp only; omega)
    rw [hj]
    exact (fa _).trans ((congrArg e' ((hej _ w).trans (congrArg _ (congrArg _
      (handlesPiece_succ q j _ w))))).trans (he'j _))

/-- **The legs of a handle.**  With `q` handles after the handle `p`, the component is the
composite over the two legs of this handle; its copants and pants, and the handles after it, keep
their places. -/
theorem exists_isRealised_legSeam (p q g : ℕ) (hg : p + (q + 1) = g) :
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t (closedComponentSentence g)
        (((afterJoin q).comp RibbonGen₁.m).comp (RibbonGen₁.Δ.comp (beforeSeam p))) e ∧
      (∀ w, e (componentHandle I g ⟨p, by omega⟩
          (dataFirst I RibbonGen₁.Δ RibbonGen₁.m w)) =
        dataFirst I ((RibbonGen₁.Δ.comp (beforeSeam p))) (((afterJoin q).comp RibbonGen₁.m))
          (dataSecond I (beforeSeam p) RibbonGen₁.Δ w)) ∧
      (∀ w, e (componentHandle I g ⟨p, by omega⟩
          (dataSecond I RibbonGen₁.Δ RibbonGen₁.m w)) =
        dataSecond I ((RibbonGen₁.Δ.comp (beforeSeam p))) (((afterJoin q).comp RibbonGen₁.m))
          (dataFirst I RibbonGen₁.m (afterJoin q) w)) ∧
      ∀ (j : Fin q) w, e (componentHandle I g ⟨p + 1 + j, by omega⟩ w) =
        dataSecond I ((RibbonGen₁.Δ.comp (beforeSeam p))) (((afterJoin q).comp RibbonGen₁.m))
          (dataSecond I RibbonGen₁.m (afterJoin q)
            (dataFirst I (handles q) RibbonGen₁.e (handlesPiece I q j w))) := by
  obtain ⟨e, he, hej⟩ := exists_isRealised_split (t := t) p (q + 1) g hg
  obtain ⟨e', he', he'T, he'j⟩ := exists_isRealised_moveHandle (t := t) (beforeSeam p) q
  obtain ⟨e'', he'', heΔ, hem, heX⟩ := exists_isRealised_openComposite (t := t) (beforeSeam p)
    (afterJoin q)
    (IsRealised.refl (o := (fun _ => I.data.obj)) (m := (dataHom I.data)) handleSentence)
  have h0 : ∀ w, e' (e (componentHandle I g ⟨p, by omega⟩ w)) =
      dataFirst I ((handleSentence.comp (beforeSeam p))) (afterJoin q)
        (dataSecond I (beforeSeam p) handleSentence w) := fun w =>
    (congrArg e' ((hej (⟨0, Nat.succ_pos q⟩ : Fin (q + 1)) w).trans (congrArg _ (congrArg _
      (handlesPiece_zero q (Nat.succ_pos q) w))))).trans (he'T w)
  obtain ⟨f', hf', fa'⟩ := exists_isRealised_trans he he'
  obtain ⟨f, hf, fa⟩ := exists_isRealised_trans hf' he''
  refine ⟨f, hf, fun w => ?_, fun w => ?_, fun j w => ?_⟩
  · exact (fa _).trans ((congrArg e'' ((fa' _).trans (h0 _))).trans (heΔ w))
  · exact (fa _).trans ((congrArg e'' ((fa' _).trans (h0 _))).trans (hem w))
  · have hj : (⟨p + 1 + j, by omega⟩ : Fin g) = ⟨p + (⟨j + 1, by omega⟩ : Fin (q + 1)), by
        simp only; omega⟩ := Fin.ext (by simp only; omega)
    rw [hj]
    exact (fa _).trans ((congrArg e'' ((fa' _).trans ((congrArg e' ((hej _ w).trans
      (congrArg _ (congrArg _ (handlesPiece_succ q j _ w))))).trans (he'j _)))).trans (heX _))

/-- **The junction of two handles.**  The component is `Δ ∘ m` in the middle, made of the pants
of the handle `p` and the copants of the next one. -/
theorem exists_isRealised_junction (p q g : ℕ) (hg : p + (q + 2) = g) :
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t (closedComponentSentence g)
      (((afterJoin q).comp RibbonGen₁.m).comp
        ((RibbonGen₁.Δ.comp RibbonGen₁.m).comp (RibbonGen₁.Δ.comp (beforeSeam p)))) e ∧
      (∀ w, e (componentHandle I g ⟨p, by omega⟩
          (dataSecond I RibbonGen₁.Δ RibbonGen₁.m w)) =
        dataFirst I (((RibbonGen₁.Δ.comp RibbonGen₁.m).comp (RibbonGen₁.Δ.comp (beforeSeam p))))
          (((afterJoin q).comp RibbonGen₁.m))
          (dataSecond I ((RibbonGen₁.Δ.comp (beforeSeam p))) (RibbonGen₁.Δ.comp RibbonGen₁.m)
            (dataFirst I RibbonGen₁.m RibbonGen₁.Δ w))) ∧
      ∀ w, e (componentHandle I g ⟨p + 1, by omega⟩
          (dataFirst I RibbonGen₁.Δ RibbonGen₁.m w)) =
        dataFirst I (((RibbonGen₁.Δ.comp RibbonGen₁.m).comp (RibbonGen₁.Δ.comp (beforeSeam p))))
          (((afterJoin q).comp RibbonGen₁.m))
          (dataSecond I ((RibbonGen₁.Δ.comp (beforeSeam p))) (RibbonGen₁.Δ.comp RibbonGen₁.m)
            (dataSecond I RibbonGen₁.m RibbonGen₁.Δ w)) := by
  obtain ⟨e, he, -, hem, hej⟩ := exists_isRealised_legSeam (t := t) p (q + 1) g hg
  -- `afterJoin (q + 1)` is `(afterJoin q ∘ m) ∘ Δ`
  obtain ⟨α, hα, αl, -, -⟩ := exists_isRealised_assoc_apply (t := t) handleSentence
    (handles q) RibbonGen₁.e
  obtain ⟨β, hβ, βl, -, -⟩ :=
    exists_isRealised_assoc_apply (t := t) RibbonGen₁.Δ RibbonGen₁.m (afterJoin q)
  obtain ⟨γ₀, hγ₀, γl, γm, -⟩ := exists_isRealised_assoc_apply (t := t) RibbonGen₁.m RibbonGen₁.Δ
    ((afterJoin q).comp RibbonGen₁.m)
  obtain ⟨δ, hδ, δm, -⟩ := exists_isRealised_assocInv_apply (t := t)
    (RibbonGen₁.Δ.comp (beforeSeam p)) (RibbonGen₁.Δ.comp RibbonGen₁.m)
    ((afterJoin q).comp RibbonGen₁.m)
  obtain ⟨κ, hκ, κa⟩ := exists_isRealised_trans hα hβ
  obtain ⟨νf, hνf, νfl, νfr⟩ : ∃ r, IsRealised (fun _ => I.data.obj) (dataHom I.data) t
      ((afterJoin (q + 1)).comp RibbonGen₁.m)
      ((((afterJoin q).comp RibbonGen₁.m).comp RibbonGen₁.Δ).comp RibbonGen₁.m) r ∧
      (∀ w, r (dataFirst I RibbonGen₁.m (afterJoin (q + 1)) w) =
        dataFirst I RibbonGen₁.m (((afterJoin q).comp RibbonGen₁.m).comp RibbonGen₁.Δ) w) ∧
      ∀ w, r (dataSecond I RibbonGen₁.m (afterJoin (q + 1)) w) =
        dataSecond I RibbonGen₁.m (((afterJoin q).comp RibbonGen₁.m).comp RibbonGen₁.Δ) (κ w) :=
    ⟨_, (IsRealised.refl RibbonGen₁.m).glue hκ,
      glueDiffeo_glueL (CollarDiffeo.refl (dataBordism I RibbonGen₁.m)) κ,
      glueDiffeo_glueR (CollarDiffeo.refl (dataBordism I RibbonGen₁.m)) κ⟩
  obtain ⟨μ, hμ, μa⟩ := exists_isRealised_trans hνf hγ₀.symm
  obtain ⟨ε, hε, εr⟩ := exists_isRealised_glue_last (RibbonGen₁.Δ.comp (beforeSeam p)) hμ
  obtain ⟨f', hf', fa'⟩ := exists_isRealised_trans he hε
  obtain ⟨f, hf, fa⟩ := exists_isRealised_trans hf' hδ
  refine ⟨f, hf, fun w => ?_, fun w => ?_⟩
  · refine (fa _).trans ?_
    refine (congrArg δ ((fa' _).trans ((congrArg ε (hem w)).trans ((εr _).trans
      (congrArg _ ((μa _).trans ((congrArg γ₀.symm ((νfl _).trans (γl w).symm)).trans
        (γ₀.symm_apply_apply _)))))))).trans ?_
    exact δm _
  · have hj : (⟨p + 1, by omega⟩ : Fin g) =
        ⟨p + 1 + (⟨0, by omega⟩ : Fin (q + 1)), by simp only; omega⟩ :=
      Fin.ext rfl
    rw [hj]
    refine (fa _).trans ?_
    refine (congrArg δ ((fa' _).trans ((congrArg ε ((hej (⟨0, Nat.succ_pos q⟩ : Fin (q + 1))
      _).trans (congrArg _ (congrArg _ (congrArg _ (handlesPiece_zero q (Nat.succ_pos q)
        _)))))).trans ((εr _).trans (congrArg _ ((μa _).trans (congrArg γ₀.symm
          ((νfr _).trans (congrArg _ ((κa _).trans
            ((congrArg β (αl _)).trans (βl w)))))))))))).trans
      ?_
    exact (congrArg δ (congrArg _ ((congrArg γ₀.symm (γm w)).symm.trans
      (γ₀.symm_apply_apply _)))).trans (δm _)

end BordismPresentation.Generation
