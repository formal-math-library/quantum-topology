/-
Gluings of two pieces: descent and restriction of homeomorphisms, injectivity, associativity.
-/
import Canon.Lemmas.ChainFactorization.Gluing.SumStages

/-!
# Gluings of two pieces

A gluing of `P ⊔ Q` that glues a part of the boundary of `P` to a part of that of `Q` embeds
both pieces.  Homeomorphisms pass between the pieces and the glued manifold, and gluing fields
is natural in them, injective and associative.

## Main definitions

* `FieldTheoryResults.BlobGluing.IsPairGluing g`: the first seam lies in the first piece, the second in
  the second piece.

## Main results

* `FieldTheoryResults.BlobGluing.exists_descend`: a homeomorphism that fixes the seams descends.
* `FieldTheoryResults.BlobGluing.exists_restrict`: a homeomorphism that preserves both pieces restricts.
* `FieldTheoryResults.BlobGluing.glue_map_pair`: naturality.
* `FieldTheoryResults.BlobGluing.glue_assoc_pair`: associativity.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {k : ℕ} {P Q Z P' Q' Z' : Manifold (k + 1)}

/-- The first seam of a gluing of `P ⊔ Q` lies in `P`, the second in `Q`. -/
structure IsPairGluing (g : Gluing (P.sum Q) Z) : Prop where
  fst_left : ∀ y, ∃ x, (g.fst y).1 = Sum.inl x
  snd_right : ∀ y, ∃ x, (g.snd y).1 = Sum.inr x

namespace IsPairGluing

variable {g : Gluing (P.sum Q) Z}

/-- The first piece is embedded in the glued manifold. -/
theorem inl_injective (hg : IsPairGluing g) {a b : P}
    (h : g.proj (Sum.inl a) = g.proj (Sum.inl b)) : a = b := by
  rcases (g.proj_eq_iff _ _).1 h with e | ⟨y, ⟨-, e⟩ | ⟨e, -⟩⟩
  · exact Sum.inl.inj e
  all_goals
    obtain ⟨x, hx⟩ := hg.snd_right y
    exact absurd (e.trans hx) Sum.inl_ne_inr

/-- The second piece is embedded in the glued manifold. -/
theorem inr_injective (hg : IsPairGluing g) {a b : Q}
    (h : g.proj (Sum.inr a) = g.proj (Sum.inr b)) : a = b := by
  rcases (g.proj_eq_iff _ _).1 h with e | ⟨y, ⟨e, -⟩ | ⟨-, e⟩⟩
  · exact Sum.inr.inj e
  all_goals
    obtain ⟨x, hx⟩ := hg.fst_left y
    exact absurd (e.trans hx) Sum.inr_ne_inl

/-- The first piece as a subspace of the glued manifold. -/
theorem isClosedEmbedding_inl (hg : IsPairGluing g) :
    IsClosedEmbedding fun p : P => g.proj (Sum.inl p) :=
  (g.proj.continuous.comp continuous_inl).isClosedEmbedding fun _ _ => hg.inl_injective

/-- The second piece as a subspace of the glued manifold. -/
theorem isClosedEmbedding_inr (hg : IsPairGluing g) :
    IsClosedEmbedding fun q : Q => g.proj (Sum.inr q) :=
  (g.proj.continuous.comp continuous_inr).isClosedEmbedding fun _ _ => hg.inr_injective

end IsPairGluing

/-- A homeomorphism that fixes the two seams descends to the glued manifold. -/
theorem exists_descend {X W : Manifold (k + 1)} (g : Gluing X W) (e : X ≃ₜ X)
    (hfst : ∀ y, e (g.fst y).1 = (g.fst y).1) (hsnd : ∀ y, e (g.snd y).1 = (g.snd y).1) :
    ∃ E : W ≃ₜ W, ∀ x, g.proj (e x) = E (g.proj x) := by
  have hq : IsQuotientMap g.proj :=
    g.proj.continuous.isClosedMap.isQuotientMap g.proj.continuous g.proj_surjective
  have hfac : ∀ f : X ≃ₜ X, (∀ y, f (g.fst y).1 = (g.fst y).1) →
      (∀ y, f (g.snd y).1 = (g.snd y).1) →
      Function.FactorsThrough (g.proj.comp ⟨f, f.continuous⟩) g.proj := by
    intro f h₁ h₂ x y h
    rcases (g.proj_eq_iff x y).1 h with rfl | ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    all_goals
      show g.proj (f _) = g.proj (f _)
      rw [h₁, h₂]
      exact h
  have hs₁ : ∀ y, e.symm (g.fst y).1 = (g.fst y).1 := fun y =>
    e.injective ((e.apply_symm_apply _).trans (hfst y).symm)
  have hs₂ : ∀ y, e.symm (g.snd y).1 = (g.snd y).1 := fun y =>
    e.injective ((e.apply_symm_apply _).trans (hsnd y).symm)
  let F := hq.lift (f := g.proj) _ (hfac e hfst hsnd)
  let G := hq.lift (f := g.proj) _ (hfac e.symm hs₁ hs₂)
  have hF : ∀ x, F (g.proj x) = g.proj (e x) := fun x =>
    ContinuousMap.congr_fun (hq.lift_comp (f := g.proj) (g := g.proj.comp ⟨e, e.continuous⟩)
      (h := hfac e hfst hsnd)) x
  have hG : ∀ x, G (g.proj x) = g.proj (e.symm x) := fun x =>
    ContinuousMap.congr_fun (hq.lift_comp (f := g.proj)
      (g := g.proj.comp ⟨e.symm, e.symm.continuous⟩) (h := hfac e.symm hs₁ hs₂)) x
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := fun w => ?_
    right_inv := fun w => ?_
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }, fun x => (hF x).symm⟩
  · obtain ⟨x, rfl⟩ := g.proj_surjective w
    rw [hF, hG, e.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := g.proj_surjective w
    rw [hG, hF, e.apply_symm_apply]

/-- A homeomorphism of glued manifolds that maps the pieces onto the pieces restricts to them. -/
theorem exists_restrict {g : Gluing (P.sum Q) Z} {g' : Gluing (P'.sum Q') Z'}
    (hg : IsPairGluing g) (hg' : IsPairGluing g') (E : Z ≃ₜ Z')
    (hl : E '' range (fun p : P => g.proj (Sum.inl p)) = range fun p : P' => g'.proj (Sum.inl p))
    (hr : E '' range (fun q : Q => g.proj (Sum.inr q)) =
      range fun q : Q' => g'.proj (Sum.inr q)) :
    ∃ (α : P ≃ₜ P') (β : Q ≃ₜ Q'), (∀ p, g'.proj (Sum.inl (α p)) = E (g.proj (Sum.inl p))) ∧
      ∀ q, g'.proj (Sum.inr (β q)) = E (g.proj (Sum.inr q)) := by
  refine ⟨hg.isClosedEmbedding_inl.isEmbedding.toHomeomorph.trans ((E.image _).trans
      ((Homeomorph.setCongr hl).trans hg'.isClosedEmbedding_inl.isEmbedding.toHomeomorph.symm)),
    hg.isClosedEmbedding_inr.isEmbedding.toHomeomorph.trans ((E.image _).trans
      ((Homeomorph.setCongr hr).trans hg'.isClosedEmbedding_inr.isEmbedding.toHomeomorph.symm)),
    fun p => ?_, fun q => ?_⟩
  · exact congrArg Subtype.val
      (hg'.isClosedEmbedding_inl.isEmbedding.toHomeomorph.apply_symm_apply _)
  · exact congrArg Subtype.val
      (hg'.isClosedEmbedding_inr.isEmbedding.toHomeomorph.apply_symm_apply _)

variable {N : ℕ} (S : SystemOfFields N)

/-- Gluing commutes with homeomorphisms of the pieces and of the glued manifold. -/
theorem glue_map_pair {g : Gluing (P.sum Q) Z} {g' : Gluing (P'.sum Q') Z'} (α : P ≃ₜ P')
    (β : Q ≃ₜ Q') (E : Z ≃ₜ Z') (hl : ∀ p, g'.proj (Sum.inl (α p)) = E (g.proj (Sum.inl p)))
    (hr : ∀ q, g'.proj (Sum.inr (β q)) = E (g.proj (Sum.inr q))) (x : S.Field P) (y : S.Field Q) :
    S.glue g' (S.sumEquiv P' Q' (S.map α x, S.map β y)) =
      (S.glue g (S.sumEquiv P Q (x, y))).map (S.map E) :=
  (congrArg (S.glue g') (S.map_sumEquiv α β x y).symm).trans
    (S.glue_map g g' (Manifold.sumMap α β) E (fun p => p.rec hl hr) _)

/-- A glued field determines the fields on the two pieces. -/
theorem glue_pair_injective {g : Gluing (P.sum Q) Z} {x x' : S.Field P} {y y' : S.Field Q}
    {w : S.Field Z} (h : S.glue g (S.sumEquiv P Q (x, y)) = some w)
    (h' : S.glue g (S.sumEquiv P Q (x', y')) = some w) : x = x' ∧ y = y' :=
  Prod.ext_iff.1 ((S.sumEquiv P Q).injective
    (S.glue_injective g _ _ (Option.isSome_iff_exists.2 ⟨w, h⟩) (h.trans h'.symm)))

/-- Gluing three pieces does not depend on the order. -/
theorem glue_assoc_pair {A B C D E W : Manifold (k + 1)} {g₁ : Gluing (A.sum B) D}
    {g₂ : Gluing (D.sum C) W} {g₃ : Gluing (B.sum C) E} {g₄ : Gluing (A.sum E) W}
    (hA : ∀ p, g₂.proj (Sum.inl (g₁.proj (Sum.inl p))) = g₄.proj (Sum.inl p))
    (hB : ∀ p, g₂.proj (Sum.inl (g₁.proj (Sum.inr p))) =
      g₄.proj (Sum.inr (g₃.proj (Sum.inl p))))
    (hC : ∀ p, g₂.proj (Sum.inr p) = g₄.proj (Sum.inr (g₃.proj (Sum.inr p))))
    {a : S.Field A} {b : S.Field B} {c : S.Field C} {d : S.Field D} {e : S.Field E}
    {w w' : S.Field W} (h₁ : S.glue g₁ (S.sumEquiv A B (a, b)) = some d)
    (h₂ : S.glue g₂ (S.sumEquiv D C (d, c)) = some w)
    (h₃ : S.glue g₃ (S.sumEquiv B C (b, c)) = some e)
    (h₄ : S.glue g₄ (S.sumEquiv A E (a, e)) = some w') : w = w' := by
  let π : (A.sum B).sum C ≃ₜ A.sum (B.sum C) := Homeomorph.sumAssoc A B C
  let h : GluingSequence ((A.sum B).sum C) W :=
    .glue (g₁.sumRight C) (.glue g₂ (.homeo (Homeomorph.refl W)))
  let h' : GluingSequence ((A.sum B).sum C) W :=
    (GluingSequence.homeo π).append (.glue (g₃.sumLeft A) (.glue g₄ (.homeo (Homeomorph.refl W))))
  have hw : S.glueAlong h (S.sumEquiv _ C (S.sumEquiv A B (a, b), c)) = some w := by
    show (S.glue (g₁.sumRight C) _).bind _ = _
    rw [S.glue_sumEquiv g₁ (Gluing.trivial C) (g₁.sumRight C) (fun _ => rfl) (fun _ => rfl),
      S.glue_trivial, h₁]
    show (S.glue g₂ _).bind _ = _
    rw [h₂]
    exact congrArg some (S.map_refl W w)
  have hw' : S.glueAlong h' (S.sumEquiv _ C (S.sumEquiv A B (a, b), c)) = some w' := by
    rw [S.glueAlong_append]
    show S.glueAlong _ (S.map π _) = _
    rw [show S.map π _ = _ from S.map_sumAssoc A B C a b c]
    show (S.glue (g₃.sumLeft A) _).bind _ = _
    rw [S.glue_sumLeft g₃ A, h₃]
    show (S.glue g₄ _).bind _ = _
    rw [h₄]
    exact congrArg some (S.map_refl W w')
  refine S.glue_assoc h h' (ContinuousMap.ext fun p => ?_) _ w w' hw hw'
  rw [GluingSequence.proj_append]
  rcases p with (p | p) | p
  · exact hA p
  · exact hB p
  · exact hC p

end FieldTheoryResults.BlobGluing

end
