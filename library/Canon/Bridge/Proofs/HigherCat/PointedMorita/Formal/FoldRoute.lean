import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairFold

/-!
# Two routes from a fold to the entries

An object over `(⟨k + l⟩, n)` has a route from its fold to its entries through the folds of its
two blocks. Along arrows of the blocks the route followed by the identifications of the folds of
the targets is the identification of the fold followed by the two arrows, so a route to one side
can be completed by any arrows of the entries of the other.

## Main results

* `HigherCat.GammaFibred.Mor.resM_foldIso`, `HigherCat.GammaFibred.Mor.foldIso_one`
* `HigherCat.GammaFibred.Mor.comp_foldIso_blocks`, with `comp_foldIso_blocks_right` and
  `comp_foldIso_blocks_left`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred.Mor

open Fam

section General

variable {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) {k l : ℕ} {n m : SimplexCategoryᵒᵖ}

/-- Identifications between folds of equal objects give equal arrows of totals. -/
theorem ofFold_eqToHom_congr {z z' : P.obj ((k : SegalGamma), n)}
    {w w' : P.obj ((l : SegalGamma), n)} (hz : z = z') (hw : w = w') (h : fold z = fold w)
    (h' : fold z' = fold w') : ofFold hP (eqToHom h) = ofFold hP (eqToHom h') := by
  subst hz hw
  rfl

/-- Restriction of the identification of a fold with the entries. -/
theorem resM_foldIso (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n)) :
    resM θ (foldIso hP z) = foldIso hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) := by
  rw [foldIso, resM_ofFold, eqToHom_map, eqToHom_trans, eqToHom_trans]
  exact ofFold_eqToHom_congr hP (fold_res θ z) rfl _ _

/-- The identification of one entry with its fold is the identity. -/
theorem foldIso_one (e : P.obj (((1 : ℕ) : SegalGamma), n)) :
    foldIso hP e = one (ofPoint e) :=
  (ofFold_eqToHom_congr hP (fold_one e) rfl _ rfl).trans
    ((congrArg (ofFold hP) (eqToHom_refl _ _)).trans (ofFold_id hP e))

/-- The identification of the merged blocks, followed by those of the blocks, is that of all the
entries. -/
theorem comp_foldIso_merged (z : P.obj (((k + l : ℕ) : SegalGamma), n))
    (h : (foldIso hP (merged z)).tgt =
      (tenM (foldIso hP (leftBlock z)) (foldIso hP (rightBlock z))).src) :
    comp (foldIso hP (merged z)) (tenM (foldIso hP (leftBlock z)) (foldIso hP (rightBlock z))) h =
      foldIso hP z := by
  revert h
  rw [tenM_foldIso]
  intro h
  rw [← ofFold_comp, eqToHom_trans]
  exact ofFold_eqToHom_congr hP (fold_merged z) rfl _ _

/-- An identity before an arrow can be left out. -/
theorem comp_one_left (f : Mor hP n) (x : Fam P n) (h : (one (hP := hP) x).tgt = f.src) :
    comp (one x) f h = f := by
  obtain ⟨X, Y, f⟩ := f
  obtain rfl : x = X := h
  exact (comp_mk _ _ rfl).trans (congrArg (mk x Y) (Category.id_comp f))

/-- The arrows of totals of an isomorphism and its inverse cancel. -/
theorem comp_ofArrow_inv {z z' : P.obj ((k : SegalGamma), n)} (v : z ⟶ z') [IsIso v] :
    comp (ofArrow hP v) (ofArrow hP (inv v)) rfl = one (ofPoint z) := by
  rw [← ofArrow_comp, IsIso.hom_inv_id, ofArrow_id]

variable {z : P.obj (((k + l : ℕ) : SegalGamma), n)} {Q : P.obj ((k : SegalGamma), n)}
  {Q' : P.obj ((l : SegalGamma), n)} (v : leftBlock z ⟶ Q) (w : rightBlock z ⟶ Q')

/-- The route through the folds of the blocks. -/
noncomputable abbrev blockRoute : Mor hP n :=
  comp (foldIso hP (merged z))
    (tenM (ofArrow hP ((P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 _))).toFunctor.map v))
      (ofArrow hP ((P.map (hom₂ (SegalGamma.foldMorphism l) (𝟙 _))).toFunctor.map w)))
    (ofPoint_merged z)

/-- Two commuting squares side by side, after an arrow. -/
theorem comp_tenM_square {g f a b qa qb fl fr A B : Mor hP n} (hg : g.tgt = (tenM a b).src)
    (ha : a.tgt = qa.src) (hb : b.tgt = qb.src) (hA : fl.tgt = A.src) (hB : fr.tgt = B.src)
    (ea : comp a qa ha = comp fl A hA) (eb : comp b qb hb = comp fr B hB)
    (hf : g.tgt = (tenM fl fr).src) (ef : comp g (tenM fl fr) hf = f)
    (h : (comp g (tenM a b) hg).tgt = (tenM qa qb).src) (h' : f.tgt = (tenM A B).src) :
    comp (comp g (tenM a b) hg) (tenM qa qb) h = comp f (tenM A B) h' := by
  subst ef
  refine (comp_assoc hP g (tenM a b) (tenM qa qb) hg (congrArg₂ Fam.append ha hb)).trans ?_
  refine Eq.trans ?_ (comp_assoc hP g (tenM fl fr) (tenM A B) hf
    (congrArg₂ Fam.append hA hB)).symm
  exact comp_congr hP rfl (((tenM_comp a qa b qb ha hb).symm.trans
    (congrArg₂ tenM ea eb)).trans (tenM_comp fl A fr B hA hB)) _ _

/-- The route, followed by the identifications of the folds of the targets, is the identification
of all entries followed by the arrows. -/
theorem comp_foldIso_blocks (h : (blockRoute hP v w).tgt =
      (tenM (foldIso hP Q) (foldIso hP Q')).src)
    (h' : (foldIso hP z).tgt = (tenM (ofArrow hP v) (ofArrow hP w)).src) :
    comp (blockRoute hP v w) (tenM (foldIso hP Q) (foldIso hP Q')) h =
      comp (foldIso hP z) (tenM (ofArrow hP v) (ofArrow hP w)) h' :=
  comp_tenM_square hP _ _ _ _ _ (foldIso_comp_ofArrow hP v).symm (foldIso_comp_ofArrow hP w).symm
    (ofPoint_merged z) (comp_foldIso_merged hP z _) h h'

/-- Two squares completed on the second side by the inverse of its arrow. -/
theorem comp_tenM_complete_right {M qa qb f A B i : Mor hP n} (hq : M.tgt = (tenM qa qb).src)
    (hf : f.tgt = (tenM A B).src) (e : comp M (tenM qa qb) hq = comp f (tenM A B) hf)
    (hBi : B.tgt = i.src) (ei : comp B i hBi = one B.src)
    (ha : qa.tgt = A.tgt) {B' : Mor hP n} (h₁ : i.tgt = B'.src) (hB' : B'.src = B.src)
    (h₂ : qb.tgt = (comp i B' h₁).src)
    (h : M.tgt = (tenM qa (comp qb (comp i B' h₁) h₂)).src)
    (h' : f.tgt = (tenM A B').src) :
    comp M (tenM qa (comp qb (comp i B' h₁) h₂)) h = comp f (tenM A B') h' := by
  have e₁ : tenM qa (comp qb (comp i B' h₁) h₂) =
      comp (tenM qa qb) (tenM (one A.tgt) (comp i B' h₁)) (congrArg₂ Fam.append ha h₂) :=
    (congrArg₂ tenM (comp_one_right hP (f := qa) ha).symm rfl).trans (tenM_comp _ _ _ _ _ _)
  refine (comp_congr hP rfl e₁ h (by rw [← e₁]; exact h)).trans ?_
  refine (comp_assoc hP M (tenM qa qb) _ hq _).symm.trans ?_
  have h₃ : (tenM A B).tgt = (tenM (one A.tgt) (comp i B' h₁)).src :=
    congrArg₂ Fam.append rfl hBi
  refine (comp_congr hP e rfl _ _).trans ((comp_assoc hP f (tenM A B) _ hf h₃).trans ?_)
  refine comp_congr hP rfl ((tenM_comp A (one A.tgt) B (comp i B' h₁) rfl hBi).symm.trans ?_) _ _
  refine congrArg₂ tenM (comp_one_right hP (f := A) rfl) ?_
  refine (comp_assoc hP B i B' hBi h₁).symm.trans ((comp_congr hP ei rfl _ hB'.symm).trans ?_)
  exact comp_one_left hP B' B.src hB'.symm

/-- Two squares completed on the first side by the inverse of its arrow. -/
theorem comp_tenM_complete_left {M qa qb f A B i : Mor hP n} (hq : M.tgt = (tenM qa qb).src)
    (hf : f.tgt = (tenM A B).src) (e : comp M (tenM qa qb) hq = comp f (tenM A B) hf)
    (hAi : A.tgt = i.src) (ei : comp A i hAi = one A.src)
    (hb : qb.tgt = B.tgt) {A' : Mor hP n} (h₁ : i.tgt = A'.src) (hA' : A'.src = A.src)
    (h₂ : qa.tgt = (comp i A' h₁).src)
    (h : M.tgt = (tenM (comp qa (comp i A' h₁) h₂) qb).src)
    (h' : f.tgt = (tenM A' B).src) :
    comp M (tenM (comp qa (comp i A' h₁) h₂) qb) h = comp f (tenM A' B) h' := by
  have e₁ : tenM (comp qa (comp i A' h₁) h₂) qb =
      comp (tenM qa qb) (tenM (comp i A' h₁) (one B.tgt)) (congrArg₂ Fam.append h₂ hb) :=
    (congrArg₂ tenM rfl (comp_one_right hP (f := qb) hb).symm).trans (tenM_comp _ _ _ _ _ _)
  refine (comp_congr hP rfl e₁ h (by rw [← e₁]; exact h)).trans ?_
  refine (comp_assoc hP M (tenM qa qb) _ hq _).symm.trans ?_
  have h₃ : (tenM A B).tgt = (tenM (comp i A' h₁) (one B.tgt)).src :=
    congrArg₂ Fam.append hAi rfl
  refine (comp_congr hP e rfl _ _).trans ((comp_assoc hP f (tenM A B) _ hf h₃).trans ?_)
  refine comp_congr hP rfl ((tenM_comp A (comp i A' h₁) B (one B.tgt) hAi rfl).symm.trans ?_) _ _
  refine congrArg₂ tenM ?_ (comp_one_right hP (f := B) rfl)
  refine (comp_assoc hP A i A' hAi h₁).symm.trans ((comp_congr hP ei rfl _ hA'.symm).trans ?_)
  exact comp_one_left hP A' A.src hA'.symm

/-- The route completed on the second block. -/
theorem comp_foldIso_blocks_right [IsIso w] (B : Mor hP n)
    (hB : B.src = ofPoint (rightBlock z)) (h₁ : (ofArrow hP (inv w)).tgt = B.src)
    (h₂ : (foldIso hP Q').tgt = (comp (ofArrow hP (inv w)) B h₁).src)
    (h : (blockRoute hP v w).tgt =
      (tenM (foldIso hP Q) (comp (foldIso hP Q') (comp (ofArrow hP (inv w)) B h₁) h₂)).src)
    (h' : (foldIso hP z).tgt = (tenM (ofArrow hP v) B).src) :
    comp (blockRoute hP v w)
        (tenM (foldIso hP Q) (comp (foldIso hP Q') (comp (ofArrow hP (inv w)) B h₁) h₂)) h =
      comp (foldIso hP z) (tenM (ofArrow hP v) B) h' :=
  comp_tenM_complete_right hP (congrArg₂ Fam.append rfl rfl)
    (ofPoint_append z) (comp_foldIso_blocks hP v w _ _) rfl (comp_ofArrow_inv hP w) rfl h₁ hB h₂
    h h'

/-- The route completed on the first block. -/
theorem comp_foldIso_blocks_left [IsIso v] (A : Mor hP n)
    (hA : A.src = ofPoint (leftBlock z)) (h₁ : (ofArrow hP (inv v)).tgt = A.src)
    (h₂ : (foldIso hP Q).tgt = (comp (ofArrow hP (inv v)) A h₁).src)
    (h : (blockRoute hP v w).tgt =
      (tenM (comp (foldIso hP Q) (comp (ofArrow hP (inv v)) A h₁) h₂) (foldIso hP Q')).src)
    (h' : (foldIso hP z).tgt = (tenM A (ofArrow hP w)).src) :
    comp (blockRoute hP v w)
        (tenM (comp (foldIso hP Q) (comp (ofArrow hP (inv v)) A h₁) h₂) (foldIso hP Q')) h =
      comp (foldIso hP z) (tenM A (ofArrow hP w)) h' :=
  comp_tenM_complete_left hP (congrArg₂ Fam.append rfl rfl)
    (ofPoint_append z) (comp_foldIso_blocks hP v w _ _) rfl (comp_ofArrow_inv hP v) rfl h₁ hA h₂
    h h'

end General

end HigherCat.GammaFibred.Mor
