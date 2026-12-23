import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFoldBlocks

/-!
# Arrows of pairs from folds

An object over two entries, arrows of two objects to or from its entries and an arrow between its
fold and that of an object over no entries give an arrow from the pair to the empty family or
back. These arrows are compatible with arrows of the data, with restriction and with maps of
families of categories.

## Main definitions and results

* `HigherCat.GammaFibred.Mor.capMor`, `HigherCat.GammaFibred.Mor.cupMor`
* `HigherCat.GammaFibred.Mor.comp_capMor`, `HigherCat.GammaFibred.Mor.resM_capMor`,
  `HigherCat.GammaFibred.Mor.map_capMor`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita

variable {P P' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)
  (hP' : HasSegalEquivalences P')

namespace Fam

variable {k : ℕ} {n m : SimplexCategoryᵒᵖ}

/-- The entries of a restriction are the restrictions of the entries. -/
theorem entry_res (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n)) (a : Fin k) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (entry z a) =
      entry ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) a := by
  have e : hom₂ (SegalGamma.segalMorphism k a) (𝟙 n) ≫ hom₂ (𝟙 _) θ =
      hom₂ (𝟙 _) θ ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 m) :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)
  exact congrArg (fun F : P.obj ((k : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), m) =>
    F.toFunctor.obj z) ((P.map_comp _ _).symm.trans ((congrArg P.map e).trans (P.map_comp _ _)))

/-- The entries of an image are the images of the entries. -/
theorem map_entry (η : P ⟶ P') (z : P.obj ((k : SegalGamma), n)) (a : Fin k) :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (entry z a) =
      entry ((η.app ((k : SegalGamma), n)).toFunctor.obj z) a :=
  congrArg (fun F : P.obj ((k : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), n) =>
    F.toFunctor.obj z) (η.naturality (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n)))

include hP in
/-- Objects over no entries have at most one arrow between them. -/
theorem hom_zero_ext {z z' : P.obj (((0 : ℕ) : SegalGamma), n)} (v v' : z ⟶ z') : v = v' := by
  have := hP 0 n
  exact (Functor.pi' fun a : Fin 0 =>
    (P.map (hom₂ (SegalGamma.segalMorphism 0 a) (𝟙 n))).toFunctor).map_injective
      (funext fun a => a.elim0)

end Fam

namespace Mor

open Fam

section Congr

variable {k l : ℕ} {n : SimplexCategoryᵒᵖ}

/-- Equal arrows with equal ends have equal arrows of totals. -/
theorem ofArrow_congr {z z' w w' : P.obj ((k : SegalGamma), n)} (hz : z = z') (hw : w = w')
    {v : z ⟶ w} {v' : z' ⟶ w'} (h : HEq v v') : ofArrow hP v = ofArrow hP v' := by
  subst hz hw h
  rfl

/-- Equal arrows between folds with equal ends have equal arrows of totals. -/
theorem ofFold_congr {z z' : P.obj ((k : SegalGamma), n)} {w w' : P.obj ((l : SegalGamma), n)}
    (hz : z = z') (hw : w = w') {v : fold z ⟶ fold w} {v' : fold z' ⟶ fold w'} (h : HEq v v') :
    ofFold hP v = ofFold hP v' := by
  subst hz hw h
  rfl

/-- The arrow of an arrow between objects over no entries is an identity. -/
theorem ofArrow_zero {z z' : P.obj (((0 : ℕ) : SegalGamma), n)} (v : z ⟶ z') :
    ofArrow hP v = one (Fam.ofPoint z) := by
  have e : Fam.ofPoint z' = Fam.ofPoint z := Fam.ext' rfl fun a => a.elim0
  refine ext_of_totalHom (f := ofArrow hP v) (g := one (Fam.ofPoint z)) rfl e ?_
  change ofArrowHom hP v ≫ totalHom hP (isFull_eqToHom hP e) =
    totalHom hP (isFull_eqToHom hP rfl) ≫ 𝟙 _
  refine vert_injective (hom_ext_of_isCocart (isCocart_ofPointArr_toTotal hP z) ?_ ?_)
  · simp only [vert_comp, Grothendieck.comp_base, vert_totalHom, vert_base, onTotal_base]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp only [vert_comp, vert_id, vert_totalHom, Category.assoc]
    rw [reassoc_of% ofPointArr_ofArrow hP v, toTotal_onTotal, Category.comp_id, toTotal_onTotal,
      eqToHom_refl, Category.id_comp, ← Category.assoc (ofPointArr hP z'),
      ← Category.assoc (vert v)]
    refine congrArg (· ≫ _) (hom_ext_entries hP ?_ fun a => a.elim0)
    exact (comp_base_snd (congrArg Prod.snd (vert_base v))
      (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z'))
        (eqToHom_base_snd hP e))).trans (congrArg Prod.snd (ofPointArr_base hP z)).symm

/-- Composites of equal arrows are equal. -/
theorem comp_congr {f f' g g' : Mor hP n} (hf : f = f') (hg : g = g') (h : f.tgt = g.src)
    (h' : f'.tgt = g'.src) : comp f g h = comp f' g' h' := by
  subst hf hg
  rfl

/-- Composition is associative. -/
theorem comp_assoc (f g a : Mor hP n) (h : f.tgt = g.src) (h' : g.tgt = a.src) :
    comp (comp f g h) a h' = comp f (comp g a h') h := by
  simp [comp]

/-- An identity after an arrow can be left out. -/
theorem comp_one_right {f : Mor hP n} {x : Fam P n} (h : f.tgt = x) : comp f (one x) h = f := by
  subst h
  simp [comp, one]

end Congr

variable {N M : ℕ} {x₁ x₂ x₁' x₂' : P.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
  {z z' : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)}
  {w w' : P.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}

/-- The arrow of a pair into the empty family. -/
noncomputable def capMor (u₁ : x₁ ⟶ entry z 0) (u₂ : x₂ ⟶ entry z 1) (v : fold z ⟶ fold w) :
    Mor hP (op ⦋N⦌) :=
  comp (tenM (ofArrow hP u₁) (ofArrow hP u₂)) (ofFold hP v) (ofPoint_two z).symm

/-- The arrow of the empty family into a pair. -/
noncomputable def cupMor (v : fold w ⟶ fold z) (u₁ : entry z 0 ⟶ x₁) (u₂ : entry z 1 ⟶ x₂) :
    Mor hP (op ⦋N⦌) :=
  comp (ofFold hP v) (tenM (ofArrow hP u₁) (ofArrow hP u₂)) (ofPoint_two z)

/-- Arrows of the data carry one arrow into the empty family to another. -/
theorem comp_capMor {u₁ : x₁ ⟶ entry z 0} {u₂ : x₂ ⟶ entry z 1} {v : fold z ⟶ fold w}
    {u₁' : x₁' ⟶ entry z' 0} {u₂' : x₂' ⟶ entry z' 1} {v' : fold z' ⟶ fold w'}
    (t₁ : x₁' ⟶ x₁) (t₂ : x₂' ⟶ x₂) (s : z' ⟶ z) (o : w' ⟶ w)
    (h₁ : t₁ ≫ u₁ = u₁' ≫ (P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor.map s)
    (h₂ : t₂ ≫ u₂ = u₂' ≫ (P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map s)
    (h : (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map s ≫ v =
      v' ≫ (P.map (hom₂ (SegalGamma.foldMorphism 0) (𝟙 _))).toFunctor.map o)
    (e : (tenM (ofArrow hP t₁) (ofArrow hP t₂)).tgt = (capMor hP u₁ u₂ v).src) :
    comp (tenM (ofArrow hP t₁) (ofArrow hP t₂)) (capMor hP u₁ u₂ v) e =
      capMor hP u₁' u₂' v' := by
  have h₁₂ : (tenM (ofArrow hP u₁') (ofArrow hP u₂')).tgt = (ofArrow hP s).src :=
    (ofPoint_two z').symm
  have es : comp (tenM (ofArrow hP t₁) (ofArrow hP t₂)) (tenM (ofArrow hP u₁) (ofArrow hP u₂))
      rfl = comp (tenM (ofArrow hP u₁') (ofArrow hP u₂')) (ofArrow hP s) h₁₂ := by
    rw [← Mor.tenM_comp _ _ _ _ rfl rfl, ← ofArrow_comp, ← ofArrow_comp, h₁, h₂, ofArrow_comp,
      ofArrow_comp]
    exact (Mor.tenM_comp _ _ _ _ rfl rfl).trans (comp_congr hP rfl (ofArrow_two hP s).symm _ _)
  have ev : comp (ofArrow hP s) (ofFold hP v) rfl = ofFold hP v' := by
    rw [← comp_congr hP (ofFold_ofArrow hP s) rfl rfl rfl, ← ofFold_comp, h, ofFold_comp,
      comp_congr hP rfl ((ofFold_ofArrow hP o).trans (ofArrow_zero hP o)) rfl rfl]
    exact comp_one_right hP _
  refine (comp_assoc hP _ _ _ rfl (ofPoint_two z).symm).symm.trans ?_
  refine (comp_congr hP es rfl _ rfl).trans ?_
  refine (comp_assoc hP _ _ _ h₁₂ rfl).trans ?_
  exact comp_congr hP rfl ev _ _

section Restriction

variable {y₁ y₂ : P.obj (((1 : ℕ) : SegalGamma), op ⦋M⦌)}
  {r : P.obj (((2 : ℕ) : SegalGamma), op ⦋M⦌)} {r₀ : P.obj (((0 : ℕ) : SegalGamma), op ⦋M⦌)}

/-- The restriction of an arrow into the empty family. -/
theorem resM_capMor (θ : op ⦋N⦌ ⟶ op ⦋M⦌) (u₁ : x₁ ⟶ entry z 0) (u₂ : x₂ ⟶ entry z 1)
    (v : fold z ⟶ fold w) (u₁' : y₁ ⟶ entry r 0) (u₂' : y₂ ⟶ entry r 1) (v' : fold r ⟶ fold r₀)
    (hx₁ : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj x₁ = y₁)
    (hx₂ : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj x₂ = y₂)
    (hz : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z = r)
    (hw : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj w = r₀)
    (h₁ : HEq ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map u₁) u₁')
    (h₂ : HEq ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map u₂) u₂')
    (h : HEq ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map v) v') :
    resM θ (capMor hP u₁ u₂ v) = capMor hP u₁' u₂' v' := by
  refine (resM_comp θ _ _ _).trans (comp_congr hP ?_ ?_ _ (ofPoint_two r).symm)
  · exact ((squareData hP).resM_tenM θ.unop (ofArrow hP u₁) (ofArrow hP u₂)).trans (congrArg₂ tenM
      ((resM_ofArrow hP θ u₁).trans (ofArrow_congr hP hx₁
        ((entry_res θ z 0).trans (congrArg (fun t => entry t 0) hz)) h₁))
      ((resM_ofArrow hP θ u₂).trans (ofArrow_congr hP hx₂
        ((entry_res θ z 1).trans (congrArg (fun t => entry t 1) hz)) h₂)))
  · refine (resM_ofFold hP θ v).trans (ofFold_congr hP hz hw (HEq.trans ?_ h))
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end Restriction

/-- The image of an arrow into the empty family. -/
theorem map_capMor (η : P ⟶ P') (u₁ : x₁ ⟶ entry z 0) (u₂ : x₂ ⟶ entry z 1)
    (v : fold z ⟶ fold w) {y₁ y₂ : P'.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {r : P'.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} {r₀ : P'.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}
    (u₁' : y₁ ⟶ entry r 0) (u₂' : y₂ ⟶ entry r 1) (v' : fold r ⟶ fold r₀)
    (hx₁ : (η.app _).toFunctor.obj x₁ = y₁) (hx₂ : (η.app _).toFunctor.obj x₂ = y₂)
    (hz : (η.app _).toFunctor.obj z = r) (hw : (η.app _).toFunctor.obj w = r₀)
    (h₁ : HEq ((η.app _).toFunctor.map u₁) u₁') (h₂ : HEq ((η.app _).toFunctor.map u₂) u₂')
    (h : HEq ((η.app _).toFunctor.map v) v') :
    (squareDataHom hP hP' η).mor (n := N) (capMor hP u₁ u₂ v) = capMor hP' u₁' u₂' v' := by
  let F := squareDataHom hP hP' η
  refine (F.mor_comp (n := N) (tenM (ofArrow hP u₁) (ofArrow hP u₂)) (ofFold hP v)
    (ofPoint_two z).symm).trans (comp_congr hP' ?_ ?_
      ((F.tgt_mor (n := N) (tenM (ofArrow hP u₁) (ofArrow hP u₂))).trans (
        (congrArg (F.ob (n := N)) (ofPoint_two z).symm).trans
        (F.src_mor (n := N) (ofFold hP v)).symm)) (ofPoint_two r).symm)
  · exact (F.mor_tenM (n := N) (ofArrow hP u₁) (ofArrow hP u₂)).trans (congrArg₂ tenM
      ((map_ofArrow hP' η u₁).trans (ofArrow_congr hP' hx₁
        ((map_entry η z 0).trans (congrArg (fun t => entry t 0) hz)) h₁))
      ((map_ofArrow hP' η u₂).trans (ofArrow_congr hP' hx₂
        ((map_entry η z 1).trans (congrArg (fun t => entry t 1) hz)) h₂)))
  · refine (map_ofFold hP hP' η v).trans (ofFold_congr hP' hz hw (HEq.trans ?_ h))
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end Mor

end HigherCat.GammaFibred
