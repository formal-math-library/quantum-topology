import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairFold
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SnakeMiddle

/-!
# Snakes of arrows of pairs from folds

Two faces over the two ways of merging three entries, one an isomorphism beside an arrow out of
no entries and one an arrow into no entries beside an isomorphism, whose composite between the
folds is invertible, leave an invertible arrow in the middle of a snake of the arrows of pairs.

## Main definitions and results

* `HigherCat.GammaFibred.Mor.foldPairing`
* `HigherCat.GammaFibred.Mor.exists_isIso_middle`, `HigherCat.GammaFibred.Mor.exists_isIso_middle'`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita

variable {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)

namespace Mor

open Fam

variable {N k l : ℕ}

/-- An arrow between folds is carried along the isomorphisms of the entries with the folds. -/
theorem ofArrow_comp_foldIso {z : P.obj ((k : SegalGamma), op ⦋N⦌)}
    {w : P.obj ((l : SegalGamma), op ⦋N⦌)} (v : fold z ⟶ fold w) :
    comp (ofArrow hP v) (foldIso hP w) rfl = comp (foldIso hP z) (ofFold hP v) rfl := by
  have e : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  have h : (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 (op ⦋N⦌)))).toFunctor.map v =
      eqToHom (fold_one (fold z)) ≫ v ≫ eqToHom (fold_one (fold w)).symm :=
    Functor.congr_hom (F := (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 (op ⦋N⦌)))).toFunctor)
      (G := 𝟭 _) ((congrArg (fun t => (P.map (hom₂ t (𝟙 (op ⦋N⦌)))).toFunctor) e).trans
        (congrArg Cat.Hom.toFunctor (P.map_id _))) v
  refine Eq.trans ?_ (ofFold_comp hP (eqToHom (fold_one (fold z))) v)
  refine (comp_congr hP (ofFold_ofArrow hP v).symm rfl _ rfl).trans ?_
  refine (ofFold_comp hP _ _).symm.trans (congrArg (ofFold hP) ?_)
  rw [h]
  simp

/-- The same on the other side. -/
theorem foldIsoInv_comp_ofArrow {z : P.obj ((k : SegalGamma), op ⦋N⦌)}
    {w : P.obj ((l : SegalGamma), op ⦋N⦌)} (v : fold z ⟶ fold w) :
    comp (foldIsoInv hP z) (ofArrow hP v) rfl = comp (ofFold hP v) (foldIsoInv hP w) rfl := by
  have e : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  have h : (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 (op ⦋N⦌)))).toFunctor.map v =
      eqToHom (fold_one (fold z)) ≫ v ≫ eqToHom (fold_one (fold w)).symm :=
    Functor.congr_hom (F := (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 (op ⦋N⦌)))).toFunctor)
      (G := 𝟭 _) ((congrArg (fun t => (P.map (hom₂ t (𝟙 (op ⦋N⦌)))).toFunctor) e).trans
        (congrArg Cat.Hom.toFunctor (P.map_id _))) v
  refine Eq.trans ?_ (ofFold_comp hP v (eqToHom (fold_one (fold w)).symm))
  refine (comp_congr hP rfl (ofFold_ofArrow hP v).symm _ rfl).trans ?_
  refine (ofFold_comp hP _ _).symm.trans (congrArg (ofFold hP) ?_)
  rw [h]
  simp

/-- The identification of the fold with the fold of the merged blocks is the tensor product of
the inverses of the isomorphisms of the blocks with their folds. -/
theorem tenM_foldIsoInv (z : P.obj (((k + l : ℕ) : SegalGamma), op ⦋N⦌)) :
    tenM (foldIsoInv hP (leftBlock z)) (foldIsoInv hP (rightBlock z)) =
      ofFold hP (eqToHom (fold_merged z).symm) := by
  let C := squareData hP
  let F := tenM (foldIsoInv hP (leftBlock z)) (foldIsoInv hP (rightBlock z))
  have h₂ : F.tgt = (ofFold hP (eqToHom (fold_merged z))).src := (ofPoint_merged z).symm
  have e₁ : comp F (ofFold hP (eqToHom (fold_merged z))) h₂ = one (ofPoint z) := by
    refine (comp_congr hP rfl (tenM_foldIso hP z).symm h₂ rfl).trans ?_
    refine (Mor.tenM_comp _ _ _ _ rfl rfl).symm.trans ?_
    rw [(comp_foldIso hP (leftBlock z)).2, (comp_foldIso hP (rightBlock z)).2]
    exact (C.tenM_one (n := N) _ _).trans (congrArg one (ofPoint_append z).symm)
  have e₂ : comp (ofFold hP (eqToHom (fold_merged z))) (ofFold hP (eqToHom (fold_merged z).symm))
      rfl = one (ofPoint (merged z)) := by
    rw [← ofFold_comp, eqToHom_trans, eqToHom_refl, ofFold_id]
  calc F = comp F (one (ofPoint (merged z))) h₂ := (comp_one_right hP _).symm
    _ = comp F (comp (ofFold hP (eqToHom (fold_merged z)))
          (ofFold hP (eqToHom (fold_merged z).symm)) rfl) h₂ := comp_congr hP rfl e₂.symm _ _
    _ = comp (comp F (ofFold hP (eqToHom (fold_merged z))) h₂)
          (ofFold hP (eqToHom (fold_merged z).symm)) rfl := (comp_assoc hP _ _ _ _ _).symm
    _ = comp (one (ofPoint z)) (ofFold hP (eqToHom (fold_merged z).symm)) rfl :=
          comp_congr hP e₁ rfl _ _
    _ = _ := C.one_comp (n := N) (ofFold hP (eqToHom (fold_merged z).symm))

/-- The arrow of totals of an invertible arrow is invertible among the squares. -/
theorem isIso_squareData_ofArrow {z z' : P.obj ((k : SegalGamma), op ⦋N⦌)} (v : z ⟶ z')
    [IsIso v] : (squareData hP).IsIso (n := N) (ofArrow hP v) :=
  (isIso_squareData_iff hP _).2 (isIso_ofArrow hP v)

/-- The arrow of totals of an invertible arrow between folds is invertible among the squares. -/
theorem isIso_squareData_ofFold {z : P.obj ((k : SegalGamma), op ⦋N⦌)}
    {w : P.obj ((l : SegalGamma), op ⦋N⦌)} (v : fold z ⟶ fold w) [IsIso v] :
    (squareData hP).IsIso (n := N) (ofFold hP v) :=
  (isIso_squareData_iff hP _).2 (isIso_ofFold hP v)

variable {x₁ x₂ : P.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
  {z₁ z₂ : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)}
  {o₁ o₂ : P.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}

/-- The pairing of an arrow into no entries and one out of no entries. -/
noncomputable def foldPairing (u₁ : x₁ ⟶ entry z₁ 0) (u₂ : x₂ ⟶ entry z₁ 1)
    (capE : fold z₁ ⟶ fold o₁) (cupE : fold o₂ ⟶ fold z₂) (w₁ : entry z₂ 0 ⟶ x₂)
    (w₂ : entry z₂ 1 ⟶ x₁) : SquareData.Pairing (squareData hP) N where
  X := ofPoint x₁
  Y := ofPoint x₂
  S := capMor hP u₁ u₂ capE
  T := cupMor hP cupE w₁ w₂
  src_S := rfl
  tgt_S := Fam.ext' rfl fun a => a.elim0
  src_T := Fam.ext' rfl fun a => a.elim0
  tgt_T := rfl

variable (z : P.obj (((1 + 2 : ℕ) : SegalGamma), op ⦋N⦌))
  {y₁ y₂ : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)}

/-- The entries of the two blocks of three entries. -/
theorem entry_blocks :
    leftBlock (k := 1) (l := 2) z = entry (leftBlock (k := 2) (l := 1) z) 0 ∧
      entry (rightBlock (k := 1) (l := 2) z) 0 = entry (leftBlock (k := 2) (l := 1) z) 1 ∧
      entry (rightBlock (k := 1) (l := 2) z) 1 = rightBlock (k := 2) (l := 1) z :=
  ⟨((map_obj_comp (show SegalGamma.collapseLeft 2 1 ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.collapseLeft 1 2 from SegalGamma.hom_ext (by decide)) z)).symm,
    map_obj_comm (SegalGamma.hom_ext (by decide)) z,
    map_obj_comp (show SegalGamma.collapseRight 1 2 ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.collapseRight 2 1 from SegalGamma.hom_ext (by decide)) z⟩

variable (u₁ : x₁ ⟶ entry z₁ 0) (u₂ : x₂ ⟶ entry z₁ 1) (capE : fold z₁ ⟶ fold o₁)
  (cupE : fold o₂ ⟶ fold z₂) (w₁ : entry z₂ 0 ⟶ x₂) (w₂ : entry z₂ 1 ⟶ x₁)
  [IsIso u₁] [IsIso u₂] [IsIso w₁] [IsIso w₂]

/-- **Two faces over the two merges of three entries leave an invertible middle** of the first
snake. -/
theorem exists_isIso_middle (e₁ : y₁ ⟶ merged (k := 1) (l := 2) z)
    (e₂ : merged (k := 2) (l := 1) z ⟶ y₂)
    (hlong : IsIso ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₁ ≫
      eqToHom ((fold_merged (k := 1) (l := 2) z).trans (fold_merged (k := 2) (l := 1) z).symm) ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂))
    (h₀ : IsIso ((P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor.map e₁))
    (h₁ : IsIso ((P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map e₂))
    (g : rightBlock (k := 1) (l := 2) z ⟶ z₂) [IsIso g] (a : entry y₁ 1 ⟶ fold o₂) [IsIso a]
    (sq₁ : (P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map e₁ ≫
      eqToHom (entry_merged_one (k := 1) (l := 2) z) ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g = a ≫ cupE)
    (g' : leftBlock (k := 2) (l := 1) z ⟶ z₁) [IsIso g'] (a' : fold o₁ ⟶ entry y₂ 0) [IsIso a']
    (sq₂ : eqToHom (entry_merged_zero (k := 2) (l := 1) z).symm ≫
        (P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor.map e₂ =
      (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g' ≫ capE ≫ a') :
    ∃ b, (squareData hP).IsIso (n := N) b ∧ (squareData hP).src b = ofPoint x₂ ∧
      (squareData hP).tgt b = ofPoint x₂ ∧
      let D := foldPairing hP u₁ u₂ capE cupE w₁ w₂
      ∀ g g', (squareData hP).IsIso ((squareData hP).comp ((squareData hP).comp
        ((squareData hP).tenM ((squareData hP).one D.X) D.T)
        ((squareData hP).tenM ((squareData hP).one D.X)
          ((squareData hP).tenM b ((squareData hP).one D.X))) g)
        ((squareData hP).tenM D.S ((squareData hP).one D.X)) g') := by
  let C := squareData hP
  let D := foldPairing hP u₁ u₂ capE cupE w₁ w₂
  let F := fun (a : Fin 2) {r r' : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} (v : r ⟶ r') =>
    (P.map (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 _))).toFunctor.map v
  -- the factors of the first face
  let l : Mor hP (op ⦋N⦌) :=
    comp (ofArrow hP (F 0 e₁ ≫ eqToHom (entry_merged_zero (k := 1) (l := 2) z)))
      (foldIso hP (leftBlock (k := 1) (l := 2) z)) rfl
  let m : Mor hP (op ⦋N⦌) := comp (ofArrow hP a) (foldIso hP o₂) rfl
  let q' : Mor hP (op ⦋N⦌) := ofArrow hP (inv w₁ ≫ F 0 (inv g))
  let r' : Mor hP (op ⦋N⦌) := ofArrow hP (inv w₂ ≫ F 1 (inv g))
  -- the factors of the second face
  let p : Mor hP (op ⦋N⦌) := ofArrow hP (F 0 g' ≫ inv u₁)
  let q : Mor hP (op ⦋N⦌) := ofArrow hP (F 1 g' ≫ inv u₂)
  let m' : Mor hP (op ⦋N⦌) := comp (foldIsoInv hP o₁) (ofArrow hP a') rfl
  let r'' : Mor hP (op ⦋N⦌) := comp (foldIsoInv hP (rightBlock (k := 2) (l := 1) z))
    (ofArrow hP (eqToHom (entry_merged_one (k := 2) (l := 1) z).symm ≫ F 1 e₂)) rfl
  obtain ⟨hl₀, hq₀, hr₀⟩ := entry_blocks z
  have hlp : C.tgt (n := N) l = C.src p := congrArg ofPoint hl₀
  have hq : C.tgt (n := N) q' = C.src q := congrArg ofPoint hq₀
  have hr : C.tgt (n := N) r' = C.src r'' := congrArg ofPoint hr₀
  have mt : C.tgt (n := N) m = C.unit N := Fam.ext' rfl fun a => a.elim0
  have ms' : C.src (n := N) m' = C.unit N := Fam.ext' rfl fun a => a.elim0
  have k₁ : C.tgt (n := N) m = C.src D.T := mt.trans D.src_T.symm
  have k₂ : C.tgt (C.comp m D.T k₁) = C.src (C.tenM (n := N) q' r') := D.tgt_T
  have k₃ : C.tgt (C.tenM (n := N) p q) = C.src D.S := rfl
  have k₄ : C.tgt (C.comp (C.tenM p q) D.S k₃) = C.src (n := N) m' := D.tgt_S.trans ms'.symm
  -- the two faces
  have eg : (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map (inv g) =
      inv ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g) :=
    Functor.map_inv _ _
  have eT : C.comp (n := N) D.T (tenM (ofArrow hP (inv w₁ ≫ F 0 (inv g)))
      (ofArrow hP (inv w₂ ≫ F 1 (inv g)))) rfl =
      comp (ofFold hP cupE) (ofArrow hP (inv g)) rfl := by
    refine (comp_assoc hP _ _ _ (ofPoint_two z₂) rfl).trans (comp_congr hP rfl ?_ _ _)
    refine (Mor.tenM_comp _ _ _ _ rfl rfl).symm.trans ?_
    rw [← ofArrow_comp, ← ofArrow_comp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
    exact (ofArrow_two hP (inv g)).symm
  have face₁ : comp (ofArrow hP e₁) (ofFold hP (eqToHom (fold_merged (k := 1) (l := 2) z))) rfl =
      C.tenM (n := N) l (C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂) := by
    have s₁ : F 1 e₁ ≫ eqToHom (entry_merged_one (k := 1) (l := 2) z) =
        a ≫ cupE ≫ (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map (inv g) := by
      rw [eg, ← reassoc_of% sq₁, IsIso.hom_inv_id, Category.comp_id]
    have hout : comp (ofArrow hP (F 1 e₁ ≫ eqToHom (entry_merged_one (k := 1) (l := 2) z)))
        (foldIso hP (rightBlock (k := 1) (l := 2) z)) rfl =
        C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂ := by
      refine (comp_congr hP ((congrArg (ofArrow hP) s₁).trans ((ofArrow_comp hP a _).trans
        (comp_congr hP rfl (ofArrow_comp hP cupE _) rfl rfl))) rfl _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).trans ?_
      refine (comp_congr hP rfl ((comp_assoc hP _ _ _ rfl rfl).trans
        ((comp_congr hP rfl (foldIso_comp_ofArrow hP (inv g)).symm _ rfl).trans
          ((comp_assoc hP _ _ _ rfl rfl).symm.trans
            (comp_congr hP (ofArrow_comp_foldIso hP cupE) rfl _ rfl)))) _ rfl).trans ?_
      refine Eq.trans ?_ (C.assoc (n := N) m D.T (C.tenM q' r') k₁ rfl).symm
      refine Eq.trans (comp_congr hP rfl (comp_assoc hP _ _ _ rfl rfl) _ rfl) ?_
      refine (comp_assoc hP _ _ _ rfl rfl).symm.trans ?_
      exact comp_congr hP rfl eT.symm _ k₁
    rw [← hout]
    refine (comp_congr hP ((ofArrow_two hP e₁).trans (congrArg₂ tenM
      (ofArrow_congr hP rfl (entry_merged_zero (k := 1) (l := 2) z)
        (comp_eqToHom_heq (F 0 e₁) (entry_merged_zero (k := 1) (l := 2) z)).symm)
      (ofArrow_congr hP rfl (entry_merged_one (k := 1) (l := 2) z)
        (comp_eqToHom_heq (F 1 e₁) (entry_merged_one (k := 1) (l := 2) z)).symm)))
      (tenM_foldIso hP (k := 1) (l := 2) z).symm _ rfl).trans ?_
    exact (Mor.tenM_comp _ _ _ _ rfl rfl).symm
  have eS : C.comp (n := N) (C.tenM p q) D.S k₃ = comp (ofArrow hP g') (ofFold hP capE) rfl := by
    refine (comp_assoc hP _ _ _ rfl (ofPoint_two z₁).symm).symm.trans (comp_congr hP ?_ rfl _ _)
    refine (Mor.tenM_comp _ _ _ _ rfl rfl).symm.trans ?_
    rw [← ofArrow_comp, ← ofArrow_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (ofArrow_two hP g').symm
  have face₂ : comp (ofFold hP (eqToHom (fold_merged (k := 2) (l := 1) z).symm)) (ofArrow hP e₂)
      rfl = C.tenM (n := N) (C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄) r'' := by
    have hout : comp (foldIsoInv hP (leftBlock (k := 2) (l := 1) z))
        (ofArrow hP (eqToHom (entry_merged_zero (k := 2) (l := 1) z).symm ≫ F 0 e₂)) rfl =
        C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄ := by
      refine (comp_congr hP rfl ((congrArg (ofArrow hP) sq₂).trans ((ofArrow_comp hP _ _).trans
        (comp_congr hP rfl (ofArrow_comp hP capE a') rfl rfl))) _ rfl).trans ?_
      refine ((comp_assoc hP _ _ _ rfl rfl).symm.trans ?_)
      refine (comp_congr hP (foldIsoInv_comp_ofArrow hP _) rfl _ rfl).trans ?_
      refine (comp_congr hP (comp_congr hP (ofFold_ofArrow hP g') rfl _ rfl) rfl _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).trans ?_
      refine (comp_congr hP rfl ((comp_assoc hP _ _ _ rfl rfl).symm.trans
        ((comp_congr hP (foldIsoInv_comp_ofArrow hP capE) rfl _ rfl).trans
          (comp_assoc hP _ _ _ rfl rfl))) _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).symm.trans ?_
      exact comp_congr hP eS.symm rfl _ k₄
    rw [← hout]
    refine (comp_congr hP (tenM_foldIsoInv hP (k := 2) (l := 1) z).symm
      ((ofArrow_two hP e₂).trans (congrArg₂ tenM
        (ofArrow_congr hP (entry_merged_zero (k := 2) (l := 1) z) rfl
          (eqToHom_comp_heq (F 0 e₂) (entry_merged_zero (k := 2) (l := 1) z).symm).symm)
        (ofArrow_congr hP (entry_merged_one (k := 2) (l := 1) z) rfl
          (eqToHom_comp_heq (F 1 e₂) (entry_merged_one (k := 2) (l := 1) z).symm).symm)))
      _ rfl).trans ?_
    exact (Mor.tenM_comp _ _ _ _ rfl rfl).symm
  have long : ∀ g, C.IsIso (C.comp (C.tenM (n := N) l (C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂))
      (C.tenM (C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄) r'') g) := fun g₀ => by
    have := hlong
    refine Eq.mp (congrArg C.IsIso ?_) (isIso_squareData_ofFold hP
      ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₁ ≫
        eqToHom ((fold_merged (k := 1) (l := 2) z).trans (fold_merged (k := 2) (l := 1) z).symm) ≫
          (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂))
    refine (congrArg (ofFold hP) (show _ = ((P.map (hom₂ (SegalGamma.foldMorphism 2)
        (𝟙 _))).toFunctor.map e₁ ≫ eqToHom (fold_merged (k := 1) (l := 2) z)) ≫
      (eqToHom (fold_merged (k := 2) (l := 1) z).symm ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂) by simp)).trans ?_
    refine (ofFold_comp hP _ _).trans ?_
    exact comp_congr hP ((ofFold_comp hP _ _).trans
        ((comp_congr hP (ofFold_ofArrow hP e₁) rfl _ rfl).trans face₁))
      ((ofFold_comp hP _ _).trans ((comp_congr hP rfl (ofFold_ofArrow hP e₂) _ rfl).trans face₂))
      _ g₀
  have iq' : C.IsIso (n := N) q' := isIso_squareData_ofArrow hP _
  have iq : C.IsIso (n := N) q := isIso_squareData_ofArrow hP _
  exact ⟨C.comp q' q hq, iq'.comp iq hq, (C.src_comp _ _ _), (C.tgt_comp _ _ _),
    D.isIso_middle
      ((isIso_squareData_ofArrow hP _).comp (isIso_squareData_ofFold hP _) rfl)
      ((isIso_squareData_ofArrow hP _).comp (isIso_squareData_ofFold hP _) rfl)
      (isIso_squareData_ofArrow hP _) (isIso_squareData_ofArrow hP _)
      ((isIso_squareData_ofFold hP _).comp (isIso_squareData_ofArrow hP _) rfl)
      ((isIso_squareData_ofFold hP _).comp (isIso_squareData_ofArrow hP _) rfl)
      hlp rfl rfl hq rfl rfl hr mt ms' k₁ k₂ k₃ k₄ long⟩

/-- **Two faces over the two merges of three entries leave an invertible middle** of the second
snake. -/
theorem exists_isIso_middle' (e₁ : y₁ ⟶ merged (k := 2) (l := 1) z)
    (e₂ : merged (k := 1) (l := 2) z ⟶ y₂)
    (hlong : IsIso ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₁ ≫
      eqToHom ((fold_merged (k := 2) (l := 1) z).trans (fold_merged (k := 1) (l := 2) z).symm) ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂))
    (h₀ : IsIso ((P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map e₁))
    (h₁ : IsIso ((P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor.map e₂))
    (g : leftBlock (k := 2) (l := 1) z ⟶ z₂) [IsIso g] (a : entry y₁ 0 ⟶ fold o₂) [IsIso a]
    (sq₁ : (P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor.map e₁ ≫
      eqToHom (entry_merged_zero (k := 2) (l := 1) z) ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g = a ≫ cupE)
    (g' : rightBlock (k := 1) (l := 2) z ⟶ z₁) [IsIso g'] (a' : fold o₁ ⟶ entry y₂ 1) [IsIso a']
    (sq₂ : eqToHom (entry_merged_one (k := 1) (l := 2) z).symm ≫
        (P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map e₂ =
      (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g' ≫ capE ≫ a') :
    ∃ b, (squareData hP).IsIso (n := N) b ∧ (squareData hP).src b = ofPoint x₁ ∧
      (squareData hP).tgt b = ofPoint x₁ ∧
      let D := foldPairing hP u₁ u₂ capE cupE w₁ w₂
      ∀ g g', (squareData hP).IsIso ((squareData hP).comp ((squareData hP).comp
        ((squareData hP).tenM D.T ((squareData hP).one D.Y))
        ((squareData hP).tenM ((squareData hP).tenM ((squareData hP).one D.Y) b)
          ((squareData hP).one D.Y)) g)
        ((squareData hP).tenM ((squareData hP).one D.Y) D.S) g') := by
  let C := squareData hP
  let D := foldPairing hP u₁ u₂ capE cupE w₁ w₂
  let F := fun (a : Fin 2) {r r' : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} (v : r ⟶ r') =>
    (P.map (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 _))).toFunctor.map v
  -- the factors of the first face
  let l : Mor hP (op ⦋N⦌) :=
    comp (ofArrow hP (F 1 e₁ ≫ eqToHom (entry_merged_one (k := 2) (l := 1) z)))
      (foldIso hP (rightBlock (k := 2) (l := 1) z)) rfl
  let m : Mor hP (op ⦋N⦌) := comp (ofArrow hP a) (foldIso hP o₂) rfl
  let q' : Mor hP (op ⦋N⦌) := ofArrow hP (inv w₁ ≫ F 0 (inv g))
  let r' : Mor hP (op ⦋N⦌) := ofArrow hP (inv w₂ ≫ F 1 (inv g))
  -- the factors of the second face
  let p : Mor hP (op ⦋N⦌) := ofArrow hP (F 0 g' ≫ inv u₁)
  let q : Mor hP (op ⦋N⦌) := ofArrow hP (F 1 g' ≫ inv u₂)
  let m' : Mor hP (op ⦋N⦌) := comp (foldIsoInv hP o₁) (ofArrow hP a') rfl
  let r'' : Mor hP (op ⦋N⦌) := comp (foldIsoInv hP (leftBlock (k := 1) (l := 2) z))
    (ofArrow hP (eqToHom (entry_merged_zero (k := 1) (l := 2) z).symm ≫ F 0 e₂)) rfl
  obtain ⟨hl₀, hq₀, hr₀⟩ := entry_blocks z
  have hlq : C.tgt (n := N) l = C.src q := congrArg ofPoint hr₀.symm
  have hr : C.tgt (n := N) r' = C.src p := congrArg ofPoint hq₀.symm
  have hq : C.tgt (n := N) q' = C.src r'' := congrArg ofPoint hl₀.symm
  have mt : C.tgt (n := N) m = C.unit N := Fam.ext' rfl fun a => a.elim0
  have ms' : C.src (n := N) m' = C.unit N := Fam.ext' rfl fun a => a.elim0
  have k₁ : C.tgt (n := N) m = C.src D.T := mt.trans D.src_T.symm
  have k₂ : C.tgt (C.comp m D.T k₁) = C.src (C.tenM (n := N) q' r') := D.tgt_T
  have k₃ : C.tgt (C.tenM (n := N) p q) = C.src D.S := rfl
  have k₄ : C.tgt (C.comp (C.tenM p q) D.S k₃) = C.src (n := N) m' := D.tgt_S.trans ms'.symm
  -- the two faces
  have eg : (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map (inv g) =
      inv ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map g) :=
    Functor.map_inv _ _
  have eT : C.comp (n := N) D.T (tenM (ofArrow hP (inv w₁ ≫ F 0 (inv g)))
      (ofArrow hP (inv w₂ ≫ F 1 (inv g)))) rfl =
      comp (ofFold hP cupE) (ofArrow hP (inv g)) rfl := by
    refine (comp_assoc hP _ _ _ (ofPoint_two z₂) rfl).trans (comp_congr hP rfl ?_ _ _)
    refine (Mor.tenM_comp _ _ _ _ rfl rfl).symm.trans ?_
    rw [← ofArrow_comp, ← ofArrow_comp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
    exact (ofArrow_two hP (inv g)).symm
  have face₁ : comp (ofArrow hP e₁) (ofFold hP (eqToHom (fold_merged (k := 2) (l := 1) z))) rfl =
      C.tenM (n := N) (C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂) l := by
    have s₁ : F 0 e₁ ≫ eqToHom (entry_merged_zero (k := 2) (l := 1) z) =
        a ≫ cupE ≫ (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map (inv g) := by
      rw [eg, ← reassoc_of% sq₁, IsIso.hom_inv_id, Category.comp_id]
    have hout : comp (ofArrow hP (F 0 e₁ ≫ eqToHom (entry_merged_zero (k := 2) (l := 1) z)))
        (foldIso hP (leftBlock (k := 2) (l := 1) z)) rfl =
        C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂ := by
      refine (comp_congr hP ((congrArg (ofArrow hP) s₁).trans ((ofArrow_comp hP a _).trans
        (comp_congr hP rfl (ofArrow_comp hP cupE _) rfl rfl))) rfl _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).trans ?_
      refine (comp_congr hP rfl ((comp_assoc hP _ _ _ rfl rfl).trans
        ((comp_congr hP rfl (foldIso_comp_ofArrow hP (inv g)).symm _ rfl).trans
          ((comp_assoc hP _ _ _ rfl rfl).symm.trans
            (comp_congr hP (ofArrow_comp_foldIso hP cupE) rfl _ rfl)))) _ rfl).trans ?_
      refine Eq.trans ?_ (C.assoc (n := N) m D.T (C.tenM q' r') k₁ rfl).symm
      refine Eq.trans (comp_congr hP rfl (comp_assoc hP _ _ _ rfl rfl) _ rfl) ?_
      refine (comp_assoc hP _ _ _ rfl rfl).symm.trans ?_
      exact comp_congr hP rfl eT.symm _ k₁
    rw [← hout]
    refine (comp_congr hP ((ofArrow_two hP e₁).trans (congrArg₂ tenM
      (ofArrow_congr hP rfl (entry_merged_zero (k := 2) (l := 1) z)
        (comp_eqToHom_heq (F 0 e₁) (entry_merged_zero (k := 2) (l := 1) z)).symm)
      (ofArrow_congr hP rfl (entry_merged_one (k := 2) (l := 1) z)
        (comp_eqToHom_heq (F 1 e₁) (entry_merged_one (k := 2) (l := 1) z)).symm)))
      (tenM_foldIso hP (k := 2) (l := 1) z).symm _ rfl).trans ?_
    exact (Mor.tenM_comp _ _ _ _ rfl rfl).symm
  have eS : C.comp (n := N) (C.tenM p q) D.S k₃ = comp (ofArrow hP g') (ofFold hP capE) rfl := by
    refine (comp_assoc hP _ _ _ rfl (ofPoint_two z₁).symm).symm.trans (comp_congr hP ?_ rfl _ _)
    refine (Mor.tenM_comp _ _ _ _ rfl rfl).symm.trans ?_
    rw [← ofArrow_comp, ← ofArrow_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (ofArrow_two hP g').symm
  have face₂ : comp (ofFold hP (eqToHom (fold_merged (k := 1) (l := 2) z).symm)) (ofArrow hP e₂)
      rfl = C.tenM (n := N) r'' (C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄) := by
    have hout : comp (foldIsoInv hP (rightBlock (k := 1) (l := 2) z))
        (ofArrow hP (eqToHom (entry_merged_one (k := 1) (l := 2) z).symm ≫ F 1 e₂)) rfl =
        C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄ := by
      refine (comp_congr hP rfl ((congrArg (ofArrow hP) sq₂).trans ((ofArrow_comp hP _ _).trans
        (comp_congr hP rfl (ofArrow_comp hP capE a') rfl rfl))) _ rfl).trans ?_
      refine ((comp_assoc hP _ _ _ rfl rfl).symm.trans ?_)
      refine (comp_congr hP (foldIsoInv_comp_ofArrow hP _) rfl _ rfl).trans ?_
      refine (comp_congr hP (comp_congr hP (ofFold_ofArrow hP g') rfl _ rfl) rfl _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).trans ?_
      refine (comp_congr hP rfl ((comp_assoc hP _ _ _ rfl rfl).symm.trans
        ((comp_congr hP (foldIsoInv_comp_ofArrow hP capE) rfl _ rfl).trans
          (comp_assoc hP _ _ _ rfl rfl))) _ rfl).trans ?_
      refine (comp_assoc hP _ _ _ rfl rfl).symm.trans ?_
      exact comp_congr hP eS.symm rfl _ k₄
    rw [← hout]
    refine (comp_congr hP (tenM_foldIsoInv hP (k := 1) (l := 2) z).symm
      ((ofArrow_two hP e₂).trans (congrArg₂ tenM
        (ofArrow_congr hP (entry_merged_zero (k := 1) (l := 2) z) rfl
          (eqToHom_comp_heq (F 0 e₂) (entry_merged_zero (k := 1) (l := 2) z).symm).symm)
        (ofArrow_congr hP (entry_merged_one (k := 1) (l := 2) z) rfl
          (eqToHom_comp_heq (F 1 e₂) (entry_merged_one (k := 1) (l := 2) z).symm).symm)))
      _ rfl).trans ?_
    exact (Mor.tenM_comp _ _ _ _ rfl rfl).symm
  have long : ∀ g, C.IsIso (C.comp (C.tenM (n := N) (C.comp (C.comp m D.T k₁) (C.tenM q' r') k₂) l)
      (C.tenM r'' (C.comp (C.comp (C.tenM p q) D.S k₃) m' k₄)) g) := fun g₀ => by
    have := hlong
    refine Eq.mp (congrArg C.IsIso ?_) (isIso_squareData_ofFold hP
      ((P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₁ ≫
        eqToHom ((fold_merged (k := 2) (l := 1) z).trans (fold_merged (k := 1) (l := 2) z).symm) ≫
          (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂))
    refine (congrArg (ofFold hP) (show _ = ((P.map (hom₂ (SegalGamma.foldMorphism 2)
        (𝟙 _))).toFunctor.map e₁ ≫ eqToHom (fold_merged (k := 2) (l := 1) z)) ≫
      (eqToHom (fold_merged (k := 1) (l := 2) z).symm ≫
        (P.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map e₂) by simp)).trans ?_
    refine (ofFold_comp hP _ _).trans ?_
    exact comp_congr hP ((ofFold_comp hP _ _).trans
        ((comp_congr hP (ofFold_ofArrow hP e₁) rfl _ rfl).trans face₁))
      ((ofFold_comp hP _ _).trans ((comp_congr hP rfl (ofFold_ofArrow hP e₂) _ rfl).trans face₂))
      _ g₀
  have ir' : C.IsIso (n := N) r' := isIso_squareData_ofArrow hP _
  have ip : C.IsIso (n := N) p := isIso_squareData_ofArrow hP _
  exact ⟨C.comp r' p hr, ir'.comp ip hr, (C.src_comp _ _ _), (C.tgt_comp _ _ _),
    D.isIso_middle'
      ((isIso_squareData_ofArrow hP _).comp (isIso_squareData_ofFold hP _) rfl)
      ((isIso_squareData_ofArrow hP _).comp (isIso_squareData_ofFold hP _) rfl)
      (isIso_squareData_ofArrow hP _) (isIso_squareData_ofArrow hP _)
      ((isIso_squareData_ofFold hP _).comp (isIso_squareData_ofArrow hP _) rfl)
      ((isIso_squareData_ofFold hP _).comp (isIso_squareData_ofArrow hP _) rfl)
      hlq rfl rfl hr rfl rfl hq mt ms' k₁ k₂ k₃ k₄ long⟩

end Mor

end HigherCat.GammaFibred
