import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFold

/-!
# Folding the blocks of a family

For an object over `(⟨k + l⟩, n)` the family of its entries is the concatenation of those of its
two blocks, and the identification of the fold of the merged blocks with its fold is the tensor
product of the isomorphisms of the blocks with their folds.

## Main results

* `HigherCat.GammaFibred.Fam.ofPoint_append`
* `HigherCat.GammaFibred.Mor.tenM_foldIso`
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {k l : ℕ} {n : K}

/-- The first block of an object. -/
abbrev leftBlock (z : P.obj (((k + l : ℕ) : SegalGamma), n)) : P.obj ((k : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.collapseLeft k l) (𝟙 n))).toFunctor.obj z

/-- The second block of an object. -/
abbrev rightBlock (z : P.obj (((k + l : ℕ) : SegalGamma), n)) : P.obj ((l : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.collapseRight k l) (𝟙 n))).toFunctor.obj z

/-- The object of the two blocks, merged. -/
abbrev merged (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    P.obj (((2 : ℕ) : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.merge k l) (𝟙 n))).toFunctor.obj z

/-- The image along a composite. -/
theorem map_obj_comp {a b d : SegalGamma} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ d} (e : f ≫ g = h)
    (z : P.obj (a, n)) :
    (P.map (hom₂ g (𝟙 n))).toFunctor.obj ((P.map (hom₂ f (𝟙 n))).toFunctor.obj z) =
      (P.map (hom₂ h (𝟙 n))).toFunctor.obj z :=
  congrArg (fun F : P.obj (a, n) ⟶ P.obj (d, n) => F.toFunctor.obj z)
    ((P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext e (Category.comp_id (𝟙 n)))))

/-- Images along equal composites. -/
theorem map_obj_comm {a b c d : SegalGamma} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
    (e : f ≫ g = f' ≫ g') (z : P.obj (a, n)) :
    (P.map (hom₂ g (𝟙 n))).toFunctor.obj ((P.map (hom₂ f (𝟙 n))).toFunctor.obj z) =
      (P.map (hom₂ g' (𝟙 n))).toFunctor.obj ((P.map (hom₂ f' (𝟙 n))).toFunctor.obj z) :=
  (map_obj_comp e z).trans (map_obj_comp rfl z).symm

/-- The entries of an object are those of its two blocks. -/
theorem ofPoint_append (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    ofPoint z = (ofPoint (leftBlock z)).append (ofPoint (rightBlock z)) := by
  refine ext' rfl fun a => ?_
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a
  · exact (map_obj_comp (SegalGamma.collapseLeft_comp_segal k l b) z).symm.trans
      (Fin.append_left (ofPoint (leftBlock z)).obj (ofPoint (rightBlock z)).obj b).symm
  · exact (map_obj_comp (SegalGamma.collapseRight_comp_segal k l b) z).symm.trans
      (Fin.append_right (ofPoint (leftBlock z)).obj (ofPoint (rightBlock z)).obj b).symm

/-- The fold of the merged blocks is the fold. -/
theorem fold_merged (z : P.obj (((k + l : ℕ) : SegalGamma), n)) : fold (merged z) = fold z :=
  map_obj_comp (SegalGamma.merge_comp_foldMorphism k l) z

/-- The first of the merged blocks is the fold of the first block. -/
theorem entry_merged_zero (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    entry (merged z) 0 = fold (leftBlock z) :=
  map_obj_comm (SegalGamma.merge_comp_segalMorphism_zero k l) z

/-- The second of the merged blocks is the fold of the second block. -/
theorem entry_merged_one (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    entry (merged z) 1 = fold (rightBlock z) :=
  map_obj_comm (SegalGamma.merge_comp_segalMorphism_one k l) z

/-- The family of the merged blocks is that of the two folds. -/
theorem ofPoint_merged (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    ofPoint (merged z) =
      (ofPoint (fold (leftBlock z))).append (ofPoint (fold (rightBlock z))) :=
  (ofPoint_two (merged z)).trans (congrArg₂ (fun s t => append (ofPoint s) (ofPoint t))
    (entry_merged_zero z) (entry_merged_one z))

/-- The first block of the arrow into a lift of entries. -/
theorem ofPointArr_eq_left (z : P.obj (((k + l : ℕ) : SegalGamma), n))
    (y : P.obj ((k : SegalGamma), n)) (W : Fam P n) (ey : leftBlock z = y)
    (hy : ofPoint z = (ofPoint y).append W) :
    ofPointArr hP z ≫ eqToHom (congrArg (lift hP) hy) ≫ leftArr hP (ofPoint y) W =
      push (hom₂ (SegalGamma.collapseLeft k l) (𝟙 n)) z ≫
        eqToHom (congrArg (fun t => pt P k n t) ey) ≫ ofPointArr hP y := by
  subst ey
  rw [eqToHom_refl, Category.id_comp]
  refine hom_ext_entries hP (X := ofPoint (leftBlock z)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z))
      (comp_base_snd (eqToHom_base_snd hP hy) (congrArg Prod.snd (leftArr_base hP _ _)))).trans
      (comp_base_snd rfl (congrArg Prod.snd (ofPointArr_base hP (leftBlock z)))).symm
  · obtain ⟨m, o⟩ := W
    obtain rfl : l = m := Nat.add_left_cancel (congrArg Fam.len hy)
    rw [Category.assoc, Category.assoc, leftArr_proj, reassoc_of% eqToHom_proj hP hy,
      ofPointArr_proj_assoc, Category.assoc, ofPointArr_proj, eqToHom_trans]
    refine (congrArg (· ≫ eqToHom _) (push_comp (hom₂ (SegalGamma.collapseLeft k l) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism (k + l) (a.castAdd l)) (𝟙 n))
      (Prod.ext (SegalGamma.collapseLeft_comp_segal k l a).symm (Category.comp_id (𝟙 n)).symm) z
      (congrArg (pt P 1 n) (map_obj_comp (SegalGamma.collapseLeft_comp_segal k l a) z))).symm).trans
      ?_
    simp

/-- The second block of the arrow into a lift of entries. -/
theorem ofPointArr_eq_right (z : P.obj (((k + l : ℕ) : SegalGamma), n))
    (W : Fam P n) (y : P.obj ((l : SegalGamma), n)) (hW : W.len = k) (ey : rightBlock z = y)
    (hy : ofPoint z = W.append (ofPoint y)) :
    ofPointArr hP z ≫ eqToHom (congrArg (lift hP) hy) ≫ rightArr hP W (ofPoint y) =
      push (hom₂ (SegalGamma.collapseRight k l) (𝟙 n)) z ≫
        eqToHom (congrArg (fun t => pt P l n t) ey) ≫ ofPointArr hP y := by
  subst ey
  obtain ⟨m, o⟩ := W
  obtain rfl : m = k := hW
  rw [eqToHom_refl, Category.id_comp]
  refine hom_ext_entries hP (X := ofPoint (rightBlock z)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z))
      (comp_base_snd (eqToHom_base_snd hP hy) (congrArg Prod.snd (rightArr_base hP _ _)))).trans
      (comp_base_snd rfl (congrArg Prod.snd (ofPointArr_base hP (rightBlock z)))).symm
  · rw [Category.assoc, Category.assoc, rightArr_proj, reassoc_of% eqToHom_proj hP hy,
      ofPointArr_proj_assoc, Category.assoc, ofPointArr_proj, eqToHom_trans]
    refine (congrArg (· ≫ eqToHom _) (push_comp (hom₂ (SegalGamma.collapseRight m l) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism l a) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism (m + l) (a.natAdd m)) (𝟙 n))
      (Prod.ext (SegalGamma.collapseRight_comp_segal m l a).symm (Category.comp_id (𝟙 n)).symm) z
      (congrArg (pt P 1 n)
        (map_obj_comp (SegalGamma.collapseRight_comp_segal m l a) z))).symm).trans ?_
    simp

end Fam

namespace Mor

open Fam

variable {k l : ℕ} {n : K}

/-- The identification of the fold of the merged blocks with the fold is the tensor product of
the isomorphisms of the two blocks with their folds. -/
theorem tenM_foldIso (z : P.obj (((k + l : ℕ) : SegalGamma), n)) :
    tenM (foldIso hP (leftBlock z)) (foldIso hP (rightBlock z)) =
      ofFold hP (eqToHom (fold_merged z)) := by
  refine (ext_of_totalHom (f := ofFold hP (eqToHom (fold_merged z)))
    (g := tenM (foldIso hP (leftBlock z)) (foldIso hP (rightBlock z)))
    (ofPoint_merged z) (ofPoint_append z) ?_).symm
  let fl : (ofPoint (fold (leftBlock z))).total hP ⟶ (ofPoint (leftBlock z)).total hP :=
    inv (ofPointHom hP (fold (leftBlock z))) ≫ eqToHom (fold_one (fold (leftBlock z))) ≫
      ofPointHom hP (leftBlock z)
  let fr : (ofPoint (fold (rightBlock z))).total hP ⟶ (ofPoint (rightBlock z)).total hP :=
    inv (ofPointHom hP (fold (rightBlock z))) ≫ eqToHom (fold_one (fold (rightBlock z))) ≫
      ofPointHom hP (rightBlock z)
  change (inv (ofPointHom hP (merged z)) ≫ eqToHom (fold_merged z) ≫ ofPointHom hP z) ≫
      totalHom hP (isFull_eqToHom hP (ofPoint_append z)) =
    totalHom hP (isFull_eqToHom hP (ofPoint_merged z)) ≫
      tenHom hP fl fr
  have em : (⟨((1 : ℕ), n), fold (merged z)⟩ : Grothendieck P) = ⟨((1 : ℕ), n), fold z⟩ :=
    congrArg (pt P 1 n) (fold_merged z)
  rw [← cancel_epi (ofPointHom hP (merged z)),
    ← cancel_mono (mergeHom hP (ofPoint (leftBlock z)) (ofPoint (rightBlock z)))]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [tenHom_mergeHom]
  refine vert_injective ?_
  simp only [vert_comp, mergeHom, pairHom, vert_totalHom, onTotal_comp, vert_eqToHom]
  refine hom_ext_of_isCocart ((isCocart_push (hom₂ (SegalGamma.merge k l) (𝟙 n)) z).comp
    (isCocart_push (hom₂ (SegalGamma.foldMorphism 2) (𝟙 n)) (merged z))) ?_ ?_
  · simp only [Grothendieck.comp_base, vert_base, onTotal_base, Grothendieck.base_eqToHom,
      eqToHom_refl]
    exact (Category.id_comp _).trans (by simp [hom₂])
  · simp only [Category.assoc]
    rw [reassoc_of% push_comp (hom₂ (SegalGamma.merge k l) (𝟙 n))
      (hom₂ (SegalGamma.foldMorphism 2) (𝟙 n)) (hom₂ (SegalGamma.foldMorphism (k + l)) (𝟙 n))
      (Prod.ext (SegalGamma.merge_comp_foldMorphism k l).symm (Category.comp_id (𝟙 n)).symm) z em,
      push_ofPointHom_assoc, toTotal_onTotal, push_ofPointHom_assoc, toTotal_onTotal,
      ← Category.assoc (ofPointArr hP z), ← Category.assoc (ofPointArr hP (merged z)),
      ← Category.assoc (push (hom₂ (SegalGamma.merge k l) (𝟙 n)) z)]
    refine congrArg (· ≫ _) (hom_ext_entries hP
      (X := pair ((ofPoint (leftBlock z)).total hP) ((ofPoint (rightBlock z)).total hP)) ?_
      fun c => ?_)
    · exact (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z))
        (comp_base_snd (eqToHom_base_snd hP (ofPoint_append z))
          (isFull_mergeArr hP _ _).2)).trans
        (comp_base_snd rfl (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP (merged z)))
          (comp_base_snd (eqToHom_base_snd hP (ofPoint_merged z))
            (comp_base_snd (isFull_mergeArr hP _ _).2 (isFull_pairArr hP _ _ _ _).2)))).symm
    · simp only [Category.assoc]
      rw [mergeArr_proj, pairArr_proj, mergeArr_proj_assoc]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
      · change ofPointArr hP z ≫ eqToHom _ ≫ leftArr hP _ _ ≫ Fam.toTotal hP _ =
          push _ z ≫ ofPointArr hP (merged z) ≫ eqToHom _ ≫
            (leftArr hP _ _ ≫ Fam.toTotal hP _) ≫ vert fl
        rw [reassoc_of% ofPointArr_eq_left hP z (leftBlock z) _ rfl (ofPoint_append z),
          Category.assoc,
          reassoc_of% ofPointArr_eq_left hP (k := 1) (l := 1) (merged z) (fold (leftBlock z)) _
            ((congrArg (fun t => (P.map (hom₂ t (𝟙 n))).toFunctor.obj (merged z))
              (show SegalGamma.collapseLeft 1 1 = SegalGamma.segalMorphism 2 0 from
                SegalGamma.hom_ext (by decide))).trans (entry_merged_zero z)) (ofPoint_merged z)]
        simp only [eqToHom_refl, Category.id_comp]
        have hf : vert (ofPointHom hP (fold (leftBlock z))) ≫ vert fl =
            eqToHom (congrArg (pt P 1 n) (fold_one (fold (leftBlock z)))) ≫
              vert (ofPointHom hP (leftBlock z)) := by
          rw [← vert_comp, IsIso.hom_inv_id_assoc, vert_comp, vert_eqToHom]
        rw [← push_ofPointHom, ← push_ofPointHom_assoc, hf,
          reassoc_of% push_id (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))
            (Prod.ext (show SegalGamma.foldMorphism 1 = @CategoryStruct.id SegalGamma _ (1 : ℕ)
              from SegalGamma.hom_ext (by decide)) rfl) (fold (leftBlock z))
            (congrArg (pt P 1 n) (fold_one (fold (leftBlock z))))]
        refine ((reassoc_of% push_comm (hom₂ (SegalGamma.merge k l) (𝟙 n))
          (hom₂ (SegalGamma.collapseLeft 1 1) (𝟙 n)) (hom₂ (SegalGamma.collapseLeft k l) (𝟙 n))
          (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))
          (Prod.ext (Eq.trans (congrArg (SegalGamma.merge k l ≫ ·)
            (show SegalGamma.collapseLeft 1 1 = SegalGamma.segalMorphism 2 0 from
              SegalGamma.hom_ext (by decide))) (SegalGamma.merge_comp_segalMorphism_zero k l)) rfl)
          z ?_) _).symm
      · change ofPointArr hP z ≫ eqToHom _ ≫ rightArr hP _ _ ≫ Fam.toTotal hP _ =
          push _ z ≫ ofPointArr hP (merged z) ≫ eqToHom _ ≫
            (rightArr hP _ _ ≫ Fam.toTotal hP _) ≫ vert fr
        rw [reassoc_of% ofPointArr_eq_right hP z (ofPoint (leftBlock z)) (rightBlock z) rfl rfl
            (ofPoint_append z),
          Category.assoc,
          reassoc_of% ofPointArr_eq_right hP (k := 1) (l := 1) (merged z)
            (ofPoint (fold (leftBlock z))) (fold (rightBlock z)) rfl
            ((congrArg (fun t => (P.map (hom₂ t (𝟙 n))).toFunctor.obj (merged z))
              (show SegalGamma.collapseRight 1 1 = SegalGamma.segalMorphism 2 1 from
                SegalGamma.hom_ext (by decide))).trans (entry_merged_one z)) (ofPoint_merged z)]
        simp only [eqToHom_refl, Category.id_comp]
        have hf : vert (ofPointHom hP (fold (rightBlock z))) ≫ vert fr =
            eqToHom (congrArg (pt P 1 n) (fold_one (fold (rightBlock z)))) ≫
              vert (ofPointHom hP (rightBlock z)) := by
          rw [← vert_comp, IsIso.hom_inv_id_assoc, vert_comp, vert_eqToHom]
        rw [← push_ofPointHom, ← push_ofPointHom_assoc, hf,
          reassoc_of% push_id (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))
            (Prod.ext (show SegalGamma.foldMorphism 1 = @CategoryStruct.id SegalGamma _ (1 : ℕ)
              from SegalGamma.hom_ext (by decide)) rfl) (fold (rightBlock z))
            (congrArg (pt P 1 n) (fold_one (fold (rightBlock z))))]
        refine ((reassoc_of% push_comm (hom₂ (SegalGamma.merge k l) (𝟙 n))
          (hom₂ (SegalGamma.collapseRight 1 1) (𝟙 n)) (hom₂ (SegalGamma.collapseRight k l) (𝟙 n))
          (hom₂ (SegalGamma.foldMorphism l) (𝟙 n))
          (Prod.ext (Eq.trans (congrArg (SegalGamma.merge k l ≫ ·)
            (show SegalGamma.collapseRight 1 1 = SegalGamma.segalMorphism 2 1 from
              SegalGamma.hom_ext (by decide))) (SegalGamma.merge_comp_segalMorphism_one k l)) rfl)
          z ?_) _).symm

end Mor

end HigherCat.GammaFibred
