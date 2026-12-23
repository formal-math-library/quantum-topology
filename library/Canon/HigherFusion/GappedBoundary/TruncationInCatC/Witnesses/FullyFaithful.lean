import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj

/-!
# Fully faithful maps reflect equivalence of objects

* `HigherFusion.isEquivalentObj_of_fullyFaithful`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- Arrows `p` and `q` of a fold Segal space are inverse to each other on one side if their images
under a fully faithful map are. -/
theorem exists_compSpace_of_fullyFaithful {f : X ⟶ Y}
    (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y)) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) {a b : X.Obj} (p : (X.homSpace a b).Obj) (q : (X.homSpace b a).Obj)
    {s : (Y.compSpace (objMap f a) (objMap f b) (objMap f a)).Obj}
    (h₁ : Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compFirst _ _ _) s) =
      Quot.mk _ (objMap (homSpaceMap f a b) p))
    (h₂ : Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compSecond _ _ _) s) =
      Quot.mk _ (objMap (homSpaceMap f b a) q))
    (h₃ : Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compComposite _ _ _) s) =
      Quot.mk _ (Y.idHom (objMap f a))) :
    ∃ t : (X.compSpace a b a).Obj,
      Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) = Quot.mk _ p ∧
      Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) = Quot.mk _ q ∧
      Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t) =
        Quot.mk _ (X.idHom a) := by
  obtain ⟨hT, hR⟩ := isEquivalentObj_trans_and_of_map.{u} n
  obtain ⟨t, e₁, e₂⟩ := exists_compSpace_π₀_mk_eq hX p q
  replace e₁ := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁
  replace e₂ := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂
  refine ⟨t, e₁, e₂, Quot.sound (hR _ (hf a a) (hX.homSpace a a) (hY.homSpace _ _) ?_)⟩
  refine ((equivalence_isEquivalentObj (hY.homSpace _ _)).quot_mk_eq_iff _ _).1 ?_
  rw [objMap_homSpaceMap_idHom]
  refine Eq.trans (congrArg (fun g => Quot.mk _ (objMap g t))
    (compSpaceMap_comp_compComposite f a b a)).symm (Eq.trans ?_ h₃)
  exact quot_mk_compComposite_eq_of hT @hR hY (objMap (compSpaceMap f a b a) t) s
    (((congrArg (fun g => Quot.mk _ (objMap g t)) (compSpaceMap_comp_compFirst f a b a)).trans
      (congrArg (Quot.map (objMap (homSpaceMap f a b)) fun _ _ => IsEquivalentObj.map _) e₁)).trans
        h₁.symm)
    (((congrArg (fun g => Quot.mk _ (objMap g t)) (compSpaceMap_comp_compSecond f a b a)).trans
      (congrArg (Quot.map (objMap (homSpaceMap f b a)) fun _ _ => IsEquivalentObj.map _) e₂)).trans
        h₂.symm)

/-- A map of fold Segal spaces that is a Dwyer–Kan equivalence on all spaces of arrows reflects
equivalence of objects. -/
theorem isEquivalentObj_of_fullyFaithful {f : X ⟶ Y}
    (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y)) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) {x y : X.Obj} (h : IsEquivalentObj Y (objMap f x) (objMap f y)) :
    IsEquivalentObj X x y := by
  obtain ⟨u', v', ⟨s, h₁, h₂, h₃⟩, s', h₁', h₂', h₃'⟩ := h
  obtain ⟨u, rfl⟩ := (hf x y).surjective_quot_map u'
  obtain ⟨v, rfl⟩ := (hf y x).surjective_quot_map v'
  obtain ⟨p, rfl⟩ := Quot.exists_rep u
  obtain ⟨q, rfl⟩ := Quot.exists_rep v
  exact ⟨Quot.mk _ p, Quot.mk _ q, exists_compSpace_of_fullyFaithful hf hX hY p q h₁ h₂ h₃,
    exists_compSpace_of_fullyFaithful hf hX hY q p h₁' h₂' h₃'⟩

end HigherFusion
