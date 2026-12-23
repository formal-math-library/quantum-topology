import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.LoopingGamma

/-!
# The looping at the unit is symmetric monoidal complete

The looping at the unit of `CobordismSingularities.loopingAtUnit` is the functor of the coherent
maps out of the looped cells, with the multi-indices renumbered, so it inherits their properties.

## Main results

* `CobordismSingularities.isSymmetricMonoidalComplete_loopingAtUnit`: the looping of a symmetric
  monoidal complete n-fold Segal space with Kan levels is symmetric monoidal complete.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismSingularities

open LoopingLink (slot slot_high slot_low cellMap)

variable {n k : ℕ}

/-- The renumbering of the directions that are not looped. -/
abbrev unloopedIndex (n k : ℕ) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + k - k) → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ => SimplexCategory) (j.cast (Nat.add_sub_cancel n k))

/-- The two multi-indices `(1, …, 1, K)` agree. -/
theorem slot_eq_loopCell (K : Fin n → SimplexCategory) :
    (slot k (rfl : n + k = n + k)).obj K = loopCell k ((unloopedIndex n k).obj K) := by
  funext d
  by_cases h : d.val < k
  · rw [(slot_low k rfl d h (𝟙 K)).1, loopCell, dif_pos h]
  · obtain ⟨e, -, -⟩ := slot_high k rfl d ⟨d.val - k, by omega⟩ (by simp; omega) (𝟙 K)
    rw [e, loopCell, dif_neg h]
    rfl

/-- The maps between the two multi-indices agree. -/
theorem slot_map_comp {K K' : Fin n → SimplexCategory} (f : K ⟶ K') :
    (slot k (rfl : n + k = n + k)).map f ≫ eqToHom (slot_eq_loopCell K') =
      eqToHom (slot_eq_loopCell K) ≫ loopCellHom k ((unloopedIndex n k).map f) := by
  funext d
  show _ ≫ (eqToHom (slot_eq_loopCell K') : _ ⟶ loopCell k _) d =
    (eqToHom (slot_eq_loopCell K) : _ ⟶ loopCell k _) d ≫ _
  rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
  unfold loopCellHom
  split
  next h =>
    obtain ⟨-, e, hf⟩ := slot_low k rfl d h f
    rw [hf, eqToHom_trans, eqToHom_trans]
  next h =>
    obtain ⟨e, e', hf⟩ := slot_high k rfl d ⟨d.val - k, by omega⟩ (by simp; omega) f
    rw [hf]
    simp only [Category.assoc, eqToHom_trans]
    exact ((congrArg (· ≫ _) (eqToHom_trans _ _)).symm.trans (Category.assoc _ _ _))

/-- Looped cells at equal multi-indices are the same. -/
theorem pointedCellMap_comp_eqToHom {c c' d d' : Fin n → SimplexCategory} (e : c = d)
    (e' : c' = d') (v : c ⟶ c') (w : d ⟶ d') (hvw : v ≫ eqToHom e' = eqToHom e ≫ w) (hv hw) :
    Functor.whiskerRight (pointedCellMap (B := UnitPart.looped k c) (B' := UnitPart.looped k c')
        v hv) (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)) ≫
      eqToHom (congrArg (fun t => pointedCellDiagram.{u} (UnitPart.looped k t)) e') =
    eqToHom (congrArg (fun t => pointedCellDiagram.{u} (UnitPart.looped k t)) e) ≫
      Functor.whiskerRight (pointedCellMap (B := UnitPart.looped k d) (B' := UnitPart.looped k d')
        w hw) (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)) := by
  subst e e'
  obtain rfl : v = w := by simpa using hvw
  simp

/-- Restriction followed by a map of targets, along a commuting square of diagrams. -/
theorem precomp_postcomp_square {D : Type} [SmallCategory D] {P P' Q Q' G G' : D ⥤ SSet.{u}}
    (a : P' ⟶ P) (b : Q' ⟶ Q) (c : Q ⟶ P) (c' : Q' ⟶ P') (β : G ⟶ G')
    (h : b ≫ c = c' ≫ a) :
    coherentNat.precomp a G ≫ coherentNat.precomp c' G ≫ coherentNat.postcomp Q' β =
      (coherentNat.precomp c G ≫ coherentNat.postcomp Q β) ≫ coherentNat.precomp b G' := by
  rw [Category.assoc, coherentNat.precomp_postcomp b β, ← Category.assoc, ← Category.assoc,
    ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h]

/-- Restriction commutes with a square of maps of targets. -/
theorem postcomp_precomp_square {D : Type} [SmallCategory D] {P P' G₁ G₂ G₁' G₂' : D ⥤ SSet.{u}}
    (γ : G₁ ⟶ G₂) (δ : G₁' ⟶ G₂') (β : G₁ ⟶ G₁') (β' : G₂ ⟶ G₂') (c : P' ⟶ P)
    (h : γ ≫ β' = β ≫ δ) :
    coherentNat.postcomp P γ ≫ coherentNat.precomp c G₂ ≫ coherentNat.postcomp P' β' =
      (coherentNat.precomp c G₁ ≫ coherentNat.postcomp P' β) ≫ coherentNat.postcomp P' δ := by
  rw [Category.assoc, ← coherentNat.postcomp_comp, ← h, coherentNat.postcomp_comp,
    ← Category.assoc, coherentNat.precomp_postcomp, Category.assoc]

/-- Restriction along an isomorphism and mapping the target by one is an isomorphism. -/
theorem isIso_precomp_postcomp {D : Type} [SmallCategory D] {P P' G G' : D ⥤ SSet.{u}}
    (c : P' ⟶ P) (β : G ⟶ G') [IsIso c] [IsIso β] :
    IsIso (coherentNat.precomp c G ≫ coherentNat.postcomp P' β) :=
  have : IsIso (coherentNat.precomp c G) := ⟨coherentNat.precomp (inv c) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
  have : IsIso (coherentNat.postcomp P' β) := ⟨coherentNat.postcomp P' (inv β),
    by rw [← coherentNat.postcomp_comp, IsIso.hom_inv_id, coherentNat.postcomp_id],
    by rw [← coherentNat.postcomp_comp, IsIso.inv_hom_id, coherentNat.postcomp_id]⟩
  inferInstance

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))

/-- The looping at the unit with renumbered directions. -/
abbrev renumberedLooping : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  loopingAtUnit ⟨k, by omega⟩ A ⋙ (Functor.whiskeringLeft _ _ _).obj (unloopedIndex n k).op

/-- From the looping at the unit to the maps out of the looped cells. -/
def toLoopingCells : renumberedLooping A ⟶ LoopingLink.loopingCells k A where
  app m :=
    { app := fun K => coherentNat.precomp (eqToHom (congrArg
          (fun t => pointedCellDiagram.{u} (UnitPart.looped k t)) (slot_eq_loopCell K.unop))) _ ≫
        coherentNat.postcomp _ (Functor.uncurry.map (Functor.whiskerRight
          ((SegalGamma.smashRight.isoCopyObj _ (fun m => eqToIso (smashUnital_obj_eq m))).inv.app m)
          A))
      naturality := fun K K' f => precomp_postcomp_square _ _ _ _ _
        (pointedCellMap_comp_eqToHom (slot_eq_loopCell K'.unop) (slot_eq_loopCell K.unop) _ _
          (slot_map_comp f.unop) (LoopingLink.mem_looped_slot_iff rfl f.unop) _) }
  naturality m m' g := by
    refine NatTrans.ext (funext fun K => postcomp_precomp_square _ _ _ _ _ ?_)
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans (congrArg Functor.uncurry.map ?_)
      (Functor.map_comp _ _ _))
    refine (Functor.whiskerRight_comp _ _ A).symm.trans (Eq.trans ?_
      (Functor.whiskerRight_comp _ _ A))
    exact congrArg (Functor.whiskerRight · A) ((SegalGamma.smashRight.isoCopyObj _
      (fun m => eqToIso (smashUnital_obj_eq m))).inv.naturality g)

/-- **The looping at the unit of a symmetric monoidal complete n-fold Segal space with Kan levels
is symmetric monoidal complete.** -/
theorem isSymmetricMonoidalComplete_loopingAtUnit (hA : IsSymmetricMonoidalComplete A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (e : (A.obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidalComplete (renumberedLooping A) := by
  have h := LoopingLink.isSymmetricMonoidalComplete_loopingCells A hA kA e
  have hi : ∀ m K, HigherCat.IsWeakEquivalence (((toLoopingCells A).app m).app K) := fun m K => by
    have : IsIso (((toLoopingCells A).app m).app K) := by
      let η := SegalGamma.smashRight.isoCopyObj _ fun m => eqToIso (smashUnital_obj_eq m)
      exact @isIso_precomp_postcomp _ _ _ _ _ _ _ _ _ (Iso.isIso_hom
        (Functor.uncurry.mapIso (Functor.isoWhiskerRight (η.app m).symm A)))
    exact isWeakEquivalence_of_isIso _
  have kL := LoopingLink.kanComplex_loopingCells A kA
  have kR : ∀ m K, SSet.KanComplex (((renumberedLooping A).obj m).obj K) := fun m K =>
    coherentNat.kanComplex_of_kanComplex fun _ => kA _ _
  have hC : ∀ m, IsCompleteNFoldSegal ((renumberedLooping A).obj m) := fun m =>
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((toLoopingCells A).app m) (hi m) (kR m)
      (kL m)).2 (h.2 m)
  exact ⟨⟨fun m => (hC m).1, fun m K =>
    (LoopingLink.isWeakEquivalence_segal_iff (toLoopingCells A) hi kR kL m K).2
      (h.1.2 m K)⟩, hC⟩

end CobordismSingularities
