import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionReading
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FibrantPart
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethSummands
import Canon.Lemmas.HigherCat.EquivalentObj

/-!
# The summand of the unit of an adjunction at a unit of the part

Whiskering by the left adjoint followed by the action is an equivalence that carries the class of
the unit to the identity of the left adjoint, so the unit is not zero if that identity is not. At a
unit of the part it then has a split summand inclusion as a retract.

## Main results

* `HigherFusion.not_isZero_unitClass`: the unit is not zero.
* `HigherFusion.FusEmbedding.exists_splitInclusion_unitClass`: its summand.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Span

variable {m : ℕ} {P A B D : NUpleSimplicialSpace.{0} (m + 2)} {s : CompSpan A B D}
  {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}

/-- The composite of the legs of an arrow of the apex is its third image. -/
theorem nonempty_comp_obj_iso_third (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (u : (s.apex.homSpace τ.pt τ'.pt).Obj) :
    Nonempty ((s.comp τ τ').obj
        (hoCat.mk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u),
          hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u)) ≅
      hoCat.mk (objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u)) :=
  ⟨(spanCompIso (isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq)
    (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq)).app (hoCat.mk u)⟩

/-- An arrow is not zero if whiskering followed by an action is an equivalence and carries it to a
composite whose class is the identity, and the latter is not zero. -/
theorem not_isZero_of_whiskered (hD : IsCompleteNFoldSegal D) (τ : s.Point a b d)
    (τ' : s.Point a' b' d') {k : hoCat (B.homSpace b b')} {e : hoCat (D.homSpace d' d)}
    (hF : (s.swap.whiskerFst τ.swap τ'.swap k ⋙ compRight hD d e).IsEquivalence)
    {v : (A.homSpace a a').Obj} {w : (D.homSpace d d').Obj}
    (u : (s.apex.homSpace τ.pt τ'.pt).Obj)
    (ha : objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u = v)
    (hb : hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u) = k)
    (hd : objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u = w)
    (hw : hoCat.homMk w ≫ hoCat.homMk e.as = 𝟙 (hoCat.mk d))
    (h : ¬ Subsingleton (End (hoCat.mk (D.idHom d)))) : ¬ IsZero (hoCat.mk v) := by
  subst ha hb hd
  intro hz
  have := hF
  obtain ⟨i₁⟩ := CompSpan.nonempty_comp_swap s τ τ'
  obtain ⟨i₂⟩ := nonempty_comp_obj_iso_third τ τ' u
  obtain ⟨i₃⟩ := nonempty_iso_of_homMk_eq hD
    ((homMk_compFunctor_obj hD _ _).trans (hw.trans (hoCat.homMk_idHom d).symm))
  let i : (s.swap.whiskerFst τ.swap τ'.swap
      (hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u))).obj
        (hoCat.mk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u)) ≅
      hoCat.mk (objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u) :=
    Iso.trans (i₁.app (hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u),
      hoCat.mk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u))) i₂
  have hz' := (isZero_obj_of_isEquivalence
    (s.swap.whiskerFst τ.swap τ'.swap _ ⋙ compRight hD d e) hz).of_iso
      (((compRight hD d e).mapIso i ≪≫ i₃).symm)
  exact h ⟨fun f g => hz'.eq_of_src f g⟩

end Span

section Read

variable {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) (σ : S ⟶ X)

/-- An arrow that a read adjunction whiskers to a right inverse of the action is not zero. -/
theorem not_isZero_read {x z : S.Obj} {l v : (S.homSpace x z).Obj} {g : (S.homSpace z x).Obj}
    {o t : (S.homSpace x x).Obj} {w w' : (S.compSpace x x z).Obj}
    (a : objMap (S.compFirst x x z) w = o) (b : objMap (S.compSecond x x z) w = l)
    (d : objMap (S.compComposite x x z) w = l) (a' : objMap (S.compFirst x x z) w' = t)
    (b' : objMap (S.compSecond x x z) w' = l) (d' : objMap (S.compComposite x x z) w' = v)
    {act : ((S.homSpace x z).homSpace v l).Obj} {η : ((S.homSpace x x).homSpace o t).Obj}
    {lη : ((S.homSpace x z).homSpace l v).Obj} {u : ((S.compSpace x x z).homSpace w w').Obj}
    (ua : objMap (homSpaceMapOfEq (S.compFirst x x z) a a') u = η)
    (ub : objMap (homSpaceMapOfEq (S.compSecond x x z) b b') u = (S.homSpace x z).idHom l)
    (ud : objMap (homSpaceMapOfEq (S.compComposite x x z) d d') u = lη)
    (hl : hoCat.homMk lη ≫ hoCat.homMk act = 𝟙 _)
    (adj : Bicategory.Adjunction ((readHom hX σ x z).obj (hoCat.mk l))
      ((readHom hX σ z x).obj (hoCat.mk g)))
    (ψ : (readHom hX σ x x).obj (hoCat.mk t) ≅
      (readHom hX σ x z).obj (hoCat.mk l) ≫ (readHom hX σ z x).obj (hoCat.mk g))
    (h : (readHom hX σ x z).map (hoCat.homMk act) = (readIso hX σ w' a' b' d').hom ≫
      ψ.hom ▷ (readHom hX σ x z).obj (hoCat.mk l) ≫ (α_ _ _ _).hom ≫
        (readHom hX σ x z).obj (hoCat.mk l) ◁ adj.counit ≫ (ρ_ _).hom)
    (hne : ¬ Subsingleton (End (hoCat.mk
      (X := (X.homSpace (objMap σ x) (objMap σ z)).homSpace (objMap (homSpaceMap σ x z) l)
        (objMap (homSpaceMap σ x z) l))
      ((X.homSpace (objMap σ x) (objMap σ z)).idHom (objMap (homSpaceMap σ x z) l)))))
    {y : (X.homSpace (objMap σ x) (objMap σ x)).Obj} (e : objMap (homSpaceMap σ x x) o = y) :
    ¬ IsZero (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap σ x x) e
      (rfl : objMap (homSpaceMap σ x x) t = _)) η)) := by
  subst e
  have hl' : hoCat.homMk (objMap (homSpaceMap (homSpaceMap σ x z) l v) lη) ≫
      hoCat.homMk (objMap (homSpaceMap (homSpaceMap σ x z) v l) act) = 𝟙 _ :=
    (congrArg₂ (· ≫ ·) (hoCat.map_map_homMk (homSpaceMap σ x z) lη)
      (hoCat.map_map_homMk (homSpaceMap σ x z) act)).symm.trans
      (((hoCat.map (homSpaceMap σ x z)).map_comp _ _).symm.trans
        ((congrArg (hoCat.map (homSpaceMap σ x z)).map hl).trans
          ((hoCat.map (homSpaceMap σ x z)).map_id _)))
  refine not_isZero_of_whiskered (isCompleteNFoldSegal_homSpace hX _ _)
    (readPoint hX σ w a b d) (readPoint hX σ w' a' b' d')
    (isEquivalence_whisker_read hX σ a' b' d' adj ψ h (readPoint hX σ w a b d))
    (objMap (homSpaceMap (compSpaceMap σ x x z) w w') u) ?_ ?_ ?_ hl' hne
  · exact (objMap_homSpaceMapOfEq_readPoint σ (compSpaceMap_comp_compFirst σ x x z) a a'
      _ _ u).trans (by rw [ua, homSpaceMapOfEq_rfl])
  · exact congrArg hoCat.mk ((objMap_homSpaceMapOfEq_readPoint σ
      (compSpaceMap_comp_compSecond σ x x z) b b' _ _ u).trans
        ((congrArg _ ub).trans (objMap_homSpaceMap_idHom _ _)))
  · exact (objMap_homSpaceMapOfEq_readPoint σ (compSpaceMap_comp_compComposite σ x x z) d d'
      _ _ u).trans (congrArg _ ud)

end Read

open AdjunctionCells

/-- An arrow between the witnesses at the two ends of the unit, followed by the left adjoint. -/
theorem exists_witnessArrow_leftUnit :
    ∃ (t t' : (adjunctionShape.compSpace one one two).Obj)
      (_ : witnessCell (K := op (zeroIndex 2)) t = rowCell unitLeft 0)
      (_ : witnessCell (K := op (zeroIndex 2)) t' = triCell 0 2 3 (by decide) (by decide))
      (a : objMap (adjunctionShape.compFirst one one two) t = adjunctionShape.idHom one)
      (b : objMap (adjunctionShape.compSecond one one two) t = left)
      (d : objMap (adjunctionShape.compComposite one one two) t = left)
      (a' : objMap (adjunctionShape.compFirst one one two) t' = letter)
      (b' : objMap (adjunctionShape.compSecond one one two) t' = left)
      (d' : objMap (adjunctionShape.compComposite one one two) t' = leftWord)
      (u : ((adjunctionShape.compSpace one one two).homSpace t t').Obj),
      objMap (homSpaceMapOfEq (adjunctionShape.compFirst one one two) a a') u = unit ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compSecond one one two) b b') u =
        (adjunctionShape.homSpace one two).idHom left ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compComposite one one two) d d') u = leftUnit := by
  obtain ⟨t, ct, a, b, d⟩ := exists_witness_oneLeft
  obtain ⟨t', ct', a', b', d'⟩ := exists_witness_letterLeft
  refine ⟨t, t', ct, ct', a, b, d, a', b', d', exists_witnessArrow (x := one) (y := one) (z := two)
    (unitLeft :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ct]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ct']; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    a a' b b' d d'
    (by
      rw [twoCell_unit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_idHom, homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_leftUnit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))⟩

variable {X : NUpleSimplicialSpace.{0} 3} (ρ : adjunctionShape ⟶ X)

/-- The class of the unit, read out of the identity. -/
abbrev unitClass {y : (X.homSpace (objMap ρ one) (objMap ρ one)).Obj}
    (e : objMap (homSpaceMap ρ one one) (adjunctionShape.idHom one) = y) :
    hoCat ((X.homSpace (objMap ρ one) (objMap ρ one)).homSpace y
      (objMap (homSpaceMap ρ one one) letter)) :=
  hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap ρ one one) e
    (rfl : objMap (homSpaceMap ρ one one) letter = _)) unit)

/-- **The unit is not zero** if the identity of the left adjoint is not. -/
theorem not_isZero_unitClass (hX : IsCompleteNFoldSegal X)
    {y : (X.homSpace (objMap ρ one) (objMap ρ one)).Obj}
    (e : objMap (homSpaceMap ρ one one) (adjunctionShape.idHom one) = y)
    (h : ¬ Subsingleton (End (hoCat.mk (X := (X.homSpace (objMap ρ one) (objMap ρ two)).homSpace
        (objMap (homSpaceMap ρ one two) left) (objMap (homSpaceMap ρ one two) left))
      ((X.homSpace (objMap ρ one) (objMap ρ two)).idHom
        (objMap (homSpaceMap ρ one two) left))))) :
    ¬ IsZero (unitClass ρ e) := by
  obtain ⟨t, t', -, ct', a, b, d, a', b', d', u, ua, ub, ud⟩ := exists_witnessArrow_leftUnit
  obtain ⟨adj, ψ, hψ⟩ := exists_adjunction_read hX ρ a' b' d' ct'
  with_reducible
    exact not_isZero_read hX ρ a b d a' b' d' ua ub ud leftUnit_comp_action adj ψ hψ h e

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Units of the part are units among the fibrant models. -/
theorem isUnitObj_fibrantGamma {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {x : (fibrantModel (E.part.obj (1 : ℕ))).Obj}
    (hx : IsEquivalentObj (fibrantModel (E.part.obj (1 : ℕ)))
      (objMap (toFibrantModel (E.part.obj (1 : ℕ))) u) x) :
    IsUnitObj (fibrantGamma E.part) x := by
  obtain ⟨-, z, hz⟩ := hu
  have hc := (isSymmetricMonoidalComplete_fibrantGamma E.part_complete).2 (1 : ℕ)
  refine ⟨(isSymmetricMonoidalComplete_fibrantGamma E.part_complete).1,
    objMap (toFibrantModel (E.part.obj (0 : ℕ))) z, ?_⟩
  have hn : objMap ((fibrantGamma E.part).map (SegalGamma.unitHom (1 : ℕ)))
      (objMap (toFibrantModel (E.part.obj (0 : ℕ))) z) =
    objMap (toFibrantModel (E.part.obj (1 : ℕ)))
      (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) z) :=
    (congrArg (fun f => objMap f z) ((toFibrantGamma E.part).naturality _)).symm
  rw [hn]
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1
      (isEquivalentObj_objMap (toFibrantModel (E.part.obj (1 : ℕ))) hz)).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hx))

/-- **The summand of the unit.** At a unit of the part the class of the unit of an adjunction whose
left adjoint is not zero has a split summand inclusion as a retract. -/
theorem exists_splitInclusion_unitClass
    (hX : IsCompleteNFoldSegal (fibrantModel (E.part.obj (1 : ℕ))))
    (av : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)))
    {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (hav : IsEquivalentObj (fibrantModel (E.part.obj (1 : ℕ)))
      (objMap (toFibrantModel (E.part.obj (1 : ℕ))) u) (objMap av one))
    (h : ¬ Subsingleton (End (hoCat.mk
      (X := ((fibrantModel (E.part.obj (1 : ℕ))).homSpace (objMap av one) (objMap av two)).homSpace
        (objMap (homSpaceMap av one two) left) (objMap (homSpaceMap av one two) left))
      (((fibrantModel (E.part.obj (1 : ℕ))).homSpace (objMap av one) (objMap av two)).idHom
        (objMap (homSpaceMap av one two) left))))) :
    ∃ y₀, IsSplitInclusion (n := 0)
        (isCompleteNFoldSegal_homSpace hX (objMap av one) (objMap av one)) y₀ ∧
      ∃ (i : y₀ ⟶ unitClass av (objMap_homSpaceMap_idHom av one))
        (r : unitClass av (objMap_homSpaceMap_idHom av one) ⟶ y₀), i ≫ r = 𝟙 y₀ := by
  obtain ⟨y₀, h₀, -, hir⟩ := E.fibrantPart.exists_summand (E.isUnitObj_fibrantGamma hu hav)
    (objMap (homSpaceMap av one one) letter) (unitClass av (objMap_homSpaceMap_idHom av one))
    (not_isZero_unitClass av hX (objMap_homSpaceMap_idHom av one) h)
  exact ⟨y₀, h₀, hir⟩

end FusEmbedding

end HigherFusion

end
