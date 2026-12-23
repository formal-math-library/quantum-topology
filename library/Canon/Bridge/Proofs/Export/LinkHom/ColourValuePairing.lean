/-
The colour value of cobordisms as the pairing of colour cycles.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ColourEntries
import Canon.Bridge.Proofs.Export.LinkHom.OlderComparisons
import Canon.Export.LinkHom.ColourValue
import Canon.Export.LinkHom.LiftOfValueOne
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Forced

/-!
# The colour value as a pairing

The value of a combination of cobordisms between coloured smoothings is the colour value of its
class among the undotted cobordisms. So it depends on the class alone, and between the oriented
resolutions of two canonical colourings it is the pairing of their colour cycles.

## Main results

* `Canon.BarNatan.undottedColour_relabel`: renamed circles keep the value.
* `Export.colourValue_eq_undottedColour`: the value is that of the class.
* `Export.colourValue_eq_colourPairing`: between oriented resolutions it is the pairing.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.BarNatan

/-- A renaming cylinder between renamed colours has value one. -/
theorem undottedColour_relabelIso_hom {S T : Smoothing 0} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (y : T.Circle → Bool) :
    undottedColour (X := ⟨S⟩) (Y := ⟨T⟩) (y ∘ ε) y Fin.elim0
      (UndottedCob.relabelIso (k := ℤ) ε hm).hom = 1 := by
  classical
  refine (undottedColour_ofCobordism (Cobordism.relabel ε hm) (UndottedCob.isUndotted_relabel ε hm)
    (y ∘ ε) y Fin.elim0).trans (Multiset.prod_eq_one fun v hv => ?_)
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hv
  rw [Cobordism.relabel_components] at hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  have weight : ∀ b, colourWeight b 0 = 1 := by simp [colourWeight]
  rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hq
  · rw [componentColourValue_of_mem _
      (Finset.mem_image.2 ⟨Sum.inl z, Finset.mem_insert_self _ _, rfl⟩), if_pos]
    · exact weight _
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      simp only [Cobordism.cylinder, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl
  · exact z.elim0

/-- Renaming circles with their colours keeps the value. -/
theorem undottedColour_relabel {S S' T T' : Smoothing 0} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (ε' : S'.Circle ≃ T'.Circle) (hm' : T'.matching = S'.matching)
    (u : (⟨S⟩ : UndottedCob ℤ 0) ⟶ ⟨S'⟩) (x : T.Circle → Bool) (y : T'.Circle → Bool) :
    undottedColour (X := ⟨T⟩) (Y := ⟨T'⟩) x y Fin.elim0
      ((UndottedCob.relabelIso ε hm).inv ≫ u ≫ (UndottedCob.relabelIso ε' hm').hom) =
    undottedColour (X := ⟨S⟩) (Y := ⟨S'⟩) (x ∘ ε) (y ∘ ε') Fin.elim0 u := by
  rw [undottedColour_comp, Finset.sum_eq_single (x ∘ ε)]
  · have h := undottedColour_relabelIso_hom ε.symm hm.symm (x ∘ ε)
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
    refine (congrArg₂ (· * ·) h ?_).trans (one_mul _)
    rw [undottedColour_comp, Finset.sum_eq_single (y ∘ ε')]
    · exact (congrArg (_ * ·) (undottedColour_relabelIso_hom ε' hm' y)).trans (mul_one _)
    · exact fun z _ hz => mul_eq_zero_of_right _
        (by_contra fun h => hz (eq_comp_of_undottedColour_relabel_ne_zero ε' hm' h))
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine fun z _ hz => mul_eq_zero_of_left (by_contra fun h => hz ?_) _
    rw [eq_comp_of_undottedColour_relabel_ne_zero ε.symm hm.symm h]
    simp [Function.comp_assoc]
  · exact fun h => absurd (Finset.mem_univ _) h

end Canon.BarNatan

namespace Export

open BarNatan
open ClarkMorrisonWalker (CodePoint codePoint)
open Canon.BarNatan (cobordismColour undottedColour colourPairing)

variable {O O' : Smoothing 0}

/-- The value of a cobordism is that of the same cobordism among those with dots. -/
theorem cobordismValue_eq_cobordismColour (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (C : Cobordism O O') :
    cobordismValue x y C = cobordismColour (otherCob C) x y Fin.elim0 := by
  classical
  rw [cobordismValue, cobordismColour, otherCob_components, Canon.BarNatan.colourValue_add,
    Canon.BarNatan.colourValue, Canon.BarNatan.colourValue, Cobordism.otherOpen,
    Cobordism.otherClosed, Multiset.map_map, Multiset.map_map]
  congr 1
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun K _ => ?_)
    have hd : partWeight O O' (K.sup C.genus) K =
        2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - ((K.image (portAtom O O')).card : ℤ) := by
      rw [partWeight, circleCount_eq_card, pointCount_eq_zero,
        Finset.card_image_of_injective _ (portAtom O O').injective]
      simp
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      (show _ = Canon.BarNatan.componentColourValue _ (C.otherPiece K) from rfl)
    refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ (congrArg (colourPower b) hd) rfl
    refine Iff.trans (forall₂_congr fun p _ => ?_) Finset.forall_mem_image.symm
    rcases p with i | l | l
    · exact i.elim0
    all_goals exact Iff.rfl
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun g _ => ?_)
    simp [Canon.BarNatan.componentColourValue, surfacePiece, Canon.BarNatan.colourWeight,
      colourPower, add_comm]
    rfl

/-- **The value is that of the class.** -/
theorem colourValue_eq_undottedColour (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (z : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    colourValue x y z = undottedColour (X := toUndotted.obj (Cob3l.of O))
      (Y := toUndotted.obj (Cob3l.of O')) x y Fin.elim0
      (toUndotted.map ((Cob3l.quotient 0).map z)) := by
  let F : (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ GaussianInt :=
    (undottedColour (X := toUndotted.obj (Cob3l.of O)) (Y := toUndotted.obj (Cob3l.of O'))
      x y Fin.elim0).comp freeToUndotted.mapAddHom
  suffices h : ∀ w : Cobordism O O' →₀ ℤ, colourValue x y w = F w from h z
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact Finsupp.sum_zero_index.trans (map_zero F).symm
  | add a b ha hb =>
    show (a + b).sum (fun C r => r • cobordismValue x y C) = _
    exact ((Finsupp.sum_add_index' (h := fun C r => r • cobordismValue x y C)
      (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)).trans
      (congrArg₂ (· + ·) ha hb)).trans (map_add F a b).symm
  | single C r =>
    have h : (Finsupp.single C r : Cob3.freeOf O ⟶ Cob3.freeOf O') = r • Cob3.freeMk C :=
      (Finsupp.smul_single_one C r).symm
    show (Finsupp.single C r).sum (fun C r => r • cobordismValue x y C) = _
    refine (Finsupp.sum_single_index (h := fun C r => r • cobordismValue x y C)
      (zero_smul ℤ (cobordismValue x y C))).trans ?_
    refine Eq.trans ?_ ((congrArg F h).trans (map_zsmul F r _)).symm
    refine congrArg (r • ·) ?_
    refine (cobordismValue_eq_cobordismColour x y C).trans ?_
    show _ = Canon.BarNatan.colourHom x y Fin.elim0 (freeToUndotted.map (Cob3.freeMk C)).1
    rw [freeToUndotted_map_freeMk, Canon.BarNatan.colourHom_localClass]

variable {X Y : OrientedTangleDiagram []}

/-- The colour of a circle of a coloured state is that of its circle in the code. -/
theorem loopColour_eq_circleValue (hD : X.linkTangle.IsPlanar) (s : X.State)
    (k : CodePoint X.toCode → Bool)
    (hB : Canon.LinkHomology.IsColoured X.linkCode (X.stateSet s)
      fun p => k (codePoint X p)) :
    loopColour X s k = Canon.LinkHomology.circleValue hD (X.stateSet s)
      (fun p => k (codePoint X p)) ∘ X.loopCircleEquiv hD s := by
  classical
  funext l
  obtain ⟨p, hp⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD
    (X.loopCircleEquiv hD s l)
  show loopColour X s k l = _
  rw [Function.comp_apply, ← hp, hB.circleValue_closedCircleOf p, loopColour, Bool.eq_iff_iff,
    decide_eq_true_iff]
  refine ⟨fun h => h _ ((X.loopCircleEquiv hD s).injective ?_), fun h q hq => ?_⟩
  · rw [loopCircleEquiv_loopThrough hD, Equiv.symm_apply_apply, hp]
  · rw [← h]
    refine (congrArg k ((codePoint X).apply_symm_apply q)).symm.trans
      (hB.eq_of_closedCircleOf_eq (hD := hD) ?_)
    rw [hp, ← hq, loopCircleEquiv_loopThrough hD]

/-- **Between oriented resolutions the value is the pairing.** For a map of brackets whose entry
between the oriented states is the class of `z`, the value of `z` between the colours of two
canonical colourings is the pairing of their colour cycles at the map. -/
theorem colourValue_eq_colourPairing {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    {k : CodePoint X.toCode → Bool} {k' : CodePoint Y.toCode → Bool}
    (hk : Canon.LinkHomology.IsCanonicalColour X.linkCode
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1
      fun p => k (codePoint X p))
    (hk' : Canon.LinkHomology.IsCanonicalColour Y.linkCode
      (Canon.VirtualTangleDiagram.ofLinkDiagram Y.linkCode).orientedLayer.1
      fun p => k' (codePoint Y p))
    (f : X.linkTangle.bracket ℤ hX ⟶ Y.linkTangle.bracket ℤ hY)
    (z : Cob3.freeOf (X.smoothing (X.toCode.1.orientedState X.toCode.2)) ⟶
      Cob3.freeOf (Y.smoothing (Y.toCode.1.orientedState Y.toCode.2)))
    (hz : ∀ hs ht,
      f.f 0 (⟨X.stateSet (X.toCode.1.orientedState X.toCode.2), hs⟩ : X.linkTangle.Layer 0)
          (⟨Y.stateSet (Y.toCode.1.orientedState Y.toCode.2), ht⟩ : Y.linkTangle.Layer 0) =
        OrientedTangleDiagram.codeEntry hX hY ((Cob3l.quotient 0).map z)) :
    colourValue (loopColour X (X.toCode.1.orientedState X.toCode.2) k)
        (loopColour Y (Y.toCode.1.orientedState Y.toCode.2) k') z =
      colourPairing (hk.colourCycle hX) (hk'.colourCycle hY) f := by
  have key : ∀ (B : X.linkTangle.Layer 0) (B' : Y.linkTangle.Layer 0)
      (hk : Canon.LinkHomology.IsCanonicalColour X.linkCode B.1 fun p => k (codePoint X p))
      (hk' : Canon.LinkHomology.IsCanonicalColour Y.linkCode B'.1 fun p => k' (codePoint Y p)),
      B.1 = X.stateSet (X.toCode.1.orientedState X.toCode.2) →
      B'.1 = Y.stateSet (Y.toCode.1.orientedState Y.toCode.2) →
      colourValue (loopColour X (X.toCode.1.orientedState X.toCode.2) k)
          (loopColour Y (Y.toCode.1.orientedState Y.toCode.2) k') z =
        colourPairing (hk.colourCycle hX) (hk'.colourCycle hY) f := by
    rintro ⟨B, hB⟩ ⟨B', hB'⟩ hk hk' (rfl : B = _) (rfl : B' = _)
    refine Eq.trans ?_ (congrArg (undottedColour
      (Canon.LinkHomology.circleValue hX _ fun p => k (codePoint X p))
      (Canon.LinkHomology.circleValue hY _ fun p => k' (codePoint Y p)) Fin.elim0)
      (hz hB hB')).symm
    rw [colourValue_eq_undottedColour, loopColour_eq_circleValue hX _ k hk.toIsColoured,
      loopColour_eq_circleValue hY _ k' hk'.toIsColoured]
    exact (Canon.BarNatan.undottedColour_relabel _ _ _ _ _ _ _).symm
  exact key _ _ hk hk' stateSet_orientedState_eq.symm stateSet_orientedState_eq.symm

end Export

end
