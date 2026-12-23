/-
The chain map of a step read on the codes of the two diagrams.
-/
import Canon.Bridge.Proofs.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketMap
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# The entries of a chain map read on codes

A chain map between the brackets of two link diagrams with given entries becomes, on the brackets
of the codes, the chain map with the same entries moved along the isomorphisms of the smoothings.

## Main results

* `BarNatan.OrientedTangleDiagram.codeEntry`: an entry moved to the codes;
* `BarNatan.OrientedTangleDiagram.chainEntry_codeMap`: the entries of a map moved to the codes.
-/

namespace CategoryTheory.Mat_

variable {C : Type*} [Category C] [Preadditive C]

/-- An entry of a matrix conjugated by two matrices that are diagonal along injective listings of
their summands. -/
theorem inv_comp_comp_apply {M M' N N' : Mat_ C} (g : M ≅ M') (g' : N ⟶ N') (φ : M ⟶ N)
    {e : M.ι → M'.ι} {e' : N.ι → N'.ι} (he' : Function.Injective e')
    {F : ∀ a, M.X a ≅ M'.X (e a)} {F' : ∀ b, N.X b ⟶ N'.X (e' b)}
    (hg : ∀ a, g.hom a (e a) = (F a).hom) (hg0 : ∀ a j, j ≠ e a → g.hom a j = 0)
    (hg' : ∀ b, g' b (e' b) = F' b) (hg0' : ∀ b j, j ≠ e' b → g' b j = 0) (a : M.ι) (b : N.ι) :
    (g.inv ≫ φ ≫ g') (e a) (e' b) = (F a).inv ≫ φ a b ≫ F' b := by
  have h : g.hom ≫ (g.inv ≫ φ ≫ g') = φ ≫ g' := by simp
  generalize g.inv ≫ φ ≫ g' = ψ at h ⊢
  have hab := congrFun (congrFun h a) (e' b)
  rw [comp_apply, comp_apply, Finset.sum_eq_single (e a)
      (fun j _ hj => by rw [hg0 a j hj, Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single b
      (fun z _ hz => by rw [hg0' z _ fun h => hz (he' h).symm, Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ _) h), hg, hg'] at hab
  rw [← hab, Iso.inv_hom_id_assoc]

end CategoryTheory.Mat_

namespace BarNatan.OrientedTangleDiagram

open CategoryTheory
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)

/-- A morphism between two smoothings, read between the smoothings of the states of the codes. -/
noncomputable def codeEntry {s : X.State} {t : Y.State}
    (f : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t)) :
    (⟨stateSmoothing hX (X.stateSet s)⟩ : Canon.BarNatan.UndottedCob ℤ 0) ⟶
      ⟨stateSmoothing hY (Y.stateSet t)⟩ :=
  (X.smoothingIso hX s).inv ≫ toUndotted.map f ≫ (Y.smoothingIso hY t).hom

theorem codeEntry_zero {s : X.State} {t : Y.State} :
    codeEntry hX hY (0 : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t)) = 0 := by
  simp [codeEntry]

/-- A multiple of an entry is read as that multiple. -/
theorem codeEntry_zsmul {s : X.State} {t : Y.State} (n : ℤ)
    (f : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t)) :
    codeEntry hX hY (n • f) = n • codeEntry hX hY f := by
  simp only [codeEntry, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

variable (so : LinearOrder X.State) (so' : LinearOrder Y.State)

/-- A chain map between the brackets of two diagrams, read on the brackets of their codes. -/
noncomputable def codeMap (φ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')) :
    X.linkTangle.bracket ℤ hX ⟶ Y.linkTangle.bracket ℤ hY :=
  (X.bracketIso hX so).inv ≫ komToUndotted.map φ ≫ (Y.bracketIso hY so').hom

variable {so so'}

/-- The entry of a map on the codes between the sets of two listed states. -/
theorem codeMap_f (φ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')) (r : ℤ)
    (a : Fin (cubeLayer X.Crossing X.numNegative r).card)
    (b : Fin (cubeLayer Y.Crossing Y.numNegative r).card) :
    (codeMap hX hY so so' φ).f r (X.columnEquiv so r a) (Y.columnEquiv so' r b) =
      codeEntry hX hY (s := cubeVertex so X.numNegative r a)
        (t := cubeVertex so' Y.numNegative r b) (φ.hom.f r a b) := by
  exact Mat_.inv_comp_comp_apply (HomologicalComplex.Hom.isoApp (X.bracketIso hX so) r)
    ((Y.bracketIso hY so').hom.f r) ((komToUndotted.map φ).f r) (Y.columnEquiv so' r).injective
    (X.bracketIso_hom_f hX so r) (X.bracketIso_hom_f_ne hX so r)
    (Y.bracketIso_hom_f hY so' r) (Y.bracketIso_hom_f_ne hY so' r) a b

/-- A chain map with given entries has, on the codes, those entries moved to the codes. -/
theorem chainEntry_codeMap
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m)
    {E : ∀ (B : Finset (Fin X.numCrossings)) (B' : Finset (Fin Y.numCrossings)),
      Canon.LinkHomology.StateHom ℤ (D := X.linkCode) (D' := Y.linkCode) hX hY B B'}
    (hE : ∀ s t, E (X.stateSet s) (Y.stateSet t) = codeEntry hX hY (m s t))
    (r : ℤ) (B : X.linkTangle.Layer r) (B' : Y.linkTangle.Layer r) :
    Canon.LinkHomology.chainEntry ℤ hX hY (codeMap hX hY so so' (bracketMap X Y so so' m hm))
      r B B' = E (Canon.LinkHomology.layerState B) (Canon.LinkHomology.layerState B') := by
  obtain ⟨a, rfl⟩ := (X.columnEquiv so r).surjective B
  obtain ⟨b, rfl⟩ := (Y.columnEquiv so' r).surjective B'
  refine (codeMap_f hX hY _ r a b).trans (Eq.trans ?_ (hE _ _).symm)
  refine congrArg (codeEntry hX hY) ?_
  have key : ∀ {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (h : M = M) (h' : N = N) (i : M.ι) (j : N.ι),
      (eqToHom h ≫ f ≫ eqToHom h') i j = f i j := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrFun (congrFun (bracketMap_hom_f X Y so so' m hm r) a) b).trans
    (key (M := cubeObj (fun t => Cob3l.of (X.smoothing t)) so X.numNegative r)
      (N := cubeObj (fun t => Cob3l.of (Y.smoothing t)) so' Y.numNegative r)
      (cubeMatrix m so X.numNegative r so' Y.numNegative r) rfl rfl a b)

end BarNatan.OrientedTangleDiagram
