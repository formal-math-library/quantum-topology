/-
The chain map cut at the apex is, up to sign, the chain map of the third move.
-/
import Canon.Bridge.Proofs.BarNatan.StepEntry
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Bridge.Proofs.Export.LinkHom.ApexReduction
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.EntryLinear
import Canon.Lemmas.BarNatan.MovieLocalInverse
import Canon.Lemmas.BarNatan.MovieReidemeisterThreeSign
import Canon.Lemmas.BarNatan.TraceEulerKom

/-!
# The two cuts of a third move

By the rigidity of the bracket of a triangle the chain map cut at the apex is homotopic, up to
sign, to Bar-Natan's chain map, by a homotopy given by entries.  An arc diagram induces such a
homotopy between the composite diagrams, so inside any diagram the two cuts have one map up to
sign.

## Main results

* `BarNatan.exists_homotopyEntries_of_quotient_eq`: homotopies of bracket maps by entries;
* `BarNatan.OrientedPlanarArcCode.toKobUpToSign_actEntry_eq`: the induced maps;
* `ClarkMorrisonWalker.Triangle.exists_homotopyEntries_apexMap`: the two cuts.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace BarNatan

section Local

universe v u

/-- Chain maps of complexes identified with two others are homotopic if their classes agree. -/
theorem KomH.nonempty_homotopy_of_quotient_map_homMk_eq {C : Type u} [Category.{v} C]
    [Preadditive C] [Limits.HasZeroObject C] {K' K L L' : Kom C} {A B : CochainComplex C ℤ}
    (e₁ : K' = K) (eA : K.obj = A) (eB : L.obj = B) (e₂ : L = L') (c c' : A ⟶ B)
    (h : (KomH.quotient C).map (eqToHom e₁ ≫
        (ObjectProperty.homMk (eqToHom eA ≫ c ≫ eqToHom eB.symm) : K ⟶ L) ≫ eqToHom e₂) =
      (KomH.quotient C).map (eqToHom e₁ ≫
        (ObjectProperty.homMk (eqToHom eA ≫ c' ≫ eqToHom eB.symm) : K ⟶ L) ≫ eqToHom e₂)) :
    Nonempty (Homotopy c c') := by
  subst e₁ e₂ eA eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact Kom.nonempty_homotopy_of_quotient_map_eq h

variable {s : List Bool} {X Y : OrientedTangleDiagram s} {so : LinearOrder X.State}
  {so' : LinearOrder Y.State}
  {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}

/-- **Homotopic maps of brackets differ by entries.** -/
theorem exists_homotopyEntries_of_quotient_eq (hm : IsChainMap X Y m) (hm' : IsChainMap X Y m')
    (n : ℤ)
    (h : (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m) =
      n • (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m')) :
    ∃ k : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'),
      ∀ j : ℤ, ∀ a ∈ cubeLayer X.Crossing X.numNegative j,
        ∀ a' ∈ cubeLayer Y.Crossing Y.numNegative j,
        m a a' = ∑ b, cubeEdge X.cubeEdgeMap inferInstance a b ≫ k b a' +
          ∑ b', k a b' ≫ cubeEdge Y.cubeEdgeMap inferInstance b' a' + n • m' a a' := by
  have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
  have hY := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Y.toTangleDiagram
  let c := cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
    (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative inferInstance so'
    Y.numNegative m hm
  let c' := cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
    (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative inferInstance so'
    Y.numNegative m' hm'
  rw [bracketHom_eq X Y so so' m ⟨hX, hY, hm⟩, bracketHom_eq X Y so so' m' ⟨hX, hY, hm'⟩,
    ← KomH.quotient_map_eq_zsmul_of_homotopy _
      (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
      (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
      _ (n • c') c' n (Homotopy.refl _)] at h
  obtain ⟨H⟩ := KomH.nonempty_homotopy_of_quotient_map_homMk_eq _
    (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ c (n • c') h
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq (X := fun a => Cob3l.of (X.smoothing a))
    (Y := fun a => Cob3l.of (Y.smoothing a)) so X.numNegative so' Y.numNegative (fun j => j - 1)
    fun j => H.hom j (j - 1)
  exact ⟨k, fun j a ha a' ha' => entry_eq_of_homotopy H m (fun a a' => n • m' a a') k j rfl
    (cubeMatrix_zsmul n m' so X.numNegative j so' Y.numNegative j) hk ha ha'⟩

end Local

section Wire

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀}
  {f g k : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- A homotopy between entries in the hole, induced by the arc diagram. -/
theorem wireActEntry_eq_add_zsmul (n : ℤ)
    (hk : ∀ j : ℤ, ∀ b ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ b' ∈ cubeLayer L'.Crossing L'.numNegative j,
      f b b' = ∑ c, cubeEdge L.cubeEdgeMap inferInstance b c ≫ k c b' +
        ∑ c', k b c' ≫ cubeEdge L'.cubeEdgeMap inferInstance c' b' + n • g b b')
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State)
    (hh : cubeHeight a' + L.numNegative = cubeHeight a + L'.numNegative) :
    wireActEntry D hD f T ν ν' a a' =
      wireActEntry D hD (fun x y => ∑ b', k x b' ≫ cubeEdge L'.cubeEdgeMap inferInstance b' y +
          ∑ b, cubeEdge L.cubeEdgeMap inferInstance x b ≫ k b y) T ν ν' a a' +
        n • wireActEntry D hD g T ν ν' a a' := by
  by_cases ht : tailState T (D.pieceState (pieces L T) a) =
      tailState T (D.pieceState (pieces L' T) a')
  swap
  · rw [wireActEntry_eq_zero_of_ne D hD _ T ν ν' a a' ht,
      wireActEntry_eq_zero_of_ne D hD _ T ν ν' a a' ht,
      wireActEntry_eq_zero_of_ne D hD _ T ν ν' a a' ht, smul_zero, add_zero]
  rw [← wireActEntry_zsmul, ← wireActEntry_add]
  refine wireActEntry_congr D hD _ T ν ν' a a' ?_
  rw [D.cubeHeight_eq_sum_pieceState, D.cubeHeight_eq_sum_pieceState, Fin.sum_univ_succ,
    Fin.sum_univ_succ] at hh
  have ht' : ∀ l : Fin d, cubeHeight (D.pieceState (pieces L T) a l.succ) =
      cubeHeight (D.pieceState (pieces L' T) a' l.succ) := fun l =>
    congrArg cubeHeight (congrFun ht l)
  rw [Finset.sum_congr rfl fun l _ => ht' l] at hh
  refine (hk ((cubeHeight (headState T (D.pieceState (pieces L T) a)) : ℤ) - L.numNegative) _
    ((mem_cubeLayer_iff _ _ _).2 (by ring)) _ ((mem_cubeLayer_iff _ _ _).2 ?_)).trans
      (congrArg (· + _) (add_comm _ _))
  have : cubeHeight (headState T (D.pieceState (pieces L' T) a')) + L.numNegative =
      cubeHeight (headState T (D.pieceState (pieces L T) a)) + L'.numNegative := by
    change cubeHeight (D.pieceState (pieces L' T) a' 0) + _ = cubeHeight (D.pieceState (pieces L T) a 0) + _
    omega
  zify at this
  linarith

end Wire

namespace OrientedPlanarArcCode

open Canon.BarNatan (toKobUpToSign)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  {f g k : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

set_option maxHeartbeats 1600000 in
/-- **Entries that differ by a homotopy in the hole induce one map up to sign.** -/
theorem toKobUpToSign_actEntry_eq (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hk : ∀ j : ℤ, ∀ b ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ b' ∈ cubeLayer L'.Crossing L'.numNegative j,
      f b b' = ∑ c, cubeEdge L.cubeEdgeMap inferInstance b c ≫ k c b' +
        ∑ c', k b c' ≫ cubeEdge L'.cubeEdgeMap inferInstance c' b' + n • g b b')
    (hf : IsChainMap L L' f) (hg : IsChainMap L L' g)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    (toKobUpToSign ℤ).map (komToUndotted.map
        (bracketMap _ _ so so' (D.actEntry f T J ν hJ J' ν' hJ')
          (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf))) =
      (toKobUpToSign ℤ).map (komToUndotted.map
        (bracketMap _ _ so so' (D.actEntry g T J ν hJ J' ν' hJ')
          (D.isChainMap_actEntry g T J ν hJ J' ν' hJ' hg))) := by
  have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L T) J ν hJ).toTangleDiagram
  have hY := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram
  have hq := quotient_map_bracketHom_eq_zsmul _ _ so so' (D.actEntry f T J ν hJ J' ν' hJ')
    (D.actEntry g T J ν hJ J' ν' hJ') hX hY (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf)
    (D.isChainMap_actEntry g T J ν hJ J' ν' hJ' hg) n
    (cubeHomotopy (D.actEntry f T J ν hJ J' ν' hJ')
      (fun a a' => n • D.actEntry g T J ν hJ J' ν' hJ' a a')
      (D.actEntry k T J ν hJ J' ν' hJ') (fun _ => rfl)
      (fun j => (congrArg (n • ·) (cubeComplexHom_f _ _ _ _ _ _ _ _ _ _ j)).trans
        (cubeMatrix_zsmul n _ so _ j so' _ j)) fun j a ha a' ha' => ?_)
  · rw [← bracketMap_eq_bracketHom _ _ _ _ _ (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf),
      ← bracketMap_eq_bracketHom _ _ _ _ _ (D.isChainMap_actEntry g T J ν hJ J' ν' hJ' hg),
      ← KomH.quotient_map_zsmul] at hq
    obtain ⟨H⟩ := Kom.nonempty_homotopy_of_quotient_map_eq hq
    rw [toKobUpToSign_map_eq_iff]
    rcases hn with rfl | rfl
    · left
      rw [one_smul] at H
      exact (nonempty_homotopy_komToUndotted_iff _ _).2 ⟨H⟩
    · right
      rw [neg_one_zsmul] at H
      rw [← Functor.map_neg]
      exact (nonempty_homotopy_komToUndotted_iff _ _).2 ⟨H⟩
  · have hh' : cubeHeight a' + L.numNegative = cubeHeight a + L'.numNegative := by
      rw [D.numNegative_composite_withActive T J ν hJ, mem_cubeLayer_iff] at ha
      rw [D.numNegative_composite_withActive T J' ν' hJ', mem_cubeLayer_iff] at ha'
      push_cast at ha ha'
      zify
      linarith
    have hr := sum_wireActEntry_comp_cubeEdge_add D.toPlanarArcCode.toArcDiagram
      D.toPlanarArcCode.isRegions.1 k T ν ν' a a' hh'
    have e₁ : D.actEntry k T J ν hJ J' ν' hJ' =
        wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 k T ν ν' :=
      funext fun x => funext fun y => D.actEntry_eq k T J ν hJ J' ν' hJ' x y
    rw [D.actEntry_eq f T J ν hJ J' ν' hJ' a a', D.actEntry_eq g T J ν hJ J' ν' hJ' a a', e₁]
    have key := wireActEntry_eq_add_zsmul D.toPlanarArcCode.toArcDiagram
      D.toPlanarArcCode.isRegions.1 (f := f) (g := g) (k := k) T ν ν' n hk a a' hh'
    rw [← hr, add_comm (Finset.sum _ _) (Finset.sum _ _)] at key
    exact key

end OrientedPlanarArcCode

end BarNatan

namespace ClarkMorrisonWalker.Triangle

open BarNatan
open BarNatan.OrientedTangleDiagram (triangle triangle')

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- The map cut at the apex is a chain map. -/
theorem isChainMap_apexMap : IsChainMap (triangle h a b c) (triangle' h a b c) (apexMap h) := by
  intro j s _ t _
  have e := congrFun (congrFun (isMatReduction_apex h).comm_hom s) t
  rw [Mat_.comp_apply, Mat_.comp_apply] at e
  exact e.symm

/-- **The two cuts differ by a homotopy, up to sign.** -/
theorem exists_homotopyEntries_apexMap :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∃ k : ∀ (s : (triangle h a b c).State)
        (t : (triangle' h a b c).State),
        Cob3l.of ((triangle h a b c).smoothing s) ⟶ Cob3l.of ((triangle' h a b c).smoothing t),
      ∀ j : ℤ,
      ∀ s ∈ cubeLayer (triangle h a b c).Crossing (triangle h a b c).numNegative j,
      ∀ t ∈ cubeLayer (triangle' h a b c).Crossing (triangle' h a b c).numNegative j,
      apexMap h s t =
        ∑ u, cubeEdge (triangle h a b c).cubeEdgeMap inferInstance s u ≫ k u t +
          ∑ u', k s u' ≫ cubeEdge (triangle' h a b c).cubeEdgeMap inferInstance u' t +
          n • (LocalStep.r3 h a b c).entry s t := by
  obtain ⟨F, hF⟩ := exists_localEquiv_triangle h (triangle h a b c) (triangle' h a b c) rfl rfl
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h (triangle h a b c)
    (triangle' h a b c) rfl rfl
  have hp : (triangle h a b c).numPositive = (triangle' h a b c).numPositive := by
    have h1 := (triangle h a b c).numPositive_add_numNegative
    have h2 := (triangle' h a b c).numPositive_add_numNegative
    have h3 : (triangle h a b c).numCrossings = 3 := rfl
    have h4 : (triangle' h a b c).numCrossings = 3 := rfl
    omega
  have e0 : (((triangle' h a b c).numNegative : ℕ) : ℤ) - (triangle h a b c).numNegative = 0 := by
    rw [hn]
    exact sub_self _
  have hw : (((triangle h a b c).numPositive : ℕ) : ℤ) - (triangle h a b c).numNegative =
      (triangle' h a b c).numPositive - (triangle' h a b c).numNegative := by
    rw [hn, hp]
  let E : LocalEquiv (triangle h a b c) (triangle' h a b c) :=
    LocalEquiv.ofMatReduction (e0.symm ▸ isMatReduction_apex h) hw
  let so : LinearOrder (triangle h a b c).State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder (triangle' h a b c).State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hentry : F.entry = (LocalStep.r3 h a b c).entry := eq_of_heq hF
  rcases map_bracketHom_eq_or_eq_neg_of_triangle h rfl rfl so so' E.degree
      (E.isIso_bracketHom so so') F.degree (F.isIso_bracketHom so so') with e | e
  · exact ⟨1, .inl rfl, exists_homotopyEntries_of_quotient_eq (isChainMap_apexMap h a b c)
      (hentry ▸ F.comm) 1 (e.trans (Eq.trans (by rw [hentry]) (one_smul ℤ _).symm))⟩
  · exact ⟨-1, .inr rfl, exists_homotopyEntries_of_quotient_eq (isChainMap_apexMap h a b c)
      (hentry ▸ F.comm) (-1) (e.trans (Eq.trans (by rw [hentry]) (neg_one_zsmul _).symm))⟩

end ClarkMorrisonWalker.Triangle
