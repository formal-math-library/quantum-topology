/-
Whiskering that reflects invertible arrows between arrows reflects invertible classes of arrows
with adjoints.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageCells
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerConservative
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness

/-!
# Reflection of invertible classes by whiskering

Let whiskering by a fixed arrow at two pairs reflect invertible arrows between arrows. If an arrow
with an adjoint composes with an invertible one to an invertible class, then its class is
invertible: the adjunction lifts to the pairs, its image in the composites has invertible unit
and counit, and so has, by reflection, its image in the second factors.

* `HigherFusion.CompSpan.isIso_homMk_of_isIso_comp`: the theorem.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability
  BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace HigherFusion

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D}
  (hD : IsCompleteNFoldSegal D)

include hD in
/-- An arrow between pairs that is invertible on the first factors and on the composites has
equal classes at its ends on the second factors, when whiskering reflects isomorphisms. -/
theorem map_homMk_eq_of_isIso {a : A.Obj} {b : B.Obj} {d : D.Obj} (τ : s.Point a b d)
    (hW : (s.whiskerFst τ τ (hoCat.mk (A.idHom a))).ReflectsIsomorphisms)
    {p q : hoCat (s.apex.homSpace τ.pt τ.pt)} (m : p ⟶ q)
    (hp : IsIso ((hoCat.map s.first).map (hoCat.homMk p.as)))
    (hα : IsIso ((hoCat.map (homSpaceMap s.first τ.pt τ.pt)).map m))
    (hγ : IsIso ((hoCat.map (homSpaceMap s.third τ.pt τ.pt)).map m)) :
    (hoCat.map s.second).map (hoCat.homMk p.as) = (hoCat.map s.second).map (hoCat.homMk q.as) := by
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  let h := s.isPairSpan.homSpace t t
  let α := hoCat.map (homSpaceMap s.first t t)
  let β := hoCat.map (homSpaceMap s.second t t)
  let G := spanComp h (homSpaceMap s.third t t)
  let κ := spanCompIso h (homSpaceMap s.third t t)
  let τ : s.Point (objMap s.first t) (objMap s.second t) (objMap s.third t) := ⟨t, rfl, rfl, rfl⟩
  have hid : ∀ {Y : NUpleSimplicialSpace.{v} (n + 2)} (z : Y.Obj),
      IsIso (hoCat.homMk (hoCat.mk (Y.idHom z)).as) :=
    fun z => (hoCat.homMk_idHom z).symm ▸ (inferInstance : IsIso (𝟙 (hoCat.mk z)))
  have hp₁ : IsIso (hoCat.homMk (α.obj p).as) := by
    rw [show (hoCat.map s.first).map (hoCat.homMk p.as) = hoCat.homMk (α.obj p).as from
      hoCat.map_map_homMk s.first p.as] at hp
    exact hp
  have hW' : (s.whiskerFst τ τ (α.obj p)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_whiskerFst_change hD τ τ τ τ (hid _) hp₁ (hid _) (hid _) (hid _) hW
  have hG : IsIso (G.map (Prod.mkHom (α.map m) (β.map m))) := by
    have e := κ.hom.naturality m
    rw [← IsIso.eq_comp_inv] at e
    change IsIso ((Functor.prod' α β ⋙ G).map m)
    rw [e]
    infer_instance
  have hβ : IsIso ((s.whiskerFst τ τ (α.obj p)).map (β.map m)) := by
    change IsIso (G.map (Prod.mkHom (𝟙 (α.obj p)) (β.map m)))
    have e : Prod.mkHom (𝟙 (α.obj p)) (β.map m) = Prod.mkHom (α.map m) (β.map m) ≫
        Prod.mkHom (inv (α.map m)) (𝟙 (β.obj q)) :=
      Prod.ext (IsIso.hom_inv_id _).symm (Category.comp_id _).symm
    have : IsIso (Prod.mkHom (inv (α.map m)) (𝟙 (β.obj q))) :=
      (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    rw [e, G.map_comp]
    infer_instance
  have : IsIso (β.map m) := isIso_of_reflects_iso _ (s.whiskerFst τ τ (α.obj p))
  exact (hoCat.map_map_homMk s.second p.as).trans ((homMk_eq_of_iso s.isPairSpan.snd_complete
    (@asIso _ _ _ _ (β.map m) this)).trans (hoCat.map_map_homMk s.second q.as).symm)

include hD in
/-- An arrow between pairs, seen in the bicategory of 1-cells, gives that equality when its
images are invertible there. -/
theorem map_homMk_eq_of_isIso_map₂ {a : A.Obj} {b : B.Obj} {d : D.Obj} (τ : s.Point a b d)
    (hW : (s.whiskerFst τ τ (hoCat.mk (A.idHom a))).ReflectsIsomorphisms)
    (hP : IsCompleteNFoldSegal s.apex) {p q : hoCat (s.apex.homSpace τ.pt τ.pt)}
    {V V' : markedObj hP τ.pt ⟶ markedObj hP τ.pt} (i : (markedHom hP τ.pt τ.pt).obj p ≅ V)
    (j : (markedHom hP τ.pt τ.pt).obj q ≅ V') (η : V ⟶ V')
    (hp : IsIso ((hoCat.map s.first).map (hoCat.homMk p.as)))
    (hα : IsIso ((cellsPseudofunctor hP.1.1 s.isPairSpan.fst_complete.1.1 s.first).map₂ η))
    (hγ : IsIso ((cellsPseudofunctor hP.1.1 hD.1.1 s.third).map₂ η)) :
    (hoCat.map s.second).map (hoCat.homMk p.as) = (hoCat.map s.second).map (hoCat.homMk q.as) := by
  have := full_markedHom hP τ.pt τ.pt
  obtain ⟨m, hm⟩ := (markedHom hP τ.pt τ.pt).map_surjective (i.hom ≫ η ≫ j.inv)
  have key : ∀ {C : NUpleSimplicialSpace.{v} (n + 2)} (hC : IsCompleteNFoldSegal C)
      (γ : s.apex ⟶ C), IsIso ((cellsPseudofunctor hP.1.1 hC.1.1 γ).map₂ η) →
      IsIso ((hoCat.map (homSpaceMap γ τ.pt τ.pt)).map m) := fun hC γ h => by
    rw [← isIso_map₂_markedHom_iff hP hC γ m, hm]
    let F := (cellsPseudofunctor hP.1.1 hC.1.1 γ).mapFunctor (markedObj hP τ.pt) (markedObj hP τ.pt)
    have : IsIso (F.map η) := h
    change IsIso (F.map (i.hom ≫ η ≫ j.inv))
    rw [F.map_comp, F.map_comp]
    infer_instance
  exact map_homMk_eq_of_isIso hD τ hW m hp
    (key s.isPairSpan.fst_complete _ hα) (key hD _ hγ)

include hD in
/-- **An arrow with an adjoint whose composite with an invertible one is invertible is
invertible**, when whiskering reflects invertible arrows between arrows. -/
theorem isIso_homMk_of_isIso_comp {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}
    (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (hW : (s.whiskerFst τ τ (hoCat.mk (A.idHom a))).ReflectsIsomorphisms)
    (hW' : (s.whiskerFst τ' τ' (hoCat.mk (A.idHom a'))).ReflectsIsomorphisms)
    {k : hoCat (A.homSpace a a')} {l : hoCat (B.homSpace b b')}
    (hk : IsIso (hoCat.homMk k.as)) {ψ : hoCat.mk b' ⟶ hoCat.mk b}
    (hl : IsAdjointPair s.isPairSpan.snd_complete (hoCat.homMk l.as) ψ)
    (h : IsIso (hoCat.homMk ((s.comp τ τ').obj (k, l)).as)) : IsIso (hoCat.homMk l.as) := by
  have hA := s.isPairSpan.fst_complete
  have hB := s.isPairSpan.snd_complete
  have hP := isCompleteNFoldSegal_apex s.isPairSpan
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (inv (hoCat.homMk k.as))
  obtain ⟨l', hl'⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ψ
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_witness_arrowComp s.isPairSpan τ τ' k l
  obtain ⟨w, hw₁, hw₂, -⟩ :=
    exists_witness_arrowComp s.isPairSpan τ' τ (hoCat.mk k') (hoCat.mk l')
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  obtain ⟨t', rfl, rfl, rfl⟩ := τ'
  -- an adjunction of the two lifts
  rw [homSpaceMapOfEq_rfl] at hu₁ hu₂ hu₃ hw₁ hw₂
  obtain ⟨a₁, b₁, ha₁, hb₁, ⟨Aα⟩⟩ := isAdjointPair_congr hu₁ (hw₁.trans hk')
    (isAdjointPair_of_isIso hA (hoCat.homMk k.as))
  obtain ⟨a₂, b₂, ha₂, hb₂, ⟨Aβ⟩⟩ := isAdjointPair_congr hu₂ (hw₂.trans hl') hl
  obtain ⟨ia⟩ := nonempty_iso_of_homMk_eq hA ha₁
  obtain ⟨ib⟩ := nonempty_iso_of_homMk_eq hA hb₁
  obtain ⟨ia'⟩ := nonempty_iso_of_homMk_eq hB ha₂
  obtain ⟨ib'⟩ := nonempty_iso_of_homMk_eq hB hb₂
  obtain ⟨Rα⟩ := nonempty_adjunction_of_π₀_eq
    (hrows := isSegalSpace_oneCells_row hA.1.1) (hcols := isSegalSpace_oneCells_column hA.1.1)
    (f' := (cellsPseudofunctor hP.1.1 hA.1.1 s.first).map ((markedHom hP t t').obj (hoCat.mk u)))
    (g' := (cellsPseudofunctor hP.1.1 hA.1.1 s.first).map ((markedHom hP t' t).obj (hoCat.mk w)))
    ((Aα.ofIsoLeft ((markedHom hA _ _).mapIso ia)).ofIsoRight ((markedHom hA _ _).mapIso ib))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hA s.first u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hA s.first w).symm)
  obtain ⟨Rβ⟩ := nonempty_adjunction_of_π₀_eq
    (hrows := isSegalSpace_oneCells_row hB.1.1) (hcols := isSegalSpace_oneCells_column hB.1.1)
    (f' := (cellsPseudofunctor hP.1.1 hB.1.1 s.second).map ((markedHom hP t t').obj (hoCat.mk u)))
    (g' := (cellsPseudofunctor hP.1.1 hB.1.1 s.second).map ((markedHom hP t' t).obj (hoCat.mk w)))
    ((Aβ.ofIsoLeft ((markedHom hB _ _).mapIso ia')).ofIsoRight ((markedHom hB _ _).mapIso ib'))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hB s.second u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hB s.second w).symm)
  have := s.isPairSpan.isEquivalence_cells
  obtain ⟨V, ⟨R⟩, ⟨i⟩⟩ :=
    CobordismGeneral.Algebras.exists_rightAdjoint_of_map s.isPairSpan.cellsPairing
      (f := (markedHom hP t t').obj (hoCat.mk u)) (prodAdjunction Rα Rβ)
  let R' := R.ofIsoRight ((s.isPairSpan.cellsPairing.mapFunctor _ _).preimageIso (X := V)
    (Y := (markedHom hP t' t).obj (hoCat.mk w)) i)
  -- unit and counit have invertible images in the first factors and in the composites
  obtain ⟨hηα, hεα⟩ := isIso_map₂_unit_and_counit hP hA s.first R' (hu₁.symm ▸ hk)
  obtain ⟨hηγ, hεγ⟩ := isIso_map₂_unit_and_counit hP hD s.third R' (hu₃.symm ▸ h)
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice
    (hoCat.homMk u ≫ hoCat.homMk w)
  obtain ⟨c', hc'⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice
    (hoCat.homMk w ≫ hoCat.homMk u)
  obtain ⟨ic⟩ := nonempty_markedHom_comp_iso hP hc.symm
  obtain ⟨ic'⟩ := nonempty_markedHom_comp_iso hP hc'.symm
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom hP t
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom hP t'
  have hp : IsIso ((hoCat.map s.first).map (hoCat.homMk (hoCat.mk (s.apex.idHom t)).as)) := by
    change IsIso ((hoCat.map s.first).map (hoCat.homMk (s.apex.idHom t)))
    rw [hoCat.homMk_idHom]
    infer_instance
  have hp' : IsIso ((hoCat.map s.first).map (hoCat.homMk (hoCat.mk c').as)) := by
    change IsIso ((hoCat.map s.first).map (hoCat.homMk c'))
    rw [hc', Functor.map_comp, hoCat.map_map_homMk, hoCat.map_map_homMk, hu₁, hw₁]
    change IsIso (hoCat.homMk k' ≫ hoCat.homMk k.as)
    rw [hk']
    infer_instance
  have e₁ := map_homMk_eq_of_isIso_map₂ hD ⟨t, rfl, rfl, rfl⟩ hW hP (q := hoCat.mk c) j ic.symm
    R'.unit hp hηα hηγ
  have e₂ := map_homMk_eq_of_isIso_map₂ hD ⟨t', rfl, rfl, rfl⟩ hW' hP (p := hoCat.mk c')
    (q := hoCat.mk (s.apex.idHom t')) ic'.symm j' R'.counit hp' hεα hεγ
  change (hoCat.map s.second).map (hoCat.homMk (s.apex.idHom t)) =
    (hoCat.map s.second).map (hoCat.homMk c) at e₁
  change (hoCat.map s.second).map (hoCat.homMk c') =
    (hoCat.map s.second).map (hoCat.homMk (s.apex.idHom t')) at e₂
  rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id, hc, Functor.map_comp,
    hoCat.map_map_homMk, hoCat.map_map_homMk, hu₂] at e₁
  rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id, hc', Functor.map_comp,
    hoCat.map_map_homMk, hoCat.map_map_homMk, hu₂] at e₂
  exact ⟨_, e₁.symm, e₂⟩

end CompSpan

end HigherFusion

end
