import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.SatakeTheory.ChangedSheaf.EquivalentModule
import Canon.Lemmas.SatakeTheory.ChangedSheaf.Section

/-!
# Sheaves that differ at one dg point

A quasi-coherent sheaf can be replaced by an equivalent one with another module at one dg point and
the same modules at others.

* `DerivedGeometry.Prestack.exists_changed_sheaf`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair

namespace InfinityCat.MarkedPair

variable {X S K T T' : SSet.{u}} {q : X ⟶ S} {g : K ⊗ T ⟶ S} {t : T _⦋0⦌}

/-- Sections at a vertex keep their values along a map over the identity. -/
theorem lift_const_sectionFamily {g' : K ⊗ T' ⟶ S} {t' : T' _⦋0⦌}
    {R : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    (hR : K ◁ R ≫ sectionFamily q g' t' = 𝟙 K ▷ _ ≫ sectionFamily q g t)
    (s : (sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    lift (𝟙 K) (SSet.const (R.app _ s)) ≫ sectionFamily q g' t' =
      lift (𝟙 K) (SSet.const s) ≫ sectionFamily q g t := by
  have h := lift (𝟙 K) (SSet.const s) ≫= hR
  rwa [lift_whiskerLeft_assoc, const_comp, id_whiskerRight, Category.id_comp] at h

/-- A section at a vertex can be changed at one vertex along an equivalence, and kept on a
simplicial subset without that vertex. -/
theorem exists_changed_sectionsAt [Quasicategory S] (hq : IsCoCartesianFibration q)
    (s : (sectionsAt q g t : SSet.{u}) _⦋0⦌) {A : K.Subcomplex} {w : K _⦋0⦌}
    (hw : w ∉ A.obj (op ⦋0⦌)) {e : X _⦋1⦌} (he : IsCoCartesianEdge q e)
    (hb : q.app _ e = S.σ 0 (q.app _ (X.δ 1 e)))
    (h₀ : X.δ 1 e = (lift (𝟙 K) (SSet.const s) ≫ sectionFamily q g t).app _ w) :
    ∃ (s' : (sectionsAt q g t : SSet.{u}) _⦋0⦌) (c : Edge s s'),
      (sectionsAt q g t : SSet.{u}).IsInvertibleEdge c.edge ∧
        A.ι ≫ lift (𝟙 K) (SSet.const s') ≫ sectionFamily q g t =
          A.ι ≫ lift (𝟙 K) (SSet.const s) ≫ sectionFamily q g t ∧
        (lift (𝟙 K) (SSet.const s') ≫ sectionFamily q g t).app _ w = X.δ 0 e := by
  obtain ⟨R, hR⟩ := exists_restrict (q := q) (g := g) (t := t) (g' := fst K Δ[0] ≫ baseAt g t)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 K) (by rw [Category.id_comp, baseAt_fst])
  obtain ⟨R', hR'⟩ := exists_restrict (q := q) (g' := g) (t' := t) (g := fst K Δ[0] ≫ baseAt g t)
    (t := stdSimplex.obj₀Equiv.symm 0) (𝟙 K) (by rw [Category.id_comp, baseAt_fst])
  have hRR : R ≫ R' = 𝟙 _ := sectionsAt_hom_ext (by
    rw [whiskerLeft_comp_sectionFamily hR hR', Category.id_comp, id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have hs : sectionValues (R.app _ s) = lift (𝟙 K) (SSet.const s) ≫ sectionFamily q g t :=
    lift_const_sectionFamily hR s
  have hw₀ := h₀.trans (congrArg (fun m : K ⟶ X => m.app (op ⦋0⦌) w) hs.symm)
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (sectionValues_comp (R.app _ s))
    (op ⦋0⦌)) w
  obtain ⟨s', c, ⟨I⟩, hA, hs'⟩ := exists_changed_section hq hw (R.app _ s) he
    (hb.trans (congrArg (S.σ 0) ((congrArg (q.app _) hw₀).trans hv))) hw₀
  have hR's : lift (𝟙 K) (SSet.const (R'.app _ s')) ≫ sectionFamily q g t = sectionValues s' :=
    lift_const_sectionFamily hR' s'
  have hRs : R'.app (op ⦋0⦌) (R.app _ s) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hRR (op ⦋0⦌)) s
  let d : Edge s (R'.app _ s') := (c.map R').ofEq hRs rfl
  exact ⟨R'.app _ s', d, ⟨(I.map R').ofEq rfl⟩,
    (congrArg (A.ι ≫ ·) hR's).trans (hA.trans (congrArg (A.ι ≫ ·) hs)),
    (congrArg (fun m : K ⟶ X => m.app (op ⦋0⦌) w) hR's).trans hs'⟩

end InfinityCat.MarkedPair

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **An equivalent sheaf with another module at one dg point** and the same modules on a simplicial
subset without it. -/
theorem exists_changed_sheaf (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {A : (dgPoints Y : SSet.{u + 1}).Subcomplex} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hw : w ∉ A.obj (op ⦋0⦌)) :
    ∃ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (h : Edge F G),
      (QCoh Y : SSet.{u + 1}).IsInvertibleEdge h.edge ∧
        A.ι ≫ sectionMap Y G = A.ι ≫ sectionMap Y F ∧
          (sectionMap Y G).app _ w ≠ (sectionMap Y F).app _ w := by
  have hn : sectionMap Y F ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have := qcohFamily_comp_proj Y =≫ snd _ _
    rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd] at this
    rw [sectionMap_eq_qcohFamily, Category.assoc, this, lift_fst_assoc, Category.id_comp]
  have hpt : (moduleFamilyToNFin k).app _ ((sectionMap Y F).app _ w) = NFin.pt.{u + 1} 1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋0⦌)) w
    exact h.trans (const_app_zero (NFin.pt.{u + 1} 1) w)
  obtain ⟨e, he, hb, h₁, h₀⟩ := exists_isCoCartesianEdge_ne ((sectionMap Y F).app _ w) hpt
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have hF := sectionMap_eq_qcohFamily F
  have hb' : (moduleFamilyProj k).app _ e = (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
      ((moduleFamilyProj k).app _ ((moduleFamily k).δ 1 e)) :=
    hb.trans (congrArg (fun x => (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
      ((moduleFamilyProj k).app _ x)) h₁.symm)
  have h₁' := h₁.trans (congrArg (fun m : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      m.app (op ⦋0⦌) w) hF)
  obtain ⟨G, c, hc, hA, hG⟩ := exists_changed_sectionsAt (isCoCartesianFibration_moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) F hw he hb' h₁'
  have hG' := sectionMap_eq_qcohFamily (Y := Y) G
  exact ⟨G, c, hc, (congrArg (A.ι ≫ ·) hG').trans (hA.trans (congrArg (A.ι ≫ ·) hF.symm)),
    fun h => h₀ ((hG.symm.trans (congrArg (fun m : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      m.app (op ⦋0⦌) w) hG'.symm)).trans h)⟩

end DerivedGeometry.Prestack

end
