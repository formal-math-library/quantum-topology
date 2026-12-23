import Canon.FactorizationHomology.Basic
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.InfinityCat.OverSlice.Sanity
import Canon.Lemmas.FactorizationHomology.Invariant

/-!
# Factorization homology with values in truth values

For a property `P` of manifolds that is inherited along embeddings, the map
`MfldOp.ofInvariant P hP` restricts to disks, and the colimit of this restriction over the
disks in a manifold `M` is computed.

## Main results

* `FactorizationHomology.isDiskColimit_ofInvariant_iff`: when a manifold has the property `P`
  only if a disk embedded in it has it, the colimit over the disks in `M` of the restriction
  of this map to disks is the truth value of `P M`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Topology InfinityCat
  EnrichedCategory

namespace FactorizationHomology

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

section DiskColimit

open IsFactorizationHomology InfinityCat.OverSliceSanity

/-- The diagram of the disks over a manifold, followed by the structure map of disks, is
constant at `⟨1⟩`: every disk over `M` is an object of the ∞-category of manifolds. -/
theorem fromPreimage_comp_proj (M : Mfld.{u} n) :
    (DiskOp n).fromPreimage
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
        (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι ≫ MfldOp.proj n =
      SSet.const (NFin.pt 1) := by
  change ((DiskOp n).preimage _).ι ≫
    (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
      (underlying (MfldOp.proj.{u} n)).ι) ≫ MfldOp.proj n = _
  rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]

include hP in
/-- If a member of the family of a disk over `M` has the property `P`, then `M` has it. -/
theorem of_exists_family_diskOver (M : Mfld.{u} n) (k : (diskOver n M : SSet.{u + 1}) _⦋0⦌)
    (h : ∃ i, P ((MfldOp.family (((DiskOp n).fromPreimage
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
        (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k)).2 i)) : P M := by
  obtain ⟨E, hE1, hE0⟩ := altSliceOver_exists_edge_of_vertex (mfldVertex n M) k.1
  have h1 : (MfldOp.{u} n).δ 1 E.1 = ((DiskOp n).fromPreimage
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
        (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k :=
    congrArg Subtype.val hE1
  have h0 : (MfldOp.{u} n).δ 0 E.1 = MfldOp.pt M := congrArg Subtype.val hE0
  have := exists_family_of_edge P hP E.1 E.2 (h1 ▸ h)
  rw [h0] at this
  obtain ⟨i, hi⟩ := this
  exact hi

/-- An embedding in `M` of a manifold `D` whose vertex lies in `DiskOp n` gives a disk over
`M` with source `D`. -/
theorem exists_diskOver_of_hom {D M : Mfld.{u} n} (g : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    ∃ k : (diskOver n M : SSet.{u + 1}) _⦋0⦌, ((DiskOp n).fromPreimage
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
        (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k = MfldOp.pt D := by
  let e : (MfldOp.{u} n) _⦋1⦌ := (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have he : e ∈ (underlying (MfldOp.proj.{u} n)).obj (op ⦋1⦌) :=
    range_le_fibre _ _ _ (MfldOp.ofNerve_comp_proj n) _ ⟨_, rfl⟩
  let E : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) _⦋1⦌ := ⟨e, he⟩
  have h0 : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}).δ 0 E = mfldVertex n M :=
    Subtype.ext ((SSet.δ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 2)
      (ComposableArrows.mk₁ g)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
  have h1 : ((underlying (MfldOp.proj.{u} n) : SSet.{u + 1}).δ 1 E).1 = MfldOp.pt D :=
    (SSet.δ_naturality_apply (MfldOp.ofNerve n) (1 : Fin 2)
      (ComposableArrows.mk₁ g)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
  have key : ∀ x, (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}).δ 0 E = x →
      ∃ s : (altSliceOver (SSet.yonedaEquiv.symm x)) _⦋0⦌,
        (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s =
          (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}).δ 1 E := by
    rintro _ rfl
    exact altSliceOver_exists_vertex_of_edge E
  obtain ⟨s, hs⟩ := key _ h0
  have hs' : (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
      (underlying (MfldOp.proj.{u} n)).ι).app _ s = MfldOp.pt D :=
    (congrArg Subtype.val hs).trans h1
  have hmem : s ∈ (diskOver n M).obj (op ⦋0⦌) := by
    change (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
      (underlying (MfldOp.proj.{u} n)).ι).app _ s ∈ (DiskOp.{u} n).obj (op ⦋0⦌)
    rw [hs']
    exact hD
  exact ⟨⟨s, hmem⟩, hs'⟩

/-- Factorization homology with values in truth values.  Let `P` be a property of manifolds,
inherited along embeddings, and let `M` be a manifold that has the property only if a manifold
in `DiskOp n` embedded in it has it.  Then a vertex is a colimit of the diagram of the disks
over `M` for the restriction to disks of the map of `P` exactly when it is the truth value of
`P M`. -/
theorem isDiskColimit_ofInvariant_iff (M : Mfld.{u} n)
    (hdisk : P M → ∃ D : Mfld.{u} n, Nonempty (D ⟶ M) ∧
      MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌) ∧ P D)
    (x : (nerve PropFam.{u + 1}) _⦋0⦌) :
    IsDiskColimit n PropFam.proj.{u + 1} ((DiskOp.{u} n).ι ≫ MfldOp.ofInvariant P hP) M x ↔
      x = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P M) := by
  have hd : ((DiskOp n).fromPreimage
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
        (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι) ≫ MfldOp.proj n =
      const (NFin.pt 1) := by
    rw [Category.assoc]
    exact fromPreimage_comp_proj M
  have hQ : (∃ (k : (diskOver n M : SSet.{u + 1}) _⦋0⦌) (i : _),
      P ((MfldOp.family (((DiskOp n).fromPreimage
        (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
          (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k)).2 i)) ↔ P M := by
    constructor
    · rintro ⟨k, hk⟩
      exact of_exists_family_diskOver P hP M k hk
    · intro hM
      obtain ⟨D, ⟨g⟩, hD, hPD⟩ := hdisk hM
      obtain ⟨k, hk⟩ := exists_diskOver_of_hom g hD
      refine ⟨k, ?_⟩
      rw [hk]
      exact ⟨(0 : Fin 1), hPD⟩
  have hpt : (MfldOp.ofInvariant P hP).app _ (MfldOp.pt M) ∈
      (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (MfldOp.proj_app_pt M)
  have hvalpt : PropFam.val ⟨_, hpt⟩ ↔ P M :=
    (val_ofInvariant_app P hP (MfldOp.pt M) hpt).trans
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  refine Iff.trans ?_ ((exists_isColimitCocone_comp_ofInvariant_iff P hP _ hd x).trans ?_)
  · unfold IsDiskColimit
    simp only [Category.assoc]
    exact Iff.rfl
  · constructor
    · rintro ⟨hx, hiff⟩
      have : (⟨x, hx⟩ : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌) = ⟨_, hpt⟩ :=
        PropFam.vertex_ext ((hiff.trans hQ).trans hvalpt.symm)
      exact (congrArg Subtype.val this).trans (MfldOp.ofInvariant_app_pt P hP M)
    · rintro rfl
      have hx : nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P M) ∈
          (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
        (MfldOp.ofInvariant_app_pt P hP M) ▸ hpt
      refine ⟨hx, Iff.trans ?_ hQ.symm⟩
      have : (⟨_, hx⟩ : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌) = ⟨_, hpt⟩ :=
        Subtype.ext (MfldOp.ofInvariant_app_pt P hP M).symm
      rw [this]
      exact hvalpt

end DiskColimit

end FactorizationHomology
