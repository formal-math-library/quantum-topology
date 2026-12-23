import Canon.FactorizationHomology.Models.DisksOver
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveFinalLeg
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# The value on a disk of the colimit over the disks over it

Over a finite disjoint union `D` of Euclidean spaces, the disk given by the identity of `D` is
the last of the disks over `D`: every disk over `D`, an embedding in `D`, has an edge to it.
So, for a map `A` from `DiskOp n` over the nerve of pointed finite sets to a target whose
underlying ∞-category is the nerve of a category, the value `A(D)` is a colimit of the diagram
of the disks over `D`, by the cocone that `A` makes from the embeddings in `D`.

## Main results

* `FactorizationHomology.isDiskColimit_of_mem_diskOp`: the value `A(D)` is a colimit of the
  diagram of the disks over `D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- The value on a disk of the colimit over the disks over it: for a map `A` from `DiskOp n`
over the nerve of pointed finite sets, with values in a target whose underlying ∞-category is
the nerve of a category, and a finite disjoint union `D` of Euclidean spaces, the vertex `A(D)`
is a colimit of the diagram of the disks over `D`.  The tautological cocone on the disks over
`D` takes values in disks, its leg at the identity of `D` is degenerate, and every disk over
`D` has an edge to the identity of `D`. -/
theorem isDiskColimit_of_mem_diskOp {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1}) {C : Type (u+1)}
    [Category.{u} C] (e : nerve C ≅ (underlying q : SSet.{u+1}))
    (A : (DiskOp.{u} n : SSet.{u+1}) ⟶ V) (hA : A ≫ q = (DiskOp n).ι ≫ MfldOp.proj n)
    (D : Mfld.{u} n) (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    IsDiskColimit n q A D (A.app _ ⟨MfldOp.pt D, hD⟩) := by
  have h0 : ι₀ ≫ diskCocone n D = (diskOver n D).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n D).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have h1 : ι₁ ≫ diskCocone n D = SSet.const (mfldVertex n D) := by
    change ι₁ ≫ ((diskOver n D).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  -- the tautological cocone takes values in disks
  have hr : Subcomplex.range (diskCocone n D ≫ (underlying (MfldOp.proj n)).ι) ≤ DiskOp n := by
    refine range_le_fullSubcomplex _ fun w => (vertex_mem_fullSubcomplex_iff _).1 ?_
    rcases cylinder_vertex_cases w with hw | hw
    · rw [hw]
      have h2 := congrArg (fun φ => φ.app (op ⦋0⦌) w.1)
        (congrArg (· ≫ (underlying (MfldOp.proj n)).ι) h0)
      exact h2 ▸ w.1.2
    · rw [hw]
      have h2 := congrArg (fun φ => φ.app (op ⦋0⦌) w.1)
        (congrArg (· ≫ (underlying (MfldOp.proj n)).ι) h1)
      exact h2 ▸ hD
  let c : (diskOver n D : SSet.{u+1}) ⊗ Δ[1] ⟶ (DiskOp.{u} n : SSet.{u+1}) :=
    Subcomplex.lift _ hr
  have hc : c ≫ (DiskOp n).ι = diskCocone n D ≫ (underlying (MfldOp.proj n)).ι :=
    Subcomplex.lift_ι _ _
  let d : (DiskOp.{u} n : SSet.{u+1}) _⦋0⦌ := ⟨MfldOp.pt D, hD⟩
  have hc0 : (ι₀ ≫ c) ≫ (DiskOp.{u} n).ι =
      (DiskOp n).fromPreimage _ ≫ (DiskOp.{u} n).ι := by
    rw [Category.assoc, hc, ← Category.assoc, h0]
    rfl
  have hc1 : ι₁ ≫ c = SSet.const d := by
    rw [← cancel_mono (DiskOp.{u} n).ι, Category.assoc, hc, ← Category.assoc, h1, const_comp,
      const_comp]
    rfl
  -- the cocone that `A` makes lies in the underlying ∞-category of the target
  have hq : (c ≫ A) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hA, ← Category.assoc, hc, Category.assoc, fibre_ι_comp, comp_const]
  let h : (diskOver n D : SSet.{u+1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hq)
  have he : h ≫ (underlying q).ι = c ≫ A := Subcomplex.lift_ι _ _
  have hpt : A.app _ d ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app (op ⦋0⦌) d) hA).trans
      (MfldOp.proj_app_pt D))
  let x : (underlying q : SSet.{u+1}) _⦋0⦌ := ⟨_, hpt⟩
  have hx : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, he, ← Category.assoc, hc1, const_comp,
      const_comp]
    rfl
  refine ⟨h, x, ?_, rfl, (isColimitCocone_comp_iso_iff e.inv h x).1 ?_⟩
  · rw [he, ← Category.assoc]
    exact congrArg (· ≫ A) ((cancel_mono (DiskOp.{u} n).ι).1 hc0)
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone.{u, u+1} (h ≫ e.inv) rfl (e.inv.app _ x)
    (ι₁_comp_comp_eq_const e.inv hx)
  rw [ha]
  have hk : ∀ k : (diskOver n D : SSet.{u+1}) _⦋0⦌,
      Nonempty (Edge k (diskVertex (𝟙 D) hD)) := by
    intro k
    obtain ⟨D', φ, hD', rfl⟩ := exists_eq_diskVertex k
    obtain ⟨E, -⟩ := exists_edge_diskVertex φ (𝟙 D) hD' hD
    rw [Category.comp_id] at E
    exact ⟨E⟩
  refine isColimitCocone_nerve_of_isIso_leg.{u, u+1} (h ≫ e.inv) rfl
    (ha ▸ ι₁_comp_comp_eq_const e.inv hx) hα (diskVertex (𝟙 D) hD) ?_ hk
  -- the leg at the identity of `D` is degenerate
  have hdeg : c.app _ (((diskOver n D : SSet.{u+1}).σ 0 (diskVertex (𝟙 D) hD),
      SSet.yonedaEquiv (𝟙 Δ[1])) : ((diskOver n D : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌) =
      (DiskOp.{u} n : SSet.{u+1}).σ 0 d := by
    refine Subtype.ext ((congrArg (fun φ => φ.app (op ⦋1⦌)
      (((diskOver n D : SSet.{u+1}).σ 0 (diskVertex (𝟙 D) hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n D : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌)) hc).trans
      ((congrArg Subtype.val (diskCocone_app_diskVertex (𝟙 D) hD)).trans ?_))
    rw [← σ_zero_nerveEquiv_symm]
    exact σ_naturality_apply (MfldOp.ofNerve n) (n := 0) 0 (nerveEquiv.symm D)
  have hdeg' : h.app _ (((diskOver n D : SSet.{u+1}).σ 0 (diskVertex (𝟙 D) hD),
      SSet.yonedaEquiv (𝟙 Δ[1])) : ((diskOver n D : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌) =
      (underlying q : SSet.{u+1}).σ 0 x :=
    Subtype.ext ((congrArg (fun φ => φ.app (op ⦋1⦌)
      (((diskOver n D : SSet.{u+1}).σ 0 (diskVertex (𝟙 D) hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n D : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌)) he).trans
      ((congrArg (A.app _) hdeg).trans (σ_naturality_apply A (n := 0) 0 d)))
  exact isIso_of_mk₁_eq_σ_zero _ (e.inv.app _ x) ((hα _).symm.trans
    ((congrArg (e.inv.app _) hdeg').trans (σ_naturality_apply e.inv (n := 0) 0 x)))

end FactorizationHomology
