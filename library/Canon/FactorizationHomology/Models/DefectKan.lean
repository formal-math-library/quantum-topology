import Canon.FactorizationHomology.Models.Defect
import Canon.FactorizationHomology.Models.DisksOver

/-!
# Left Kan extension from disks with values in the groupoid of an abelian group

The nerve of the category of operators of the symmetric monoidal groupoid of an abelian group
is a symmetric monoidal ∞-category whose tensor product is not a coproduct.  Its underlying
∞-category is the nerve of a groupoid, in which every cocone on a diagram with an initial
object is a colimit cocone, and among the disks over a manifold the empty disk has an edge to
every other.  So every map from `MfldOp n` to this target over the nerve of pointed finite sets
is a left Kan extension of its restriction to disks.

## Main results

* `FactorizationHomology.leftKanExtendedFromDisks_of_comp_proj_deloop`: every map over the
  nerve of pointed finite sets to this target is a left Kan extension of its restriction to
  disks.
* `FactorizationHomology.isDiskColimit_deloop_iff`: the colimits of the diagram of the disks
  over a manifold, for the restriction to disks of such a map, are the vertices over `⟨1⟩`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- With values in the symmetric monoidal groupoid of an abelian group, every map from
`MfldOp n` over the nerve of pointed finite sets is a left Kan extension of its restriction to
disks: the underlying ∞-category is the nerve of a groupoid, where every cocone on a diagram
with an initial object is a colimit cocone, and the empty disk has an edge to every disk over
a manifold. -/
theorem leftKanExtendedFromDisks_of_comp_proj_deloop {A : Type} [AddCommGroup A]
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n) :
    LeftKanExtendedFromDisks n DeloopFam.proj F := by
  refine ⟨hF, fun M => ?_⟩
  have hc : (diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F) ≫ DeloopFam.proj =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hF, fibre_ι_comp, comp_const]
  let h : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶
      (underlying (DeloopFam.proj (A := A)) : SSet.{1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc)
  have he : h ≫ (underlying DeloopFam.proj).ι =
      diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F := Subcomplex.lift_ι _ _
  have hpt : F.app _ (MfldOp.pt M) ∈ (underlying (DeloopFam.proj (A := A))).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ (MfldOp.pt M)) hF).trans
      (MfldOp.proj_app_pt M))
  let x : (underlying (DeloopFam.proj (A := A)) : SSet.{1}) _⦋0⦌ := ⟨_, hpt⟩
  have h1 : ι₁ ≫ diskCocone n M = SSet.const (mfldVertex n M) := by
    change ι₁ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have hx : ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (underlying (DeloopFam.proj (A := A))).ι, Category.assoc, he,
      ← Category.assoc, h1, const_comp, const_comp]
    rfl
  refine ⟨h, x, he, rfl, (isColimitCocone_comp_iso_iff DeloopFam.underlyingIso.inv h x).1
    (isColimitCocone_nerve_of_isGroupoid _ _ ?_
      (diskVertex (Mfld.emptyHom M) pt_empty_mem_diskOp) fun k => ?_)⟩
  · rw [← Category.assoc, hx, const_comp]
  · obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
    exact nonempty_edge_diskVertex_emptyHom φ hD

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- With values in the symmetric monoidal groupoid of an abelian group, and for the restriction
to disks of a map `F` from `MfldOp n` over the nerve of pointed finite sets, a vertex is a
colimit of the diagram of the disks over a manifold `M` exactly when it lies over `⟨1⟩`: the
groupoid has one object, and the cocone that `F` makes on the disks over `M` is a colimit
cocone. -/
theorem isDiskColimit_deloop_iff {A : Type} [AddCommGroup A]
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n)
    (M : Mfld.{0} n) (x : (nerve (DeloopFam A)) _⦋0⦌) :
    IsDiskColimit n DeloopFam.proj ((DiskOp.{0} n).ι ≫ F) M x ↔
      (DeloopFam.proj (A := A)).app _ x = NFin.pt 1 := by
  constructor
  · rintro ⟨-, x', -, rfl, -⟩
    exact (vertex_mem_fibre_iff _ _ _).1 x'.2
  · intro hx
    obtain ⟨h, x', he, hx', hcol⟩ := (leftKanExtendedFromDisks_of_comp_proj_deloop F hF).2 M
    have h0 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
      change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
      rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
    refine ⟨h, x', ?_, ?_, hcol⟩
    · rw [he, ← Category.assoc, h0]
      rfl
    · exact (DeloopFam.eq_of_mem_fibre_zero _ x'.2).trans (DeloopFam.eq_of_mem_fibre_zero _
        ((vertex_mem_fibre_iff _ _ _).2 hx)).symm

end FactorizationHomology
