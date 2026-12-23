/-
Factorization homology functors of surfaces with values in truth values.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong

/-!
# Factorization homology functors with values in truth values

* `FactorizationHomology.Mfld2Op.exists_eq_vertex`: every object of the ∞-category of surfaces
  is the object of a surface.
* `FactorizationHomology.isSurfaceFactorizationHomology_ofInvariant_iff'`: a functor `F` to
  truth values is the factorization homology with coefficients in the restriction to disks of
  an invariant `P` exactly when this restriction is a disk algebra and, at every surface `M`
  with a small set of points, `F(M)` is the truth value of "some disjoint union of model disks
  with the property `P` has a morphism to `M`".
* `FactorizationHomology.isLeftKanExtendedFromDisk2_iff`: a map over the nerve of pointed
  finite sets is a left Kan extension of its restriction to disks exactly when the cocones of
  the map that it gives between the underlying ∞-categories are colimit cocones at the
  surfaces with a small set of points.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- Every object of the ∞-category of surfaces is the object of a surface. -/
theorem Mfld2Op.exists_eq_vertex
    (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : Surface.{u} s, m = Mfld2Op.vertex M :=
  (Mfld2Op.exists_eq_pt m).imp fun _ h => Subtype.ext h

/-- The value at a surface `M` of the functor of an invariant `Q` is the truth value of
`Q M`. -/
theorem Mfld2Op.val_underlyingOfInvariant_app_vertex (Q : Surface.{u} s → Prop)
    (hQ : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → Q M → Q N) (M : Surface.{u} s) :
    PropFam.val ((Mfld2Op.underlyingOfInvariant Q hQ).app _ (Mfld2Op.vertex M)) ↔ Q M :=
  Mfld2Op.val_underlyingOfInvariant_app Q hQ _ M rfl

section TruthValues

variable (P : Surface.{u} s → Prop) (hP : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → P M → P N)
  (b : Bool)
  (F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
    (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))

/-- The value of a functor to truth values that is the invariant `P` on the disks, at the
origin of a morphism from a disjoint union of disks to `M`. -/
theorem val_ι₀_subcomplexOverCocone_comp
    (hr : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫ F ≫
      (underlying PropFam.proj.{u + 1}).ι =
        (Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP)
    (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌)
    (k : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) m : SSet.{u + 1}) _⦋0⦌) :
    PropFam.val ((ι₀ ≫ subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) m ≫ F).app _ k) ↔
      ∃ i, P ((OperadicNerve.family
        (((Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι).app _ k)).2 i) := by
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) k) (ι₀_subcomplexOverCocone_comp m hr)
  have e' : ((ι₀ ≫ subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) m ≫ F).app _ k).1 =
      (Mfld2Op.ofInvariant P hP).app _
        (((Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι).app _ k) := e
  have hmem := ((ι₀ ≫ subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) m ≫ F).app _ k).2
  rw [e'] at hmem
  have h2 := OperadicNerve.val_ofInvariant_app P hP _ hmem
  rw [← h2]
  exact iff_of_eq (congrArg PropFam.val (Subtype.ext e'))

include hP in
/-- Factorization homology with values in truth values.  A functor `F` from the ∞-category of
surfaces to truth values is the factorization homology with coefficients in the restriction to
disks of an invariant `P` exactly when this restriction is a disk algebra and, for every
surface `M` with a small set of points, the value `F(M)` is the truth value of: some disjoint
union of model disks with the property `P` has a morphism to `M`. -/
theorem isSurfaceFactorizationHomology_ofInvariant_iff' :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
        ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) F ↔
      IsDiskAlgebra s b PropFam.proj ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) ∧
        ∀ M : Surface.{u} s, Small.{v} M → (PropFam.val (F.app _ (Mfld2Op.vertex M)) ↔
          ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N) := by
  have hpre : ∀ M : Surface.{u} s,
      (∃ (k : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
          SSet.{u + 1}) _⦋0⦌) (i : _), P ((OperadicNerve.family
            (((Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι).app _ k)).2 i)) ↔
        ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N := fun M =>
    OperadicNerve.exists_vertex_preimage_iff P (fun _ _ f => Surface.Hom.injective f)
      (Disk2Op s b) (Surface.IsDiskUnion b) (fun v => vertex_mem_fullSubcomplex_iff v) M
      (Mfld2Op.vertex M) rfl
  constructor
  · rintro ⟨hA, hr, hc⟩
    refine ⟨hA, fun M hM => ?_⟩
    obtain ⟨h₁, hsup⟩ := (PropFam.isColimitCocone_iff _ _).1 (hc M hM)
    rw [← hpre M]
    constructor
    · intro hv
      obtain ⟨k, hk⟩ := hsup hv
      exact ⟨k, (val_ι₀_subcomplexOverCocone_comp P hP b F hr _ k).1 hk⟩
    · rintro ⟨k, hk⟩
      exact PropFam.val_of_cocone _ _ h₁ k
        ((val_ι₀_subcomplexOverCocone_comp P hP b F hr _ k).2 hk)
  · rintro ⟨hA, hval⟩
    have hdisk : ∀ N : Surface.{u} s, N.IsDiskUnion b →
        (PropFam.val (F.app _ (Mfld2Op.vertex N)) ↔ P N) := fun N hN =>
      (hval N hN.small).trans ⟨fun ⟨_, _, ⟨g⟩, h⟩ => hP g h, fun h => ⟨N, hN, ⟨𝟙 N⟩, h⟩⟩
    have hr : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫ F ≫
        (underlying PropFam.proj.{u + 1}).ι =
          (Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP := by
      have h1 : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫ F =
          ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫
            Mfld2Op.underlyingOfInvariant P hP := by
        refine PropFam.hom_ext fun v => ?_
        obtain ⟨N, hN⟩ := Mfld2Op.exists_eq_vertex v.1
        have hN' : N.IsDiskUnion b := by
          have h2 : (Mfld2Op.vertex N).1 ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌) := hN ▸ v.2
          exact (vertex_mem_fullSubcomplex_iff _).1 h2 (0 : Fin 1)
        change PropFam.val (F.app _ v.1) ↔
          PropFam.val ((Mfld2Op.underlyingOfInvariant P hP).app _ v.1)
        rw [hN, hdisk N hN', Mfld2Op.val_underlyingOfInvariant_app_vertex]
      rw [← Category.assoc, h1, Category.assoc]
      unfold Mfld2Op.underlyingOfInvariant
      rw [underlyingMap_ι, Subcomplex.fromPreimage_ι_assoc]
    refine ⟨hA, hr, fun M hM => ?_⟩
    refine (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
    · rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
    · obtain ⟨k, hk⟩ := (hpre M).2 ((hval M hM).1 hv)
      exact ⟨k, (val_ι₀_subcomplexOverCocone_comp P hP b F hr _ k).2 hk⟩

end TruthValues

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map `F` over the nerve of pointed finite sets is a left Kan extension of its restriction
to the disks exactly when, at every surface with a small set of points, the cocone that the
map between the underlying ∞-categories makes on the disks over the surface is a colimit
cocone. -/
theorem isLeftKanExtendedFromDisk2_iff (b : Bool) (F : (Mfld2Op.{u} s).1 ⟶ V)
    (h : F ≫ q = (Mfld2Op.{u} s).2) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F ↔
      ∀ M : Surface.{u} s, Small.{v} M →
        IsColimitCocone
          (subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) ≫
            underlyingMap F h)
          ((underlyingMap F h).app _ (Mfld2Op.vertex M)) :=
  forall₂_congr fun M _ =>
    (isColimitCocone_subcomplexOverCocone_underlyingMap_iff (Mfld2Op.vertex M) F h).symm

end FactorizationHomology
