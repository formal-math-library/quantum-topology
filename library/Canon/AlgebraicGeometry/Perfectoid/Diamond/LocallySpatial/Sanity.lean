import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Sites.JointlySurjective
import Mathlib.CategoryTheory.Subfunctor.Basic
import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocallySpatial
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Diamond
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Power
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.CompactDiamond
import Canon.Lemmas.ComplementaryLemmas.SchemeSite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

namespace ComplementaryLemmas.Diamond

universe u v w

open CategoryTheory Opposite Limits Topology AlgebraicGeometry AlgebraicGeometry.Perfectoid
open ComplementaryLemmas.SchemeSite

/-- `X` is affine if, over an affine scheme `Y`, the maps into `X` are the maps of algebras
over the functions of `Y`. -/
theorem isAffine_of_existsUnique_lift {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    (hf : ∀ {T : Scheme.{u}} (g : T ⟶ Y) (φ : Γ(X, ⊤) ⟶ Γ(T, ⊤)), f.appTop ≫ φ = g.appTop →
      ∃! h : T ⟶ X, h ≫ f = g ∧ h.appTop = φ) : IsAffine X := by
  obtain ⟨h, ⟨hh, hφ⟩, -⟩ := hf (Spec.map f.appTop ≫ Y.isoSpec.inv) (Scheme.ΓSpecIso Γ(X, ⊤)).inv
    (by rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop, Scheme.ΓSpecIso_inv_naturality])
  refine ⟨⟨h, (hf f (𝟙 _) (by simp)).unique ⟨?_, ?_⟩ ⟨Category.id_comp f, Scheme.Hom.id_appTop⟩,
    ext_of_isAffine ?_⟩⟩
  · rw [Category.assoc, hh, ← Scheme.toSpecΓ_naturality_assoc]
    exact (congrArg (f ≫ ·) Y.isoSpec.hom_inv_id).trans (Category.comp_id f)
  · rw [Scheme.Hom.comp_appTop, hφ, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  · rw [Scheme.Hom.comp_appTop, hφ, Scheme.toSpecΓ_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]

set_option backward.isDefEq.respectTransparency.types false in
/-- For maps of schemes to an affine scheme, `IsFiniteEtale` means finite and étale. -/
theorem isFiniteEtale_schemes_iff {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) :
    IsFiniteEtale schemes f ↔ IsFinite f ∧ Etale f := by
  have hfin [IsAffine Y] : IsFinite f ↔ IsAffine X ∧ f.appTop.hom.Finite := by
    rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  have het [IsAffine X] [IsAffine Y] : Etale f ↔ f.appTop.hom.Etale :=
    HasRingHomProperty.iff_of_isAffine (P := @Etale)
  constructor
  · intro h
    have := isAffine_of_existsUnique_lift f h.2.2
    exact ⟨hfin.2 ⟨this, h.1⟩, het.2 h.2.1⟩
  · rintro ⟨h, h'⟩
    have : IsAffine X := (hfin.1 h).1
    exact ⟨(hfin.1 h).2, het.1 h', existsUnique_lift_of_isAffine f⟩

section Isomorphisms

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {X Y : C} {f : X ⟶ Y}

/-- A finite étale map that is an isomorphism on functions is an isomorphism. -/
theorem IsFiniteEtale.isIso (hf : IsFiniteEtale P f) [IsIso (P.ring.map f.op)] : IsIso f := by
  obtain ⟨h, ⟨hh, hφ⟩, -⟩ := hf.2.2 (𝟙 Y) (inv (P.ring.map f.op)) (by simp)
  refine ⟨h, (hf.2.2 f (𝟙 _) (by simp)).unique ⟨?_, ?_⟩ ⟨Category.id_comp f, ?_⟩, hh⟩
  · rw [Category.assoc, hh, Category.comp_id]
  · rw [op_comp, Functor.map_comp, hφ, IsIso.inv_hom_id]
  · rw [op_id, CategoryTheory.Functor.map_id]

/-- If all maps are isomorphisms on functions, all open immersions are isomorphisms and no space is
empty, then the pro-étale maps are isomorphisms. -/
theorem IsProEtale.isIso (hf : IsProEtale P f)
    (hring : ∀ {X Y : C} (f : X ⟶ Y), IsIso (P.ring.map f.op))
    (hopen : ∀ {X Y : C} (f : X ⟶ Y), P.openImmersion f → IsIso f)
    (hne : ∀ X, Nonempty (P.space.obj X)) : IsIso f := by
  have het {X Y : C} {f : X ⟶ Y} (hf : IsEtale P f) : IsIso f := by
    obtain ⟨U, W, V, i, j, g, k, hi, hj, hg, hk, -, h⟩ := hf (hne X).some
    have := hopen i hi; have := hopen j hj; have := hopen k hk; have := hring g; have := hg.isIso
    rw [← IsIso.inv_hom_id_assoc i f, h]
    infer_instance
  have hpro {X Y : C} {f : X ⟶ Y} (hf : IsAffinoidProEtale P f) : IsIso f := by
    obtain ⟨-, -, I, _, _, F, π, hF, ⟨hπ⟩⟩ := hf
    have hF' (i) : IsIso (F.obj i).hom := het (hF i).2
    let s : Cone F := ⟨Over.mk (𝟙 Y), { app i := Over.homMk (inv (F.obj i).hom)
                                        naturality i j a := by
                                          ext
                                          simp }⟩
    have hw : (hπ.lift s).left ≫ f = 𝟙 Y := Over.w (hπ.lift s)
    refine ⟨(hπ.lift s).left, ?_, hw⟩
    have h : (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 Y)) ≫ hπ.lift s = 𝟙 _ :=
      hπ.hom_ext fun i => by
        ext
        simp [← cancel_mono (F.obj i).hom, hw]
    exact congrArg CommaMorphism.left h
  obtain ⟨U, V, i, g, k, hi, hk, -, hg, h⟩ := hf (hne X).some
  have := hopen i hi; have := hopen k hk; have := hpro hg
  rw [← IsIso.inv_hom_id_assoc i f, h]
  infer_instance

end Isomorphisms

/-- The one-point sheaf on the site of the powers `X^T` is no diamond. It is the quotient of `X` by
`X × X`, but the projections `X × X → X` are not pro-étale. -/
theorem not_isDiamond_powers : ¬ IsDiamond GroupSite.powers ((Functor.const _).obj PUnit.{1}) := by
  rintro ⟨-, X, R, s, t, π, hs, -, hπ, -⟩
  have := hs.isIso (fun f => inferInstanceAs (IsIso (𝟙 _))) (fun f hf => hf)
    fun X => inferInstanceAs (Nonempty PUnit)
  have : Mono π := IsKernelPair.mono_of_isIso_fst hπ
  have h := (mono_iff_injective (π.app (op (GroupSite.power Bool)))).1 inferInstance
    (a₁ := Quiver.Hom.op (ObjectProperty.homMk (TypeCat.ofHom fun _ => true)))
    (a₂ := Quiver.Hom.op (ObjectProperty.homMk (TypeCat.ofHom fun _ => false))) rfl
  have := congrArg (fun g : GroupSite.power Bool ⟶ X => g.unop.hom X.unop.2.some) h
  simp at this

/-- A pro-étale sheaf represented by an affinoid perfectoid space is a diamond. -/
theorem isDiamond_of_isAffinoid {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) {X : C}
    (hX : P.IsAffinoid X) (h : P.openImmersion (𝟙 X))
    (hs : Presieve.IsSheaf (proEtaleTopology P) (yoneda.obj X)) : IsDiamond P (yoneda.obj X) :=
  isDiamond_yoneda P hX h hs

/-- On the site with one space `X` and `Hom(X, X) = G`, a set with an action of `G` is a diamond iff
the action is free and transitive. -/
theorem isDiamond_groupSite_iff {G : Type} [Group G] (F : (SingleObj G)ᵒᵖ ⥤ Type) :
    IsDiamond (GroupSite.data G) F ↔ Nonempty (yoneda.obj (SingleObj.star G) ≅ F) :=
  GroupSite.isDiamond_iff F

/-- On the same site, for finite `G`, these are also the locally spatial diamonds. -/
theorem isLocallySpatialDiamond_groupSite_iff {G : Type} [Group G] [Finite G]
    (F : (SingleObj G)ᵒᵖ ⥤ Type) : IsLocallySpatialDiamond (GroupSite.data G) F ↔
      Nonempty (yoneda.obj (SingleObj.star G) ≅ F) := by
  refine ⟨fun h => (isDiamond_groupSite_iff F).1 h.1, fun ⟨e⟩ => ⟨(isDiamond_groupSite_iff F).2 ⟨e⟩,
    GroupSite.isLocallySpatial e.hom fun T => (e.app T).toEquiv.surjective⟩⟩

/-- On the same site, for finite nontrivial `G`, the one-point sheaf is a locally spatial v-sheaf
and no diamond. -/
theorem isLocallySpatial_and_not_isDiamond {G : Type} [Group G] [Finite G] [Nontrivial G] :
    (GroupSite.data G).IsLocallySpatial ((Functor.const _).obj PUnit) ∧
      ¬ IsDiamond (GroupSite.data G) ((Functor.const _).obj PUnit) := by
  refine ⟨GroupSite.isLocallySpatial { app _ := TypeCat.ofHom fun _ => PUnit.unit } fun T x =>
    ⟨𝟙 _, rfl⟩, fun h => ?_⟩
  obtain ⟨e⟩ := (isDiamond_groupSite_iff _).1 h
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((e.app (op (SingleObj.star G))).toEquiv.injective rfl)

section Profinite

variable (K : Type) [TopologicalSpace K] [CommRing K] [IsTopologicalRing K]

/-- On profinite sets `S`, which stand for the spaces `S × Spa K`, every map is pro-étale. -/
theorem isProEtale_profinite {S T : Profinite.{0}} (f : S ⟶ T) :
    IsProEtale (ProfiniteVSite.perfdData K) f :=
  ProfiniteVSite.isProEtale f

variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A compact Hausdorff space `X` is the diamond `S ↦ C(S, X)`. -/
theorem isDiamond_compactSpace :
    IsDiamond (ProfiniteVSite.perfdData K) (CompactDiamond.continuousMaps X) :=
  CompactDiamond.isDiamond_continuousMaps K X

/-- This diamond is locally spatial exactly if `X` is totally disconnected. -/
theorem isLocallySpatialDiamond_compactSpace_iff :
    IsLocallySpatialDiamond (ProfiniteVSite.perfdData K) (CompactDiamond.continuousMaps X) ↔
      TotallyDisconnectedSpace X :=
  CompactDiamond.isLocallySpatialDiamond_iff K X

end Profinite

end ComplementaryLemmas.Diamond
