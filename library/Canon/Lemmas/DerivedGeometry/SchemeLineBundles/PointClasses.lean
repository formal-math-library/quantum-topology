import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.KFlatPart
import Canon.Lemmas.DerivedGeometry.DGModule.NerveClasses
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.DegreeZeroClasses
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.LineSections
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointEdges
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints

/-!
# Maps of complexes that have given values at the affine points

Let `F` take complexes on a scheme to a category with a functor for each affine point, whose values
on a complex are the resolutions of its inverse images.  A map from `F` of the structure sheaf to
`F` of a complex in degree zero then agrees with that of a map of complexes at each affine point
that lands in an affine open: it is a section over each affine open, and these glue.

## Main definitions and results

* `AlgebraicGeometry.Scheme.exists_hom_oneSection_eq`: sections as maps of complexes.
* `DerivedGeometry.pointClasses`: inverse images at an affine point, as modules up to homotopy.
* `DerivedGeometry.exists_hom_value_eq`: the map of complexes.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry InfinityCat HomologicalComplex ComplexShape

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}} (hO : (structureModule X).IsInvertible)

/-- The function one, in the complex of the structure sheaf. -/
def oneSection : Γ((lineComplex _ hO).obj.X 0, ⊤) :=
  (singleObjXSelf (up ℤ) 0 (structureModule X)).inv.app ⊤ (1 : Γ(X, ⊤))

instance : IsIso (multiples (oneSection hO)) :=
  (congrArg (fun φ => IsIso φ) (eq_multiples (singleObjXSelf (up ℤ) 0 (structureModule X)).inv)).mp
    (singleObjXSelf (up ℤ) 0 (structureModule X)).isIso_inv

variable {L : (isKFlatQuasicoherent X).FullSubcategory}

/-- A section of degree zero of a complex in degree zero is a map out of the structure sheaf. -/
theorem exists_hom_oneSection_eq (hL : ∀ n : ℤ, n ≠ 0 → Limits.IsZero (L.obj.X n))
    (g : Γ(L.obj.X 0, ⊤)) :
    ∃ φ : lineComplex _ hO ⟶ L, (φ.hom.f 0).app ⊤ (oneSection hO) = g := by
  have h₀ : ∀ n, (up ℤ).Rel 0 n → multiples g ≫ L.obj.d 0 n = 0 := fun n hn =>
    (hL n (by rw [← show (0 : ℤ) + 1 = n from hn]; decide)).eq_of_tgt _ _
  refine ⟨ObjectProperty.homMk (mkHomFromSingle (multiples g) h₀), ?_⟩
  refine (congrArg (fun φ => φ.app ⊤ (oneSection hO)) (mkHomFromSingle_f (multiples g) h₀)).trans ?_
  refine (congrArg ((multiples g).app ⊤) ?_).trans (multiples_app_one g)
  exact congrArg (fun φ : structureModule X ⟶ structureModule X => φ.app ⊤ (1 : Γ(X, ⊤)))
    (singleObjXSelf (up ℤ) 0 (structureModule X)).inv_hom_id

end AlgebraicGeometry.Scheme

namespace DerivedGeometry

open Scheme Scheme.Modules

variable {k : Type u} [Field k] {X : (qcsSchemes k).FullSubcategory}
  (x : ((schemePoints (CommRingCat.of k)).obj X.obj).Elements)

/-- The inverse images of complexes at an affine point. -/
abbrev pointPullback : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤ AffineKFlat x.1 :=
  kFlatPullback (affinePointHom x).hom.left

variable [CharZero k]

/-- The inverse images of complexes at an affine point, as modules up to homotopy. -/
abbrev pointClasses : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
    ((SSet.truncation 2).obj (moduleCategory (affineResolved x.1))).HomotopyCategory :=
  pointPullback x ⋙ affineResolution x.1 ⋙ hoModules (affineResolved x.1)

variable {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
  (hK : ∀ n : ℤ, n ≠ 0 → Limits.IsZero (K.obj.X n))
  (hL : ∀ n : ℤ, n ≠ 0 → Limits.IsZero (L.obj.X n)) (o : Γ(K.obj.X 0, ⊤)) [IsIso (multiples o)]

include hK hL

/-- **Maps out of a complex with one generator, at an affine point.** -/
theorem exists_pointClass_eq_iff
    (hb : Function.Bijective (pullbackSectionHom (affinePointHom x).hom.left (L.obj.X 0)
      (U := ⊤) (V := ⊤) le_rfl)) (α : (pointClasses x).obj K ⟶ (pointClasses x).obj L) :
    ∃ g : Γ(L.obj.X 0, ⊤), ∀ φ : K ⟶ L,
      (pointClasses x).map φ = α ↔ (φ.hom.f 0).app ⊤ o = g := by
  obtain ⟨b, h⟩ := exists_resolutionClass_eq_iff
    (K := (pointPullback x).obj K) (L := (pointPullback x).obj L)
    (fun n hn => (pullback (affinePointHom x).hom.left).map_isZero (hK n hn))
    (pullbackSectionHom (affinePointHom x).hom.left (K.obj.X 0) (V := ⊤) le_rfl o)
    (bijective_smul_pullbackSection (affinePointHom x).hom.left o)
    (fun n hn => (pullback (affinePointHom x).hom.left).map_isZero (hL n hn)) α
  obtain ⟨g, rfl⟩ := hb.2 b
  refine ⟨g, fun φ => (h ((pointPullback x).map φ)).trans ?_⟩
  refine Iff.trans ?_ hb.1.eq_iff
  exact iff_of_eq (congrArg (· = _) (pullbackSection_naturality (φ.hom.f 0) _ o))

variable {H : Type*} [Category* H] {F : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤ H}
  {V : ∀ x : ((schemePoints (CommRingCat.of k)).obj X.obj).Elements,
    H ⥤ ((SSet.truncation 2).obj (moduleCategory (affineResolved x.1))).HomotopyCategory}
  (e : ∀ x, F ⋙ V x ≅ pointClasses x)

include e in
/-- The same, for the values of a functor. -/
theorem exists_value_eq_iff
    (hb : Function.Bijective (pullbackSectionHom (affinePointHom x).hom.left (L.obj.X 0)
      (U := ⊤) (V := ⊤) le_rfl)) (α : (V x).obj (F.obj K) ⟶ (V x).obj (F.obj L)) :
    ∃ g : Γ(L.obj.X 0, ⊤), ∀ φ : K ⟶ L,
      (V x).map (F.map φ) = α ↔ (φ.hom.f 0).app ⊤ o = g := by
  obtain ⟨g, hg⟩ := exists_pointClass_eq_iff x hK hL o hb
    ((e x).inv.app K ≫ α ≫ (e x).hom.app L)
  refine ⟨g, fun φ => Iff.trans ?_ (hg φ)⟩
  have h := NatIso.naturality_1 (e x) φ
  refine ⟨fun h' => h.symm.trans (congrArg (fun β => (e x).inv.app K ≫ β ≫ (e x).hom.app L) h'),
    fun h' => ?_⟩
  exact (cancel_mono ((e x).hom.app L)).1 ((cancel_epi ((e x).inv.app K)).1 (h.trans h'))

omit hK hL

variable (hV : ∀ {x y} (_ : x ⟶ y) {A B : H} {α β : A ⟶ B},
    (V x).map α = (V x).map β → (V y).map α = (V y).map β)
  {N : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
  (hN : ∀ n : ℤ, n ≠ 0 → Limits.IsZero (N.obj.X n))
  {hO : (Modules.structureModule X.obj.left).IsInvertible}
  (γ : F.obj (lineComplex _ hO) ⟶ F.obj N) [X.obj.left.IsSeparated]

include e hV hN

/-- Over an affine open, maps out of the structure sheaf are sections. -/
theorem exists_value_part_eq_iff {U : X.obj.left.Opens} (hU : IsAffineOpen U) :
    ∃ g : Γ((openPart U).obj (N.obj.X 0), ⊤), ∀ φ : lineComplex _ hO ⟶ kFlatPart hU N,
      (φ.hom.f 0).app ⊤ (oneSection hO) = g ↔ ∀ x, x.2.left ⁻¹ᵁ U = ⊤ →
        (V x).map (F.map φ) = (V x).map (γ ≫ F.map (toKFlatPart hU N)) := by
  obtain ⟨B, j, hj, hr⟩ := exists_algSpec_range_eq hU
  let x₀ := ((schemePoints (CommRingCat.of k)).obj X.obj).elementsMk B j
  obtain ⟨g, hg⟩ := exists_value_eq_iff x₀ (L := kFlatPart hU N)
    (fun n hn => isZero_single_obj_X (up ℤ) 0 _ n hn)
    (fun n hn => (openPart U).map_isZero (hN n hn)) (oneSection hO) e
    (bijective_pullbackSection_openPart j.left hr _)
    ((V x₀).map (γ ≫ F.map (toKFlatPart hU N)))
  refine ⟨g, fun φ => ⟨fun h x hx => ?_, fun h => (hg φ).1 (h x₀ ?_)⟩⟩
  · obtain ⟨f, hf, -⟩ := existsUnique_algSpec_lift j x.2 (by
      rw [hr]
      rintro _ ⟨q, rfl⟩
      exact hx.ge (trivial : q ∈ (⊤ : TopologicalSpace.Opens _)))
    exact hV (CategoryOfElements.homMk x₀ x f hf) ((hg φ).2 h)
  · exact top_le_iff.1 fun q _ => hr.le ⟨q, rfl⟩

/-- **Maps out of the structure sheaf are those of a section**, at the affine points that land in
an affine open. -/
theorem exists_hom_value_eq :
    ∃ φ : lineComplex _ hO ⟶ N, ∀ x (U : X.obj.left.Opens), IsAffineOpen U → x.2.left ⁻¹ᵁ U = ⊤ →
      (V x).map (F.map φ) = (V x).map γ := by
  choose g hg using fun (U : X.obj.left.Opens) (hU : IsAffineOpen U) =>
    exists_value_part_eq_iff e hV hN γ hU
  obtain ⟨s, hs⟩ := exists_section_of_affineOpens (N.obj.X 0) g fun U U' hU hU' h => by
    obtain ⟨φ, hφ⟩ := exists_hom_oneSection_eq hO (L := kFlatPart hU N)
      (fun n hn => (openPart U).map_isZero (hN n hn)) (g U hU)
    have h₁ : ((φ ≫ kFlatPartRes hU hU' N h).hom.f 0).app ⊤ (oneSection hO) =
        partRes h (N.obj.X 0) ⊤ (g U hU) :=
      congrArg (partRes h (N.obj.X 0) ⊤) hφ
    refine h₁.symm.trans ((hg U' hU' _).2 fun x hx => ?_)
    have hxU : x.2.left ⁻¹ᵁ U = ⊤ := top_le_iff.1 fun q _ =>
      h (hx.ge (trivial : q ∈ (⊤ : TopologicalSpace.Opens _)))
    rw [F.map_comp, (V x).map_comp, (hg U hU φ).1 hφ x hxU, ← (V x).map_comp, Category.assoc,
      ← F.map_comp, toKFlatPart_comp_kFlatPartRes]
  obtain ⟨φ, hφ⟩ := exists_hom_oneSection_eq hO hN s
  refine ⟨φ, fun x U hU hx => ?_⟩
  have h₁ : ((φ ≫ toKFlatPart hU N).hom.f 0).app ⊤ (oneSection hO) = g U hU :=
    (congrArg (((toOpenPart U).app (N.obj.X 0)).app ⊤) hφ).trans (hs U hU)
  have h₂ := (hg U hU _).1 h₁ x hx
  have h₃ : IsIso ((V x).map (F.map (toKFlatPart hU N))) := by
    have := isIso_kFlatPullback_map_toKFlatPart hU N (affinePointHom x).hom.left hx
    exact (NatIso.isIso_map_iff (e x) (toKFlatPart hU N)).2
      (inferInstanceAs (IsIso ((affineResolution x.1 ⋙ hoModules (affineResolved x.1)).map
        ((pointPullback x).map (toKFlatPart hU N)))))
  rw [F.map_comp, (V x).map_comp, (V x).map_comp] at h₂
  exact (cancel_mono _).1 h₂

end DerivedGeometry
