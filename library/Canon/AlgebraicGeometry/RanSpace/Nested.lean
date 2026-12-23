import Canon.AlgebraicGeometry.RanSpace.Unital
import Canon.AlgebraicGeometry.RanSpace.FactorizationModule
import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending
import Mathlib.CategoryTheory.Subfunctor.Image

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace AlgebraicGeometry.Prestack

variable {X B : Scheme.{u}} (p : X ⟶ B)
/-- The fiber product of `Ran⊆` with itself along `pr_small` and `pr_big`: pairs
`((x' ⊆ x''), (x ⊆ x'))` of points of `Ran⊆`, `pr_small` of the first equal to `pr_big` of the
second; the triples `x ⊆ x' ⊆ x''`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.3, unnumbered.
Catalogue: rt-con-moduli-space-ran-2-triples-nested-finite-subsets. -/
def ranSubsetTwo : Subfunctor ((ranSubset p).toFunctor ⊗ (ranSubset p).toFunctor) where
  obj _ := {q | q.1.1.1 = q.2.1.2}
  map f q (hq : q.1.1.1 = q.2.1.2) := congrArg ((ran p).map f) hq

/-- `pr_big2 : Ran⊆² → Ran⊆`, `(x ⊆ x' ⊆ x'') ↦ (x' ⊆ x'')`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.3, unnumbered.
Catalogue: rt-con-moduli-space-ran-2-triples-nested-finite-subsets. -/
def ranSubsetTwoBig : (ranSubsetTwo p).toFunctor ⟶ (ranSubset p).toFunctor :=
  (ranSubsetTwo p).ι ≫ fst _ _
/-- `pr_small2 : Ran⊆² → Ran⊆`, `(x ⊆ x' ⊆ x'') ↦ (x ⊆ x')`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.3, unnumbered.
Catalogue: rt-con-moduli-space-ran-2-triples-nested-finite-subsets. -/
def ranSubsetTwoSmall : (ranSubsetTwo p).toFunctor ⟶ (ranSubset p).toFunctor :=
  (ranSubsetTwo p).ι ≫ snd _ _

/-- `pr_comp : Ran⊆² → Ran⊆`, `(x ⊆ x' ⊆ x'') ↦ (x ⊆ x'')`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.3, unnumbered.
Catalogue: rt-con-moduli-space-ran-2-triples-nested-finite-subsets. -/
def ranSubsetComp : (ranSubsetTwo p).toFunctor ⟶ (ranSubset p).toFunctor :=
  Subfunctor.lift (lift (ranSubsetTwoSmall p ≫ ranSubsetSmall p)
    (ranSubsetTwoBig p ≫ ranSubsetBig p)) <| by
    rintro S _ ⟨q, rfl⟩ _ ha
    exact q.1.1.2 ((congrArg Subtype.val (q.2 : q.1.1.1.1 = q.1.2.1.2)) ▸ q.1.2.2 ha)

variable {p} {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (z : Z ⟶ ran p)
/-- `Z⊆ = Z ×_{Ran} Ran⊆` for `z : Z → Ran`, along `pr_small`: the `(ζ, x ⊆ x')`, `z(ζ) = x`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.6, unnumbered.
Catalogue: rt-con-space-z-z-maps-prsmall-z-prbig-diagz. -/
def ranSubsetOver : Subfunctor (Z ⊗ (ranSubset p).toFunctor) where
  obj S := {q | z.app S q.1 = q.2.1.1}
  map {_ V} f q (hq : _ = _) := show z.app V (Z.map f q.1) = (ran p).map f q.2.1.1 from
    (NatTrans.naturality_apply z f q.1).trans (congrArg ((ran p).map f) hq)

/-- `pr_small,Z : Z⊆ → Z`, `(ζ, x ⊆ x') ↦ ζ`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.6, unnumbered.
Catalogue: rt-con-space-z-z-maps-prsmall-z-prbig-diagz. -/
def ranSubsetOverSmall : (ranSubsetOver z).toFunctor ⟶ Z := (ranSubsetOver z).ι ≫ fst _ _
/-- `pr_big : Z⊆ → Ran⊆ → Ran`, `(ζ, x ⊆ x') ↦ x'`; `Z⊆` is a space over `Ran` via it.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.6, unnumbered.
Catalogue: rt-con-space-z-z-maps-prsmall-z-prbig-diagz. -/
def ranSubsetOverBig : (ranSubsetOver z).toFunctor ⟶ ran p :=
  (ranSubsetOver z).ι ≫ snd _ _ ≫ ranSubsetBig p
/-- `diag_Z : Z → Z⊆`, `ζ ↦ (ζ, z(ζ) ⊆ z(ζ))`, induced by `diag : Ran → Ran⊆`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.6, unnumbered.
Catalogue: rt-con-space-z-z-maps-prsmall-z-prbig-diagz. -/
def ranSubsetOverDiag : Z ⟶ (ranSubsetOver z).toFunctor :=
  Subfunctor.lift (lift (𝟙 Z) (z ≫ ranDiag p)) fun _ _ ⟨_, h⟩ => h ▸ rfl

/-- `Z⊆² = (Z⊆)⊆ = Z⊆ ×_{pr_big, Ran, pr_small} Ran⊆`, the `(ζ, x ⊆ x', x' ⊆ x'')`, `z(ζ) = x`,
over `Ran` via `pr_big2 : (…) ↦ x''`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.9, unnumbered.
Catalogue: rt-con-space-z-associativity-ins-unit. -/
def ranSubsetOverTwo : Subfunctor ((ranSubsetOver z).toFunctor ⊗ (ranSubset p).toFunctor) where
  obj _ := {q | q.1.1.2.1.2 = q.2.1.1}
  map f q (hq : q.1.1.2.1.2 = q.2.1.1) := congrArg ((ran p).map f) hq

/-- `pr_comp,Z : Z⊆² → Z⊆`, `(ζ, x ⊆ x', x' ⊆ x'') ↦ (ζ, x ⊆ x'')` (from `pr_comp`).
See more: GLC II (Kac–Moody localization and the FLE), §11.2.9, unnumbered.
Catalogue: rt-con-space-z-associativity-ins-unit. -/
def ranSubsetOverComp : (ranSubsetOverTwo z).toFunctor ⟶ (ranSubsetOver z).toFunctor where
  app _ := TypeCat.ofHom fun q => ⟨(q.1.1.1.1, ⟨(q.1.1.1.2.1.1, q.1.2.1.2), fun _ ha =>
    q.1.2.2 ((congrArg Subtype.val (q.2 : q.1.1.1.2.1.2 = q.1.2.1.1)) ▸ q.1.1.1.2.2 ha)⟩),
    q.1.1.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
end AlgebraicGeometry.Prestack
namespace SSet.UnitalRanSheaf

variable {P : Type u} (A : UnitalRanSheaf P) {Z : Type u} (z : Z → Finset P)
/-- The points `(ζ, T)`, `z(ζ) ⊆ T`, of `Z⊆` for a set `Z` over `Ran^untl`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.8, unnumbered (eq. 11.7).
Catalogue: rt-con-functor-ins-unitz. -/
abbrev SubsetOver : Type u := {q : Z × Finset P // z q.1 ⊆ q.2}
/-- `ins.unit_Z : C_Z → C_{Z⊆}`, `(c_ζ)_ζ ↦ (ins_{z(ζ) ⊆ T}(c_ζ))_{(ζ, T)}`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.8, unnumbered (eq. 11.7).
Catalogue: rt-con-functor-ins-unitz. -/
def insUnitOver : (pi fun ζ => (A.obj (z ζ)).obj) ⟶ pi fun q : SubsetOver z => (A.obj q.1.2).obj :=
  pi.lift fun q => pi.π _ q.1.1 ≫ (A.ins q.2).hom
/-- `(diag_Z)^! : C_{Z⊆} → C_Z`, `(c_{(ζ, T)}) ↦ (c_{(ζ, z(ζ))})_ζ`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.8, unnumbered (eq. 11.7).
Catalogue: rt-con-functor-ins-unitz. -/
def diagOverPull : (pi fun q : SubsetOver z => (A.obj q.1.2).obj) ⟶ pi fun ζ => (A.obj (z ζ)).obj :=
  pi.lift fun ζ => pi.π (fun q : SubsetOver z => (A.obj q.1.2).obj) ⟨(ζ, z ζ), subset_rfl⟩

/-- `(pr_comp,Z)^! : C_{Z⊆} → C_{Z⊆²}`, `(c_{(ζ, T)}) ↦ (c_{(ζ, W)})_{((ζ, T), W)}`, `T ⊆ W`.
See more: GLC II (Kac–Moody localization and the FLE), §11.2.9, unnumbered.
Catalogue: rt-con-space-z-associativity-ins-unit. -/
def compOverPull : (pi fun q : SubsetOver z => (A.obj q.1.2).obj) ⟶
    pi fun r : SubsetOver (fun q : SubsetOver z => q.1.2) => (A.obj r.1.2).obj :=
  pi.lift fun r => pi.π (fun q : SubsetOver z => (A.obj q.1.2).obj)
    ⟨(r.1.1.1.1, r.1.2), r.1.1.2.trans r.2⟩
end SSet.UnitalRanSheaf

namespace SSet

open ComplementaryLemmas InfinityCat SatakeTheory

variable {P : Type u} {V : PresentableBase.{w, u}}

namespace UnitalFactorizationCategory

/-- A *unital factorization algebra* `R` in `C`: a lax unital functor from the unit factorization
category to `C`.  It consists of objects `R_S` of `C_S` with equivalences `R_S ⊠ R_T ≃ R_{S ∪ T}` for
disjoint `S` and `T`, where `R_∅` is the unit, and morphisms `R_S ⊠ 1 → R_T` for `S ⊆ T`, compatible with
each other in all degrees.  These are one section of the total infinity-category of `C`, over the finite
families of finite sets, which carries unions of disjoint sets to products.  The source takes the Ran
space of a curve; here the points form a set, without geometry.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.7.
Catalogue: rt-con-surrogate-factorization-category-c. -/
structure FactorizationAlgebra (C : LaxFactorizationCategory P V) where
  /-- The section `(S₁, …, Sₙ) ↦ (R_{S₁}, …, R_{Sₙ})`. -/
  toMap : nerve (PointFamily P) ⟶ C.total
  toMap_proj : toMap ≫ C.proj = 𝟙 _
  /-- `R_S ⊠ R_T ≃ R_{S ∪ T}` for disjoint `S` and `T`. -/
  isCoCartesianEdge (e : (nerve (PointFamily P)) _⦋1⦌) : PointFamily.IsUnionEdge e →
    IsCoCartesianEdge C.proj (toMap.app _ e)

namespace FactorizationAlgebra

variable {C C' : LaxFactorizationCategory P V} (R : FactorizationAlgebra C) (Φ : LaxUnitalFunctor C C')

/-- The object `R_S` of `C_S`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.7.
Catalogue: rt-con-surrogate-factorization-category-c. -/
def obj (S : Finset P) : (C.obj S).obj _⦋0⦌ :=
  ⟨R.toMap.app _ (PointFamily.single S).pt, (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app R.toMap_proj _) _)⟩

/-- `R` is the *unit* `1_C` of `C` if the morphisms `R_S ⊠ 1 → R_T` for `S ⊆ T` are equivalences too: the
lax unital functor from the unit factorization category is strictly unital.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.8.
Catalogue: rt-con-surrogate-factorization-category-c. -/
def IsUnit : Prop :=
  ∀ e, IsCoCartesianEdge C.proj (R.toMap.app _ e)

/-- The factorization algebra `Φ(R)` in `C'`, for a lax unital functor `Φ : C → C'`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.10.
Catalogue: rt-con-surrogate-factorization-category-c. -/
def map : FactorizationAlgebra C' where
  toMap := R.toMap ≫ Φ.toMap
  toMap_proj := by rw [Category.assoc, Φ.toMap_proj, R.toMap_proj]
  isCoCartesianEdge e he :=
    have h : C.proj.app _ (R.toMap.app _ e) = e :=
      ConcreteCategory.congr_hom (NatTrans.congr_app R.toMap_proj _) e
    Φ.isCoCartesianEdge _ ((congrArg PointFamily.IsUnionEdge h).mpr he) (R.isCoCartesianEdge e he)

/-- A unital *factorization `R`-module* `M` at the finite set `z`: objects `M_T` of `C_T` for `T ⊇ z` with
equivalences `R_S ⊠ M_T ≃ M_{S ∪ T}` for `S` disjoint from `T`, and morphisms `M_T ⊠ 1 → M_T'` for
`T ⊆ T'`, compatible with each other and with those of `R` in all degrees.  These are one functor to the
total infinity-category of `C`, on the finite families of finite sets with a marked member that contains
`z`, or none, where the value is that of `R`.  The source takes the Ran space of a curve; here the points
form a set, without geometry, so that `M_T` is the product of `M_z` and `R_{T ∖ z}`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.9.
Catalogue: rt-con-surrogate-factorization-category-c. -/
structure Module (z : Finset P) where
  /-- The functor `(S₁, …, T, …, Sₙ) ↦ (R_{S₁}, …, M_T, …, R_{Sₙ})`. -/
  toMap : nerve (MarkedFamily z) ⟶ C.total
  toMap_proj : toMap ≫ C.proj = MarkedFamily.toFamilies z
  /-- Without a marked member the value is that of `R`. -/
  toMap_unmarked : MarkedFamily.ofFamilies z ≫ toMap = R.toMap
  /-- `R_S ⊠ M_T ≃ M_{S ∪ T}` for disjoint `S` and `T`. -/
  isCoCartesianEdge (e : (nerve (MarkedFamily z)) _⦋1⦌) :
    PointFamily.IsUnionEdge ((MarkedFamily.toFamilies z).app _ e) →
      IsCoCartesianEdge C.proj (toMap.app _ e)

/-- The factorization `Φ(R)`-module `Φ(M)` in `C'`, for a lax unital functor `Φ : C → C'`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.15, (C.52).
Catalogue: rt-con-surrogate-factorization-category-c. -/
def Module.map {R : FactorizationAlgebra C} {z : Finset P} (M : R.Module z) : (R.map Φ).Module z where
  toMap := M.toMap ≫ Φ.toMap
  toMap_proj := by rw [Category.assoc, Φ.toMap_proj, M.toMap_proj]
  toMap_unmarked := by rw [← Category.assoc, M.toMap_unmarked]; rfl
  isCoCartesianEdge e he :=
    have h : C.proj.app _ (M.toMap.app _ e) = (MarkedFamily.toFamilies z).app _ e :=
      ConcreteCategory.congr_hom (NatTrans.congr_app M.toMap_proj _) e
    Φ.isCoCartesianEdge _ ((congrArg PointFamily.IsUnionEdge h).mpr he) (M.isCoCartesianEdge e he)

/-- The infinity-category of factorization `R`-modules at `z`: a morphism is a transformation of functors
to the total infinity-category of `C` that lies over the families and is the identity on `R`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.9.
Catalogue: rt-con-surrogate-factorization-category-c. -/
def modules (z : Finset P) : ((ihom (nerve (MarkedFamily z))).obj C.total).Subcomplex :=
  mapsExtending (MarkedFamily.ofFamilies z) (MarkedFamily.toFamilies z) C.proj R.toMap ⊓
    InfinityCat.fullSubcomplex _ (Set.range fun M : R.Module z => homVertexEquiv _ _ M.toMap)

theorem range_modules_le (z : Finset P) :
    Subcomplex.range ((R.modules z).ι ≫ (ihom _).map Φ.toMap) ≤ (R.map Φ).modules z := by
  have key {X Y S T : SSet.{u}} {A : X.Subcomplex} {p : X ⟶ S} {s : S _⦋0⦌} (h : A ≤ fibre p s)
      {F : X ⟶ Y} {q : Y ⟶ T} {g : S ⟶ T} (hF : F ≫ q = p ≫ g) :
      Subcomplex.range (A.ι ≫ F) ≤ fibre q (g.app _ s) := by
    refine range_le_fibre _ _ _ ?_
    rw [Category.assoc, hF, ← Subcomplex.homOfLE_ι h, Category.assoc, ← Category.assoc _ p,
      fibre_ι_comp, const_comp, comp_const]
  refine le_inf (le_inf ?_ ?_) ?_
  · exact key (g := 𝟙 _) (inf_le_left.trans inf_le_left)
      (((ihom _).map_comp _ _).symm.trans
        ((congrArg (ihom _).map Φ.toMap_proj).trans (Category.comp_id _).symm))
  · exact key (g := (ihom _).map Φ.toMap) (inf_le_left.trans inf_le_right)
      (NatTrans.naturality _ _)
  · refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨M, hM⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    exact ⟨M.map Φ, congrArg (((ihom _).map Φ.toMap).app _) hM⟩

/-- The functor from `R`-modules at `z` to `Φ(R)`-modules at `z`, for a lax unital functor `Φ`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.15, (C.52).
Catalogue: rt-con-surrogate-factorization-category-c. -/
def mapModules (z : Finset P) : (R.modules z : SSet.{u}) ⟶ (R.map Φ).modules z :=
  Subcomplex.lift _ (R.range_modules_le Φ z)

/-- A lax unital functor `F : D → C` *exhibits `D` as the factorization category of `R`-modules* in `C`,
with `F` the functor that forgets the action: it carries the unit `1_D` of `D` to `R`, and at every finite
set its functor from the `1_D`-modules, which are the objects of `D`, to the `R`-modules is an equivalence.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.15.
Catalogue: rt-con-surrogate-factorization-category-c. -/
def IsModuleCategory {D : LaxFactorizationCategory P V} (F : LaxUnitalFunctor D C) : Prop :=
  ∃ E : FactorizationAlgebra D, E.IsUnit ∧ AreNaturallyEquivalentOver C.proj (E.map F).toMap R.toMap ∧
    ∀ z, IsEquivalence (E.mapModules F z)

end FactorizationAlgebra

end UnitalFactorizationCategory

variable (P V) in
/-- The *surrogate factorization category* `C` of the modules over the factorization algebra `Ω(R)^Op` in
`IndCoh*(Op^mer_Ǧ) ⊗ Rep(M̌)`, where `Ω(R)^Op` is the image of the factorization algebra `Ω(R)^spec` in
`Rep(Ǧ) ⊗ Rep(M̌)` under `ι^IndCoh ∘ ((r^reg)_* ⊗ Id)`.  Here the two factorization categories, the functor
and the algebra `Ω(R)^spec` are arbitrary.
See more: GLC III: Compatibility with parabolic induction, §6.1.3-6.1.4, eq. (6.3).
Catalogue: rt-con-surrogate-factorization-category-c. -/
structure SurrogateFactorizationCategory where
  /-- `Rep(Ǧ) ⊗ Rep(M̌)`. -/
  spec : UnitalFactorizationCategory P V
  /-- `IndCoh*(Op^mer_Ǧ) ⊗ Rep(M̌)`. -/
  oper : UnitalFactorizationCategory P V
  /-- `ι^IndCoh ∘ ((r^reg)_* ⊗ Id)`. -/
  toOper : LaxUnitalFunctor spec.toLaxFactorizationCategory oper.toLaxFactorizationCategory
  /-- `Ω(R)^spec`. -/
  omegaSpec : UnitalFactorizationCategory.FactorizationAlgebra spec.toLaxFactorizationCategory
  /-- `C`. -/
  carrier : LaxFactorizationCategory P V
  /-- The functor that forgets the action of `Ω(R)^Op`. -/
  forget : LaxUnitalFunctor carrier oper.toLaxFactorizationCategory
  /-- `C` is the factorization category of `Ω(R)^Op`-modules. -/
  isModuleCategory : (omegaSpec.map toOper).IsModuleCategory forget

end SSet
