import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# The families of twisted bundles on `Bun_G`

The comparison maps of associated bundles, and of their twists by a bundle on the curve, along
arrows of `Bun C G` are compatible with identities and composition and natural in the
representation, so `P ↦ V_P ⊗ L` is a family of vector bundles over the stack `Bun C G`, and
`P ↦ D(V_P ⊗ L)` has a class in the group of line bundles on the stack.

## Main definitions

* `ClassicalLanglands.Bun.repFamily`, `ClassicalLanglands.Bun.repClass`.

## Main results

* `ClassicalLanglands.Bun.twistedBundleComparison_natural`
* `ClassicalLanglands.Bun.detCohomologyModule_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- Equal maps make the same square. -/
theorem IsPullbackSquare.congr {X Y : Scheme.{u}} {g : X ⟶ Y} {M N : Y.Modules}
    {M' N' : X.Modules} {u : M ⟶ N} {u' : M' ⟶ N'} {l l' : (pullback g).obj M ⟶ M'}
    {r r' : (pullback g).obj N ⟶ N'} (h : IsPullbackSquare g u u' l r) (hl : l' = l)
    (hr : r' = r) : IsPullbackSquare g u u' l' r' := by
  subst hl hr; exact h

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type*} [Category Y] {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop}

/-- The identification along a composite is inverse to that of two inverse images in turn with
the inverse image along the composite. -/
theorem totalCompIso_eq_symm (f : X ⟶ Spec (.of k)) {S S' S'' : Over (Spec (.of k))}
    (φ : S'' ⟶ S') (ψ : S' ⟶ S) (χ : S'' ⟶ S) (h : χ = φ ≫ ψ) (E : (Total f S).Modules)
    (e : totalMap f φ ≫ totalMap f ψ = totalMap f χ) :
    totalCompIso f φ ψ χ h E = (Scheme.Modules.pullbackCompCongrIso e E).symm := by
  refine Iso.ext ?_
  rw [totalCompIso, Scheme.Modules.pullbackCompCongrIso]
  generalize totalMap_comp f h = e'
  revert e e'
  generalize totalMap f χ = t
  rintro e rfl
  simp -implicitDefEqProofs [Scheme.Modules.pullbackCongr]

/-- An equation of composite maps as an equation of isomorphisms. -/
theorem eq_trans_of_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    {Q R : D} (K' : Q ≅ F.obj A) (K : F.obj A ≅ Q) (hK : K' = K.symm) (u : A ≅ B)
    (v : F.obj B ≅ R) (w : Q ≅ R) (h : F.map u.hom ≫ v.hom = K.hom ≫ w.hom) :
    w = K' ≪≫ F.mapIso u ≪≫ v := by
  subst hK
  ext
  simp [h]

/-- The maps of total spaces over a composite of arrows. -/
theorem totalMap_map_comp (f : X ⟶ Spec (.of k)) (π : Y ⥤ Over (Spec (.of k))) {a b c : Y}
    (g : a ⟶ b) (h : b ⟶ c) :
    totalMap f (π.map g) ≫ totalMap f (π.map h) = totalMap f (π.map (g ≫ h)) :=
  (totalMap_comp f (π.map_comp g h)).symm

/-- A family from comparison maps that are isomorphisms and compose. -/
def StackFamily.ofHom (obj : ∀ y, (Total f (π.obj y)).Modules) (prop : ∀ y, P (π.obj y) (obj y))
    (m : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).obj (obj b) ⟶ obj a)
    (hm : ∀ {a b : Y} (g : a ⟶ b), IsIso (m g))
    (hid : ∀ a, m (𝟙 a) = (totalIdIso f (π.map (𝟙 a)) (π.map_id a) (obj a)).hom)
    (hcomp : ∀ {a b c : Y} (g : a ⟶ b) (h : b ⟶ c),
      Scheme.Modules.IsPullbackComp (totalMap f (π.map g)) (totalMap f (π.map h))
        (totalMap_map_comp f π g h) (m h) (m g) (m (g ≫ h))) :
    StackFamily f π P where
  obj := obj
  prop := prop
  map g := @asIso _ _ _ _ (m g) (hm g)
  map_id a := Iso.ext (hid a)
  map_comp {a b c} g h := eq_trans_of_comp_eq _ _ _
    (totalCompIso_eq_symm f (π.map g) (π.map h) (π.map (g ≫ h)) (π.map_comp g h) (obj c)
      (totalMap_map_comp f π g h))
    _ _ _ (by rw [asIso_hom, asIso_hom, asIso_hom]; exact hcomp g h)

end AlgebraicGeometry.DetCohomology

namespace ClassicalLanglands

section Tensor

open Scheme.Modules hiding pullback

variable {X Y Z : Scheme.{u}}

/-- A tensor product of identifications along an identity is one. -/
theorem tensorPullback_id (g : X ⟶ X) (e : g = 𝟙 X) (M N : X.Modules) :
    Scheme.Modules.tensorPullback g M N ≫ Scheme.Modules.tensorMap
        ((Scheme.Modules.pullbackCongr e).hom.app M ≫ (Scheme.Modules.pullbackId X).hom.app M)
        ((Scheme.Modules.pullbackCongr e).hom.app N ≫ (Scheme.Modules.pullbackId X).hom.app N) =
      (Scheme.Modules.pullbackCongr e).hom.app _ ≫ (Scheme.Modules.pullbackId X).hom.app _ := by
  -- for a further proof, so that the kernel need not compare two proofs below `pullbackCongr`
  generalize e = w
  subst e
  refine Scheme.Modules.pullback_tensor_hom_ext fun U x y => ?_
  have hid : ∀ (Q : X.Modules) (z : Γ(Q, U)),
      ((Scheme.Modules.pullbackCongr w).hom.app Q ≫
        (Scheme.Modules.pullbackId X).hom.app Q).app ((𝟙 X : X ⟶ X) ⁻¹ᵁ U)
          (Scheme.Modules.pullbackSec (𝟙 X) Q U z) = z := fun Q z => by
    have key := unit_conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom Q
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at key
    exact (congr(($key).app U z)).symm
  refine (Scheme.Modules.tensorPullback_tensorMap_pullbackSec _ _ _ x y).trans ?_
  exact (congrArg₂ Scheme.Modules.tmul (hid M x) (hid N y)).trans (hid _ _).symm

/-- A square of comparisons of one factor gives one of the tensor products. -/
theorem tensorPullback_natural_left (g : X ⟶ Y) {M M' N : Y.Modules} {A A' B : X.Modules}
    (f : M ⟶ M') (m : (Scheme.Modules.pullback g).obj M ⟶ A)
    (m' : (Scheme.Modules.pullback g).obj M' ⟶ A') (n : (Scheme.Modules.pullback g).obj N ⟶ B)
    {f' : A ⟶ A'} (h : Scheme.Modules.IsPullbackSquare g f f' m m') :
    Scheme.Modules.IsPullbackSquare g (Scheme.Modules.tensorMap f (𝟙 N))
      (Scheme.Modules.tensorMap f' (𝟙 B))
      (Scheme.Modules.tensorPullback g M N ≫ Scheme.Modules.tensorMap m n)
      (Scheme.Modules.tensorPullback g M' N ≫ Scheme.Modules.tensorMap m' n) := by
  unfold Scheme.Modules.IsPullbackSquare at *
  rw [← Category.assoc ((Scheme.Modules.pullback g).map _), tensorPullback_natural,
    Category.assoc, Category.assoc, ← Scheme.Modules.tensorMap_comp, h,
    CategoryTheory.Functor.map_id, Category.id_comp, ← Scheme.Modules.tensorMap_comp,
    Category.comp_id]

/-- A tensor product of identifications along an identity of bases is one. -/
theorem tensorPullback_totalIdIso {k : Type u} [Field k] {W : Scheme.{u}}
    {f : W ⟶ Spec (CommRingCat.of k)} {S : Over (Spec (CommRingCat.of k))} (φ : S ⟶ S)
    (h : φ = 𝟙 S) {M N : (DetCohomology.Total f S).Modules}
    {a : (Scheme.Modules.pullback (totalMap f φ)).obj M ⟶ M}
    {b : (Scheme.Modules.pullback (totalMap f φ)).obj N ⟶ N}
    (ha : a = (DetCohomology.totalIdIso f φ h M).hom)
    (hb : b = (DetCohomology.totalIdIso f φ h N).hom) :
    Scheme.Modules.tensorPullback (totalMap f φ) M N ≫
        Scheme.Modules.tensorMap a b =
      (DetCohomology.totalIdIso f φ h (Scheme.Modules.tensorObj M N)).hom := by
  rw [ha, hb, DetCohomology.totalIdIso, DetCohomology.totalIdIso, DetCohomology.totalIdIso,
    Scheme.Modules.pullbackIdCongrIso_hom, Scheme.Modules.pullbackIdCongrIso_hom,
    Scheme.Modules.pullbackIdCongrIso_hom]
  exact tensorPullback_id _ (DetCohomology.totalMap_id f h) M N

end Tensor

namespace Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b c : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The comparison along an identity is the identification of the inverse image. -/
theorem associatedBundleMap_id (V : FDComod.{u, u} k H) :
    associatedBundleMap V (𝟙 a) =
      (DetCohomology.totalIdIso C.hom (Hom.base (𝟙 a)) rfl (a.torsor.associatedBundle V)).hom := by
  obtain ⟨hg, hq, he, h⟩ := associatedBundleMap_eq V (𝟙 a)
  refine (h.trans (comparisonHom_id _ _ _ _ V _ hg _ hq he (DetCohomology.totalMap_id _ rfl)
    rfl)).trans ?_
  exact (Scheme.Modules.pullbackIdCongrIso_hom _ _).symm

/-- The comparison is natural in the representation. -/
theorem associatedBundleMap_natural {V W : FDComod.{u, u} k H} (f : V ⟶ W) (φ : a ⟶ b) :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom φ.base)
      ((associatedBundleFunctor (C ⊗ b.base).hom b.torsor.proj.left b.torsor.schemeAct
        b.torsor.schemeAct_proj).map f)
      ((associatedBundleFunctor (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
        a.torsor.schemeAct_proj).map f)
      (associatedBundleMap V φ) (associatedBundleMap W φ) := by
  unfold Scheme.Modules.IsPullbackSquare
  obtain ⟨hg, hq, he, hW⟩ := associatedBundleMap_eq W φ
  obtain ⟨_, _, _, hV⟩ := associatedBundleMap_eq V φ
  rw [hV, hW]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction
    (totalMap C.hom φ.base)).homEquiv_naturality_left_symm _ _).symm.trans ?_
  refine (congrArg _ ((associatedBundleComparison _ _ _ _ _ _ _ _ _ hg _ hq he).naturality f)).trans
    ?_
  exact (Scheme.Modules.pullbackPushforwardAdjunction
    (totalMap C.hom φ.base)).homEquiv_naturality_right_symm _ _

variable (L : C.left.Modules)

theorem fromCurvePullback_id {S : Over (Spec (CommRingCat.of k))} (φ : S ⟶ S) (h : φ = 𝟙 S) :
    (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ) L).hom =
      (DetCohomology.totalIdIso C.hom φ h (fromCurve C.hom S L)).hom := by
  have key : ∀ (g : DetCohomology.Total C.hom S ⟶ DetCohomology.Total C.hom S) (e : g = 𝟙 _)
      (w : g ≫ pullback.fst C.hom S.hom = pullback.fst C.hom S.hom),
      (Scheme.Modules.pullbackCompCongrIso w L).hom =
        (Scheme.Modules.pullbackCongr e).hom.app _ ≫
          (Scheme.Modules.pullbackId _).hom.app _ := by
    intro g e w
    generalize e = e'
    subst e
    rw [Scheme.Modules.pullbackCompCongrIso_hom]
    refine Scheme.Modules.pullback_pullback_hom_ext _ _ fun U x => ?_
    refine (congrArg (((Scheme.Modules.pullbackCongr w).hom.app L).app _)
      (Scheme.Modules.pullbackComp_pullbackSec _ _ L x)).trans ?_
    refine (Scheme.Modules.pullbackCongr_pullbackSec w L le_rfl x).trans ?_
    refine (ConcreteCategory.congr_hom (((Scheme.Modules.pullback _).obj L).presheaf.map_id
      (op _)) _).trans ?_
    have key := unit_conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (DetCohomology.Total C.hom S)))
      (Scheme.Modules.pullbackId _).hom (fromCurve C.hom S L)
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at key
    exact congr(($key).app (pullback.fst C.hom S.hom ⁻¹ᵁ U)
      (Scheme.Modules.pullbackSec (pullback.fst C.hom S.hom) L U x))
  refine (key _ (DetCohomology.totalMap_id C.hom h) _).trans ?_
  exact (Scheme.Modules.pullbackIdCongrIso_hom _ _).symm

theorem twistedBundleComparison_id (V : FDComod.{u, u} k H) :
    twistedBundleComparison V L (𝟙 a) =
      (DetCohomology.totalIdIso C.hom (Hom.base (𝟙 a)) rfl (twistedBundle V L a)).hom := by
  exact (twistedBundleComparison_eq V L (𝟙 a)).trans (tensorPullback_totalIdIso _ _
    (associatedBundleMap_id V) (fromCurvePullback_id L _ rfl))

/-- The twisted comparisons are natural in the representation. -/
theorem twistedBundleComparison_natural {V W : FDComod.{u, u} k H} (f : V ⟶ W) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
        (Scheme.Modules.tensorMap
          ((associatedBundleFunctor (C ⊗ b.base).hom b.torsor.proj.left b.torsor.schemeAct
            b.torsor.schemeAct_proj).map f) (𝟙 (fromCurve C.hom b.base L))) ≫
        twistedBundleComparison W L φ =
      twistedBundleComparison V L φ ≫ Scheme.Modules.tensorMap
          ((associatedBundleFunctor (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
            a.torsor.schemeAct_proj).map f) (𝟙 (fromCurve C.hom a.base L)) := by
  -- The schemes are spelled as in `twistedBundleComparison_eq`: otherwise the kernel unfolds
  -- composites.
  have h := tensorPullback_natural_left (totalMap C.hom φ.base)
    (M := b.torsor.associatedBundle V) (M' := b.torsor.associatedBundle W)
    (A := a.torsor.associatedBundle V) (A' := a.torsor.associatedBundle W)
    (N := (Scheme.Modules.pullback (X := DetCohomology.Total C.hom b.base)
      (pullback.fst C.hom b.base.hom)).obj L)
    (B := (Scheme.Modules.pullback (X := DetCohomology.Total C.hom a.base)
      (pullback.fst C.hom a.base.hom)).obj L) _ _ _
    (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) L).hom
    (associatedBundleMap_natural (a := a) (b := b) f φ)
  exact h.congr (twistedBundleComparison_eq V L φ) (twistedBundleComparison_eq W L φ)

variable {L}

/-- The family `P ↦ V_P ⊗ L` on `Bun_G`. -/
def repFamily (V : FDComod.{u, u} k H) (hL : L.IsVectorBundle) :
    DetCohomology.StackFamily C.hom
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      fun _ E => E.IsVectorBundle :=
  DetCohomology.StackFamily.ofHom (π := Bun.toBase) (twistedBundle V L)
    (fun a => isVectorBundle_twistedBundle a V hL) (fun g => twistedBundleComparison V L g)
    (fun g => isIso_twistedBundleComparison V L g) (fun _ => twistedBundleComparison_id L V)
    (fun g h => twistedBundleComparison_comp V L g h)

/-- The family of twisted bundles along an arrow. -/
theorem repFamily_map_hom (V : FDComod.{u, u} k H) (hL : L.IsVectorBundle) (φ : a ⟶ b) :
    ((repFamily V hL).map φ).hom = twistedBundleComparison V L φ :=
  rfl

@[simp]
theorem repFamily_obj (V : FDComod.{u, u} k H) (hL : L.IsVectorBundle)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (repFamily V hL).obj a = twistedBundle V L a :=
  rfl

variable (C) [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

/-- The class of `P ↦ D(V_P ⊗ L)` among the line bundles on `Bun_G`. -/
def repClass (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    (StackModule.IsoClass
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))ˣ :=
  (repFamily V hL).detClass (DetCohomology.detBaseChangeData C.hom)

variable {C}

/-- `P ↦ D(V_P ⊗ L)` is the determinant line bundle of the family of twisted bundles. -/
theorem detCohomologyModule_eq (V : FDComod.{u, u} k H) (hL : L.IsVectorBundle) :
    detCohomologyModule V L =
      (repFamily V hL).detModule (DetCohomology.detBaseChangeData C.hom) := by
  obtain ⟨_, _, _, e⟩ := (isPerfectTwist_curve hL).exists_detCohomologyModule_eq V
  exact e.trans (StackModule.mk_congr fun g => congrArg (detBaseChange g.base _ ≫ ·)
    (detCohomologyHom_of_isIso (twistedBundleComparison V L g)))

end Bun

end ClassicalLanglands
