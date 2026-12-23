import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian.LineBundles
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Descent.Linearisation
import Canon.Lemmas.ClassicalLanglands.StackLineBundle
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The line bundle of the Pfaffians is unique

The sections of the line bundle `P ↦ Pf(W_P ⊗ L)` over affine opens are the elements of the
Pfaffians, so two such line bundles are isomorphic.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_iso_affineOpens`: compatible linear equivalences between
  the sections on affine opens extend to an isomorphism.
* `AlgebraicGeometry.Bun.PfaffianLineBundles.nonempty_pf_iso`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ComplementaryLemmas

section Clifford

open CliffordAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}

/-- The products of the vectors of a generating set generate the Clifford algebra. -/
theorem span_range_prod_ι {ι' : Type*} {v : ι' → V} (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R (Set.range fun x : List ι' => ((x.map v).map (ι Q)).prod) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  induction y using left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | ι_mul x m hx =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      have hm : m ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨i, rfl⟩ := hm
        exact Submodule.subset_span ⟨i :: x, by simp⟩
      | zero => simp
      | add m m' _ _ h h' => rw [map_add, add_mul]; exact Submodule.add_mem _ h h'
      | smul r m _ h => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ h
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

end Clifford

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

theorem isBasis_range_affineOpens :
    Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
  rw [Subtype.range_val]
  exact X.isBasis_affineOpens

/-- Sections are equal if they are so on affine opens. -/
theorem eq_of_res_affineOpens {U : X.Opens} {x y : Γ(N, U)}
    (h : ∀ (V : X.affineOpens) (i : V.1 ≤ U), N.res i x = N.res i y) : x = y := by
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun V : { V : X.affineOpens // V.1 ≤ U } => V.1.1) U (fun V => homOfLE V.2) (fun z hz => ?_)
    x y fun V => h V.1 V.2
  obtain ⟨V, hV, hzV, hVU⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hz
  exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, hVU⟩, hzV⟩

/-- Compatible linear maps between the sections on affine opens extend to a map of modules. -/
theorem exists_hom_affineOpens (e : ∀ V : X.affineOpens, Γ(M, V.1) →ₗ[Γ(X, V.1)] Γ(N, V.1))
    (h : ∀ (V V' : X.affineOpens) (i : V'.1 ≤ V.1) (x : Γ(M, V.1)),
      e V' (M.res i x) = N.res i (e V x)) :
    ∃ φ : M ⟶ N, ∀ (V : X.affineOpens) (x : Γ(M, V.1)), φ.app V.1 x = e V x := by
  let α : M.presheaf ⟶ N.presheaf := TopCat.Sheaf.restrictHomEquivHom M.presheaf
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X) isBasis_range_affineOpens
    { app V := AddCommGrpCat.ofHom (e V.unop).toAddMonoidHom
      naturality V V' f := by
        ext x
        exact h V.unop V'.unop f.unop.hom.le x }
  have hα (V : X.affineOpens) (x : Γ(M, V.1)) : α.app (op V.1) x = e V x :=
    ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app _ _ isBasis_range_affineOpens _ V) x
  refine ⟨⟨PresheafOfModules.homMk α fun U r x =>
    eq_of_res_affineOpens (U := U.unop) fun V i => ?_⟩, hα⟩
  have hres (y : Γ(M, U.unop)) : N.res i (α.app U y) = e V (M.res i y) :=
    (ConcreteCategory.congr_hom (α.naturality (homOfLE i).op) y).symm.trans (hα V _)
  exact (hres (r • x)).trans (((congrArg (e V) (res_smul (M := M) i r x)).trans
    (((e V).map_smul _ _).trans (congrArg _ (hres x).symm))).trans (res_smul (M := N) i r _).symm)

/-- Maps of modules are equal if they are so on sections over affine opens. -/
theorem hom_ext_affineOpens {φ ψ : M ⟶ N}
    (h : ∀ (V : X.affineOpens) (x : Γ(M, V.1)), φ.app V.1 x = ψ.app V.1 x) : φ = ψ :=
  hom_ext _ _ fun U => by
    ext x
    refine eq_of_res_affineOpens fun V i => ?_
    exact (res_app φ i x).trans ((h V _).trans (res_app ψ i x).symm)

/-- Compatible linear equivalences between the sections on affine opens extend to an isomorphism of
modules. -/
theorem exists_iso_affineOpens (e : ∀ V : X.affineOpens, Γ(M, V.1) ≃ₗ[Γ(X, V.1)] Γ(N, V.1))
    (h : ∀ (V V' : X.affineOpens) (i : V'.1 ≤ V.1) (x : Γ(M, V.1)),
      e V' (M.res i x) = N.res i (e V x)) :
    ∃ φ : M ≅ N, ∀ (V : X.affineOpens) (x : Γ(M, V.1)), φ.hom.app V.1 x = e V x := by
  obtain ⟨φ, hφ⟩ := exists_hom_affineOpens (fun V => (e V).toLinearMap) h
  obtain ⟨ψ, hψ⟩ := exists_hom_affineOpens (fun V => (e V).symm.toLinearMap) fun V V' i x => by
    obtain ⟨y, rfl⟩ := (e V).surjective x
    exact (congrArg (e V').symm (h V V' i y).symm).trans (((e V').symm_apply_apply _).trans
      (congrArg (M.res i) ((e V).symm_apply_apply y).symm))
  refine ⟨⟨φ, ψ, hom_ext_affineOpens fun V x => ?_, hom_ext_affineOpens fun V x => ?_⟩, hφ⟩
  · exact (congrArg (ψ.app V.1) (hφ V x)).trans ((hψ V _).trans ((e V).symm_apply_apply x))
  · exact (congrArg (φ.app V.1) (hψ V x)).trans ((hφ V _).trans ((e V).apply_symm_apply x))

/-- Maps out of an inverse image are equal if they are so on the inverse images of sections over
affine opens. -/
theorem hom_ext_pullback_affineOpens {Y : Scheme.{u}} (f : X ⟶ Y) {P : Y.Modules}
    {φ ψ : (pullback f).obj P ⟶ N}
    (h : ∀ (V : X.affineOpens) (V' : Y.affineOpens) (i : V.1 ≤ f ⁻¹ᵁ V'.1) (x : Γ(P, V'.1)),
      φ.app V.1 (pullbackSectionHom f P i x) = ψ.app V.1 (pullbackSectionHom f P i x)) : φ = ψ := by
  refine hom_ext_pullbackSection f fun U x => ?_
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun V : { V : X.affineOpens × Y.affineOpens // V.1.1 ≤ f ⁻¹ᵁ V.2.1 ∧ V.2.1 ≤ U } => V.1.1.1)
    (f ⁻¹ᵁ U) (fun V => homOfLE (V.2.1.trans (f.preimage_mono V.2.2))) (fun z hz => ?_) _ _
    fun V => ?_
  · obtain ⟨V', hV', hzV', hV'U⟩ := Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens
      (show f z ∈ U from hz)
    obtain ⟨V, hV, hzV, hVV'⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (show z ∈ f ⁻¹ᵁ V' from hzV')
    exact Opens.mem_iSup.2 ⟨⟨⟨⟨V, hV⟩, ⟨V', hV'⟩⟩, hVV', hV'U⟩, hzV⟩
  · obtain ⟨⟨V, V'⟩, hVV', hV'U⟩ := V
    have hr (χ : (pullback f).obj P ⟶ N) :
        N.res (hVV'.trans (f.preimage_mono hV'U)) (χ.app _ (pullbackSectionHom f P le_rfl x)) =
          χ.app V.1 (pullbackSectionHom f P hVV' (P.res hV'U x)) :=
      (res_app χ _ _).trans (congrArg (χ.app V.1) ((res_pullbackSection P _ _ x).trans
        (pullbackSection_res P hVV' hV'U x).symm))
    exact (hr φ).trans ((h V V' hVV' _).trans (hr ψ).symm)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type*} [Category* Y] {π : Y ⥤ Over B}

/-- The comparison map of an identity is the restriction of sections. -/
theorem map_id_app_pullbackSectionHom (M : StackModule π) (a : Y) {U V : (π.obj a).left.Opens}
    (h : V ≤ (π.map (𝟙 a)).left ⁻¹ᵁ U) (i : V ≤ U) (x : Γ(M.obj a, U)) :
    (M.map (𝟙 a)).app V (pullbackSectionHom (π.map (𝟙 a)).left (M.obj a) h x) =
      (M.obj a).res i x := by
  rw [M.map_id]
  have key : ∀ (g : (π.obj a).left ⟶ (π.obj a).left) (e : g = 𝟙 _) (h : V ≤ g ⁻¹ᵁ U),
      ((pullbackCongr e).hom.app (M.obj a) ≫ (pullbackId (π.obj a).left).hom.app (M.obj a)).app V
        (pullbackSectionHom g (M.obj a) h x) = (M.obj a).res i x := by
    rintro _ rfl h
    have h' : (pullbackCongr (rfl : 𝟙 (π.obj a).left = 𝟙 _)).hom.app (M.obj a) ≫
        (pullbackId (π.obj a).left).hom.app (M.obj a) =
          (pullbackId (π.obj a).left).hom.app (M.obj a) := by
      simp -implicitDefEqProofs [pullbackCongr]
    rw [h']
    exact pullbackId_hom_pullbackSection _ _ _
  exact key _ _ h

end AlgebraicGeometry.StackModule

namespace AlgebraicGeometry.Bun.PfaffianLineBundles

open AlgebraicGeometry.DetCohomology ClassicalLanglands ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {R : ResidueCover C.hom}
  {W : SpecialOrthogonalRep k H} {a b : ClassicalLanglands.Bun C
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

omit [IsSmoothProjectiveCurve C.hom] in
/-- The inverse images of the sections of `W_P ⊗ L` generate. -/
theorem span_range_pullBundleSection {L : C.left.Modules} (hL : L.IsVectorBundle)
    (V₀ : FDComod.{u, u} k H) (φ : a ⟶ b) {U : C.left.Opens} (hU : IsAffineOpen U)
    (V : a.base.left.affineOpens) (V' : b.base.left.affineOpens)
    (h : V.1 ≤ φ.base.left ⁻¹ᵁ V'.1) :
    Submodule.span Γ(a.base.left, V.1)
      (Set.range (pullBundleSection V₀ L φ (U := U) h)) = ⊤ := by
  have := (ClassicalLanglands.Bun.isVectorBundle_twistedBundle (a := b) V₀ hL).isQuasicoherent
  have hs := (isBaseChangeMap_pullbackSection φ.base (ClassicalLanglands.Bun.twistedBundle V₀ L b)
    hU V'.2 V.2 h).span_range
  let χ := ClassicalLanglands.Bun.twistedBundleComparison V₀ L φ
  have := ClassicalLanglands.Bun.isIso_twistedBundleComparison V₀ L φ
  let e : Γ((Scheme.Modules.pullback (totalMap C.hom φ.base)).obj
      (ClassicalLanglands.Bun.twistedBundle V₀ L b), box C.hom a.base U V.1) →ₗ[
        Γ(a.base.left, V.1)]
      Γ(ClassicalLanglands.Bun.twistedBundle V₀ L a, box C.hom a.base U V.1) :=
    { (χ.app (box C.hom a.base U V.1)).hom with
      map_smul' := app_smul_box χ }
  have he : LinearMap.range e = ⊤ := LinearMap.range_eq_top.2
    (ConcreteCategory.bijective_of_isIso (χ.app (box C.hom a.base U V.1))).2
  rw [← he, LinearMap.range_eq_map, ← hs, Submodule.map_span, ← Set.range_comp]
  rfl

omit [CommRing H] [HopfAlgebra k H] in
/-- Elements of the Pfaffian are equal if they have the same values at the products of generating
sections. -/
theorem pfaffian_ext {S : Over (Spec (CommRingCat.of k))} (V : S.left.affineOpens)
    {E : (Total C.hom S).Modules}
    (ψ : Scheme.Modules.tensorObj E E ⟶ fromCurve C.hom S (Scheme.canonicalBundle C.hom))
    {ι' : Type*} {v : ι' → Γ(E, box C.hom S (R.minus ⊓ R.plus) V.1)}
    (hv : Submodule.span Γ(S.left, V.1) (Set.range v) = ⊤) {f g : R.pfaffian V ψ}
    (h : ∀ x : List ι', f.1 (R.product V ψ (x.map v)) = g.1 (R.product V ψ (x.map v))) : f = g :=
  Subtype.ext (LinearMap.ext_on_range (span_range_prod_ι hv) h)

variable [Invertible (2 : k)] (D D' : PfaffianLineBundles R W)
  (L : SatakeTheory.CanonicalSquareRoot C.hom)

/-- The sections of two bundles of Pfaffians are those of the Pfaffian. -/
def valueEquiv (P : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (V : P.base.left.affineOpens) :
    Γ((show P.base.left.Modules from (D.pf L).obj P), V.1) ≃ₗ[Γ(P.base.left, V.1)]
      Γ((show P.base.left.Modules from (D'.pf L).obj P), V.1) :=
  (D.value L P V).trans (D'.value L P V).symm

theorem value_valueEquiv (P : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (V : P.base.left.affineOpens)
    (s : Γ((show P.base.left.Modules from (D.pf L).obj P), V.1)) :
    D'.value L P V (valueEquiv D D' L P V s) = D.value L P V s :=
  (D'.value L P V).apply_symm_apply _

theorem value_pullStackSection (φ : a ⟶ b) (V : a.base.left.affineOpens)
    (V' : b.base.left.affineOpens) (h : V.1 ≤ φ.base.left ⁻¹ᵁ V'.1)
    (s : Γ((show b.base.left.Modules from (D.pf L).obj b), V'.1)) :
    D.value L a V (pullStackSection (D.pf L) φ h s) =
      D'.value L a V (pullStackSection (D'.pf L) φ h (valueEquiv D D' L b V' s)) := by
  have hL := (StatementNotions.isLocallyFreeOfRank_one L.lineBundle.property).isVectorBundle
  refine pfaffian_ext V _ (span_range_pullBundleSection hL W.rep φ R.isAffineOpen_inf V V' h)
    fun x => ?_
  refine (D.isCompatible_value L φ V V' h s x).trans (Eq.trans ?_
    (D'.isCompatible_value L φ V V' h _ x).symm)
  exact congrArg (fun y : R.pfaffian V' (orthogonalForm W L b) => φ.base.left.appLE V'.1 V.1 h
    (y.1 (R.product V' (orthogonalForm W L b) x))) (value_valueEquiv D D' L b V' s).symm

theorem valueEquiv_pullStackSection (φ : a ⟶ b) (V : a.base.left.affineOpens)
    (V' : b.base.left.affineOpens) (h : V.1 ≤ φ.base.left ⁻¹ᵁ V'.1)
    (s : Γ((show b.base.left.Modules from (D.pf L).obj b), V'.1)) :
    valueEquiv D D' L a V (pullStackSection (D.pf L) φ h s) =
      pullStackSection (D'.pf L) φ h (valueEquiv D D' L b V' s) :=
  (LinearEquiv.symm_apply_eq _).2 (value_pullStackSection D D' L φ V V' h s)

omit [IsSmoothProjectiveCurve C.hom] [Invertible (2 : k)] in
/-- Along an identity the inverse image of a section is its restriction. -/
theorem pullStackSection_id (M : StackModule (ClassicalLanglands.Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {V V' : a.base.left.Opens} (i : V ≤ V')
    (h : V ≤ (ClassicalLanglands.Bun.Hom.base (𝟙 a)).left ⁻¹ᵁ V')
    (x : Γ((show a.base.left.Modules from M.obj a), V')) :
    pullStackSection M (𝟙 a) h x = Scheme.Modules.res _ i x :=
  StackModule.map_id_app_pullbackSectionHom M a h i x

/-- **The line bundle `P ↦ Pf(W_P ⊗ L)` is determined up to isomorphism.** -/
theorem nonempty_pf_iso : Nonempty (D.pf L ≅ D'.pf L) := by
  have h (P : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
      ∃ φ : (D.pf L).obj P ≅ (D'.pf L).obj P, ∀ (V : P.base.left.affineOpens)
        (x : Γ((show P.base.left.Modules from (D.pf L).obj P), V.1)),
          φ.hom.app V.1 x = valueEquiv D D' L P V x :=
    Scheme.Modules.exists_iso_affineOpens (valueEquiv D D' L P) fun V V' i x => by
      have i' : V'.1 ≤ (ClassicalLanglands.Bun.Hom.base (𝟙 P)).left ⁻¹ᵁ V.1 := i
      have h := valueEquiv_pullStackSection D D' L (𝟙 P) V' V i' x
      rwa [pullStackSection_id _ i, pullStackSection_id _ i] at h
  choose e he using h
  refine ⟨StackModule.isoMk e fun {a b} φ => ?_⟩
  refine Scheme.Modules.hom_ext_pullback_affineOpens _ fun V V' i x => ?_
  refine Eq.trans (congrArg (((D'.pf L).map φ).app V.1)
    ((Scheme.Modules.pullbackSection_naturality (e b).hom i x).trans
      (congrArg (Scheme.Modules.pullbackSectionHom _ _ i) (he b V' x)))) ?_
  exact (valueEquiv_pullStackSection D D' L φ V V' i x).symm.trans (he a V _).symm

end AlgebraicGeometry.Bun.PfaffianLineBundles

end
