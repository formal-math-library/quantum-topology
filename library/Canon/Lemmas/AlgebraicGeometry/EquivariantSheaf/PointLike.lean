/-
Diagrams of graded rings that are points.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Exact
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Diagrams that are points

A diagram with one open whose only functions are the constants, such as the variety of chains of
length zero or a product of two such, has the modules of a point: graded vector spaces.  So its
bounded coherent objects are sums of lines of pure weight in single degrees, and functors with
values in its modules are compared weight by weight.

## Main definitions

* `GradedRingDiagram.IsPointLike`: one open, with the constants as functions.
* `GradedRingDiagram.pointLikeEquivalence`: the modules are those of a point.
* `GradedRingDiagram.pointLikeLine`: the line of weight `j`.

## Main results

* `GradedRingDiagram.isoOfSiteValues`
* `GradedRingDiagram.exists_biproduct_lines_iso_pointLike`
-/

open CategoryTheory CategoryTheory.Linear Limits LaurentPolynomial LaurentCoaction TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- **A point**: at most one open, and only constants as functions. -/
class IsPointLike (Z : GradedRingDiagram P) : Prop where
  subsingleton : Subsingleton P
  bijective_algebraMap : ∀ U, Function.Bijective (algebraMap ℂ (Z.ring U))

variable (Z : GradedRingDiagram P) [hZ : IsPointLike Z]

/-- The constants as the functions on an open. -/
def constEquiv (U : P) : ℂ ≃ₐ[ℂ] Z.ring U :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ (Z.ring U)) (hZ.bijective_algebraMap U)

instance (Y : GradedRingDiagram Q) [hY : IsPointLike Y] : IsPointLike (Z.prod Y) where
  subsingleton := by
    have := hZ.subsingleton
    have := hY.subsingleton
    infer_instance
  bijective_algebraMap U := by
    let e : ℂ ≃ₐ[ℂ] Z.ring U.1 ⊗[ℂ] Y.ring U.2 := (Algebra.TensorProduct.lid ℂ ℂ).symm.trans
      (Algebra.TensorProduct.congr (Z.constEquiv U.1) (Y.constEquiv U.2))
    have h : ∀ r, algebraMap ℂ (Z.ring U.1 ⊗[ℂ] Y.ring U.2) r = e r := fun r =>
      (e.commutes r).symm.trans (congrArg e (Algebra.algebraMap_self_apply r))
    exact (funext h : _ = ⇑e) ▸ e.bijective

instance : IsPointLike point where
  subsingleton := inferInstance
  bijective_algebraMap _ := Function.bijective_id

variable {Z}

include hZ in
theorem pointLike_le (U V : P) : U ≤ V :=
  have := hZ.subsingleton
  le_of_eq (Subsingleton.elim U V)

/-- Every function of a non-zero weight vanishes, and every function has weight zero. -/
theorem pointLike_mem_piece {U : P} (f : Z.ring U) : f ∈ Z.piece U 0 := by
  obtain ⟨r, rfl⟩ := (hZ.bijective_algebraMap U).2 f
  refine (mem_piece _).2 ?_
  rw [AlgHom.commutes, LaurentPolynomial.algebraMap_apply, T_zero, mul_one]

theorem pointLike_eq_zero_of_mem_piece {U : P} {f : Z.ring U} {d : ℤ} (hd : d ≠ 0)
    (hf : f ∈ Z.piece U d) : f = 0 := by
  have h := congrArg (fun p => p.coeff d)
    (((mem_piece _).1 hf).symm.trans ((mem_piece _).1 (pointLike_mem_piece f)))
  simpa [coeff_C_mul_T, hd] using h

theorem algebraMap_constEquiv_symm {U : P} (f : Z.ring U) :
    algebraMap ℂ (Z.ring U) ((Z.constEquiv U).symm f) = f :=
  (Z.constEquiv U).apply_symm_apply f

/-- The scalar of a morphism. -/
def siteScalar {A B : Z.Site} (f : A ⟶ B) : ℂ := (Z.constEquiv B.pos).symm f.1

theorem siteScalar_ext {A B : Z.Site} {f g : A ⟶ B} (h : siteScalar f = siteScalar g) : f = g :=
  Subtype.ext ((Z.constEquiv B.pos).symm.injective h)

theorem siteScalar_comp {A B D : Z.Site} (f : A ⟶ B) (g : B ⟶ D) :
    siteScalar (f ≫ g) = siteScalar f * siteScalar g := by
  unfold siteScalar
  rw [Site.comp_coe_eq f g (pointLike_le (Z := Z) _ _), map_mul]
  congr 1
  obtain ⟨r, hr⟩ := (hZ.bijective_algebraMap B.pos).2 f.1
  rw [← hr, AlgHom.commutes]
  exact ((Z.constEquiv D.pos).symm.commutes r).trans ((Z.constEquiv B.pos).symm.commutes r).symm

theorem siteScalar_id (A : Z.Site) : siteScalar (𝟙 A) = 1 := map_one (Z.constEquiv A.pos).symm

theorem siteScalar_eq_zero {A B : Z.Site} (h : A.wt ≠ B.wt) (f : A ⟶ B) : siteScalar f = 0 := by
  unfold siteScalar
  rw [pointLike_eq_zero_of_mem_piece (sub_ne_zero.2 (Ne.symm h)) f.2.1, map_zero]

theorem site_eq_of_wt_eq {A B : Z.Site} (h : A.wt = B.wt) : A = B := by
  cases A
  cases B
  cases h
  have := hZ.subsingleton
  exact congrArg (fun U => Site.mk U _) (Subsingleton.elim _ _)

theorem eq_siteScalar_smul_id {A : Z.Site} (f : A ⟶ A) : f = siteScalar f • 𝟙 A := by
  refine siteScalar_ext ?_
  show _ = (Z.constEquiv A.pos).symm (siteScalar f • (𝟙 A : A ⟶ A).1)
  rw [map_smul]
  exact (mul_one _).symm.trans (congrArg (siteScalar f * ·) (siteScalar_id A).symm)

omit hZ in
/-- Modules take zero to zero. -/
theorem modules_map_zero (M : Z.Modules) {A B : Z.Site} : M.obj.map (0 : A ⟶ B) = 0 := by
  have h := M.property (1 : ℂ) (0 : A ⟶ B) 0
  simpa using h

omit hZ in
theorem modules_map_smul (M : Z.Modules) {A B : Z.Site} (r : ℂ) (f : A ⟶ B) :
    M.obj.map (r • f) = r • M.obj.map f := by
  have h := M.property r f 0
  rwa [add_zero, modules_map_zero, add_zero] at h

/-- Linear maps of the values commute with every morphism. -/
theorem naturality_pointLike {M N : Z.Modules} (e : ∀ A, M.obj.obj A ⟶ N.obj.obj A) {A B : Z.Site}
    (f : A ⟶ B) : M.obj.map f ≫ e B = e A ≫ N.obj.map f := by
  by_cases h : A.wt = B.wt
  · obtain rfl := site_eq_of_wt_eq h
    rw [eq_siteScalar_smul_id f, modules_map_smul, modules_map_smul, M.obj.map_id, N.obj.map_id]
    simp
  · rw [show f = 0 from siteScalar_ext ((siteScalar_eq_zero h f).trans (map_zero _).symm),
      modules_map_zero, modules_map_zero]
    simp

/-- **Functors to the modules of a point agree if their values do, naturally, weight by
weight.** -/
def isoOfSiteValues {C : Type*} [Category C] {F G : C ⥤ Z.Modules}
    (e : ∀ A, F ⋙ RightModule.valueAt ℂ A ≅ G ⋙ RightModule.valueAt ℂ A) : F ≅ G :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun A => (e A).app M)
      fun {A B} f => naturality_pointLike (fun A => ((e A).app M).hom) f))
    fun φ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => (e A).hom.naturality φ))

variable (Z) [Nonempty P]

/-- A weight of a point on the diagram. -/
def ofPointSite : point.Site ⥤ Z.Site where
  obj A := ⟨Classical.arbitrary P, A.wt⟩
  map {A B} f := ⟨algebraMap ℂ _ (pointScalar f), by
    by_cases h : A.wt = B.wt
    · exact ⟨by simpa [h] using pointLike_mem_piece (Z := Z) _, fun hn => absurd le_rfl hn⟩
    · rw [pointScalar_eq_zero h, map_zero]
      exact zero_mem _⟩
  map_id A := Subtype.ext (map_one _)
  map_comp {A B D} f g := Subtype.ext <| by
    refine Eq.trans ?_ (Site.comp_coe_eq (X := Z) (A := ⟨_, A.wt⟩) (B := ⟨_, B.wt⟩)
      (D := ⟨_, D.wt⟩) _ _ le_rfl).symm
    show algebraMap ℂ _ (pointScalar (f ≫ g)) =
      Z.res le_rfl (algebraMap ℂ _ (pointScalar f)) * algebraMap ℂ _ (pointScalar g)
    rw [Z.res_self, pointScalar_comp, map_mul]

/-- A weight of the diagram on a point. -/
def toPointSite : Z.Site ⥤ point.Site where
  obj A := ⟨PUnit.unit, A.wt⟩
  map {A B} f := ⟨siteScalar f, by
    by_cases h : A.wt = B.wt
    · exact ⟨by simpa [h] using pointLike_mem_piece (Z := point) (U := PUnit.unit) (siteScalar f),
        fun hn => absurd le_rfl hn⟩
    · rw [siteScalar_eq_zero h]
      exact zero_mem _⟩
  map_id A := Subtype.ext (siteScalar_id A)
  map_comp {A B D} f g := Subtype.ext ((siteScalar_comp f g).trans
    (Site.comp_coe_eq (X := point) (A := ⟨_, A.wt⟩) (B := ⟨_, B.wt⟩) (D := ⟨_, D.wt⟩)
      ⟨siteScalar f, _⟩ ⟨siteScalar g, _⟩ le_rfl).symm)

instance : (ofPointSite Z).Additive where
  map_add {A B f g} := Subtype.ext (map_add (algebraMap ℂ (Z.ring (Classical.arbitrary P)))
    (pointScalar f) (pointScalar g))

instance : (ofPointSite Z).Linear ℂ where
  map_smul {A B} f r := Subtype.ext <| by
    show algebraMap ℂ (Z.ring (Classical.arbitrary P)) (r * pointScalar f) =
      r • algebraMap ℂ (Z.ring (Classical.arbitrary P)) (pointScalar f)
    rw [map_mul, Algebra.smul_def]

instance : (toPointSite Z).Additive where
  map_add := Subtype.ext (map_add (Z.constEquiv _).symm _ _)

instance : (toPointSite Z).Linear ℂ where
  map_smul _ r := Subtype.ext (map_smul (Z.constEquiv _).symm r _)

omit [Nonempty P] in
/-- Maps to the opens of equal weight. -/
def valueIso (M : Z.Modules) {A B : Z.Site} (h : A.wt = B.wt) : M.obj.obj A ≅ M.obj.obj B :=
  eqToIso (congrArg M.obj.obj (site_eq_of_wt_eq h))

omit [Nonempty P] in
theorem valueIso_naturality {M N : Z.Modules} (φ : M ⟶ N) {A B : Z.Site} (h : A.wt = B.wt) :
    φ.hom.app A ≫ (valueIso Z N h).hom = (valueIso Z M h).hom ≫ φ.hom.app B := by
  obtain rfl := site_eq_of_wt_eq h
  simp [valueIso]

/-- **The modules on a point-like diagram are those of a point.** -/
def pointLikeEquivalence : Z.Modules ≌ point.Modules :=
  CategoryTheory.Equivalence.mk (RightModule.restrict (k := ℂ) (ofPointSite Z))
    (RightModule.restrict (k := ℂ) (toPointSite Z))
    (isoOfSiteValues fun A => NatIso.ofComponents
      (fun M => valueIso Z M (B := (ofPointSite Z).obj ((toPointSite Z).obj A)) rfl)
      fun {M N} φ => valueIso_naturality Z φ _)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine congrArg M.obj.map (Subtype.ext ?_)
        exact (Z.constEquiv _).symm.commutes (pointScalar f)))
      fun _ => rfl)

instance : (pointLikeEquivalence Z).functor.Additive :=
  inferInstanceAs (RightModule.restrict (k := ℂ) (ofPointSite Z)).Additive

omit [Nonempty P] in
theorem siteScalar_smul {A B : Z.Site} (r : ℂ) (f : A ⟶ B) :
    siteScalar (r • f) = r * siteScalar f :=
  map_smul (Z.constEquiv B.pos).symm r f.1

/-- A coherent module has finite-dimensional values, zero in all but finitely many weights. -/
theorem IsCoherent.pointLike_finite {M : Z.Modules} (hM : IsCoherent M) :
    (∀ A, Module.Finite ℂ (M.obj.obj A)) ∧
      ∃ t : Finset ℤ, ∀ A : Z.Site, A.wt ∉ t → Subsingleton (M.obj.obj A) := by
  classical
  obtain ⟨a, b, w, v, x, c, h⟩ := hM (Classical.arbitrary P)
  let unit (A : Z.Site) (i : Fin a) (hi : w i = A.wt) :
      (⟨Classical.arbitrary P, w i⟩ : Z.Site) ⟶ A :=
    Site.homMk (pointLike_le (Z := Z) _ _)
      (show (1 : Z.ring A.pos) ∈ Z.piece A.pos (A.wt - w i) by
        rw [hi, sub_self]; exact one_mem_piece _)
  let gen (A : Z.Site) (i : Fin a) : M.obj.obj A :=
    if hi : w i = A.wt then M.obj.map (unit A i hi) (x i) else 0
  have hspan (A : Z.Site) : Submodule.span ℂ (Set.range (gen A)) = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    obtain ⟨f, rfl⟩ := (h A (pointLike_le (Z := Z) _ _)).1 y
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : w i = A.wt
    · have hf : f i = siteScalar (f i) • unit A i hi := siteScalar_ext <| by
        rw [siteScalar_smul, show siteScalar (unit A i hi) = 1 from map_one (Z.constEquiv A.pos).symm,
          mul_one]
      rw [hf, modules_map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [gen, hi]⟩)
    · rw [show f i = 0 from siteScalar_ext ((siteScalar_eq_zero (A := ⟨_, w i⟩) hi (f i)).trans
        (map_zero _).symm), modules_map_zero]
      exact zero_mem _
  refine ⟨fun A => Module.Finite.of_fg_top
    (Submodule.fg_def.2 ⟨_, Set.finite_range (gen A), hspan A⟩), Finset.univ.image w,
    fun A hA => subsingleton_of_forall_eq 0 fun y => ?_⟩
  have h0 : Submodule.span ℂ (Set.range (gen A)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact dif_neg fun e => hA (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩)
  have hy : y ∈ Submodule.span ℂ (Set.range (gen A)) := (hspan A).symm ▸ Submodule.mem_top
  rw [h0] at hy
  exact (Submodule.mem_bot ℂ).1 hy

/-- Bounded coherent objects have finitely supported finite-dimensional weight parts. -/
theorem exists_finite_pointLike {A : DerivedCategory Z.Modules} (hA : isBoundedCoherent Z A) :
    (∀ i j, Module.Finite ℂ (DerivedCategory.weightPiece
        ((pointLikeEquivalence Z).trans pointEquivalence) A i j)) ∧
      ∃ s t : Finset ℤ,
        (∀ i ∉ s, IsZero ((DerivedCategory.homologyFunctor Z.Modules i).obj A)) ∧
        ∀ i, ∀ j ∉ t, Module.finrank ℂ (DerivedCategory.weightPiece
          ((pointLikeEquivalence Z).trans pointEquivalence) A i j) = 0 := by
  classical
  obtain ⟨⟨a, b, hab⟩, hcoh⟩ := hA
  choose t ht using fun i => ((hcoh i).pointLike_finite Z).2
  have hs : ∀ i ∉ Finset.Icc a b, IsZero ((DerivedCategory.homologyFunctor Z.Modules i).obj A) :=
    fun i hi => hab i (by simp at hi; omega)
  refine ⟨fun i j => ((hcoh i).pointLike_finite Z).1 _, Finset.Icc a b,
    (Finset.Icc a b).biUnion t, hs, fun i j hj => ?_⟩
  have hsub : Subsingleton (DerivedCategory.weightPiece
      ((pointLikeEquivalence Z).trans pointEquivalence) A i j) := by
    by_cases hi : i ∈ Finset.Icc a b
    · exact ht i ((ofPointSite Z).obj ⟨PUnit.unit, j⟩)
        fun h => hj (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
    · exact ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 (congrArg
        (fun φ => φ.hom.app ((ofPointSite Z).obj ⟨PUnit.unit, j⟩))
        ((hs i hi).eq_of_src (𝟙 ((DerivedCategory.homologyFunctor Z.Modules i).obj A)) 0)))
  exact Module.finrank_zero_of_subsingleton

/-- The line of weight `j`. -/
def pointLikeLine (j : ℤ) : Z.Modules :=
  ((pointLikeEquivalence Z).trans pointEquivalence).inverse.obj (GradedVectorPoint.line ℂ j)

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- **A bounded coherent object on a point is a finite sum of lines in single degrees.** -/
theorem exists_biproduct_lines_iso_pointLike {A : DerivedCategory Z.Modules}
    (hA : isBoundedCoherent Z A) :
    ∃ s t : Finset ℤ, Nonempty ((⨁ fun p : (Σ i : s, Σ j : t, Fin (Module.finrank ℂ
        (DerivedCategory.weightPiece ((pointLikeEquivalence Z).trans pointEquivalence) A i.1 j.1))) =>
      (DerivedCategory.singleFunctor Z.Modules p.1.1).obj (pointLikeLine Z p.2.1.1)) ≅ A) := by
  obtain ⟨hfin, s, t, hs, ht⟩ := exists_finite_pointLike Z hA
  exact ⟨s, t, DerivedCategory.nonempty_biproduct_lines_iso
    ((pointLikeEquivalence Z).trans pointEquivalence) A s t hfin hs ht⟩

end AlgebraicGeometry.GradedRingDiagram

end
