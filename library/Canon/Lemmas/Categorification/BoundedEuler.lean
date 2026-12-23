/-
Bounded complexes of finite-dimensional rational vector spaces up to homotopy: the triangulated
category and the Euler characteristic of its objects.
-/
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Bounded complexes of rational vector spaces and their Euler characteristic

The complexes of finite-dimensional rational vector spaces with finitely many non-zero terms
form, up to homotopy, a triangulated category `BoundedVect.Kb`. The Euler characteristic, the
alternating sum of the dimensions of the terms, changes its sign under the shift and is additive
on the distinguished triangles.

* `BoundedVect.Kb`: the triangulated category; `BoundedVect.lineKb`: the line in degree `0`.
* `BoundedVect.eulerChar`: the Euler characteristic of a complex;
  `BoundedVect.eulerChar_shift_obj`, `BoundedVect.eulerChar_of_distinguished`.
* `BoundedVect.doubling`: the functor `V ↦ V × V` on vector spaces.
-/

open CategoryTheory Limits Pretriangulated HomologicalComplex ZeroObject

namespace BoundedVect

/-- A short complex of finite-dimensional rational vector spaces is short exact if and only if
its first map is injective, its second map is surjective, and the image of the first is the
kernel of the second. -/
theorem shortExact_iff_linear (S : ShortComplex (FGModuleCat.{0} ℚ)) :
    S.ShortExact ↔ Function.Injective S.f.hom.hom ∧ Function.Surjective S.g.hom.hom ∧
      Function.Exact S.f.hom.hom S.g.hom.hom := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  constructor
  · intro hS
    have hS' := hS.map_of_exact F
    exact ⟨hS'.moduleCat_injective_f, hS'.moduleCat_surjective_g,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS'.exact⟩
  · rintro ⟨hf, hg, hfg⟩
    have hS' : (S.map F).ShortExact := ModuleCat.shortComplex_shortExact _ hfg hf hg
    refine ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful F).1 hS'.exact) ?_ ?_
    · exact F.mono_of_mono_map hS'.mono_f
    · exact F.epi_of_epi_map hS'.epi_g

/-- The doubling functor `V ↦ V × V` on finite-dimensional rational vector spaces. -/
noncomputable def doubling : FGModuleCat.{0} ℚ ⥤ FGModuleCat.{0} ℚ where
  obj V := FGModuleCat.of ℚ (V × V)
  map f := FGModuleCat.ofHom (f.hom.hom.prodMap f.hom.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The doubling functor is additive. -/
instance : doubling.Additive where
  map_add := by intros; ext; rfl

/-- Finite-dimensional `ℚ`-vector spaces. -/
abbrev VQ := FGModuleCat.{0} ℚ

/-- The sign `(-1)ⁱ`. -/
abbrev sgn (i : ℤ) : ℤ := (i.negOnePow : ℤ)

/-- `(-1)^(i+1) = -(-1)^i`. -/
theorem sgn_succ (i : ℤ) : sgn (i + 1) = -sgn i := by
  simp only [sgn, Int.negOnePow_succ, Units.val_neg]

/-- Reindexing an alternating sum by one changes its sign. -/
theorem finsum_sgn_mul_succ (f : ℤ → ℤ) :
    ∑ᶠ i, sgn i * f (i + 1) = -∑ᶠ i, sgn i * f i := by
  have h : ∀ i, sgn i * f (i + 1) = -(sgn (i + 1) * f (i + 1)) := fun i => by
    rw [sgn_succ]; ring
  rw [finsum_congr h, finsum_neg_distrib]
  congr 1
  exact finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun j => sgn j * f j)

/-- A zero object of `VQ` has dimension `0`. -/
theorem finrank_eq_zero_of_isZero {V : VQ} (h : IsZero V) : Module.finrank ℚ V = 0 := by
  have hv : ∀ v : V, v = 0 := fun v => by
    simpa using congrArg (fun f : V ⟶ V => f.hom.hom v) (h.eq_of_src (𝟙 V) 0)
  have : Subsingleton V := ⟨fun x y => (hv x).trans (hv y).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- Isomorphic objects of `VQ` have the same dimension. -/
theorem finrank_eq_of_iso {V W : VQ} (e : V ≅ W) : Module.finrank ℚ V = Module.finrank ℚ W :=
  LinearEquiv.finrank_eq ((forget₂ VQ (ModuleCat.{0} ℚ)).mapIso e).toLinearEquiv

/-- A cochain complex is bounded when its terms vanish outside some `[a, b]`. -/
def IsBdd (K : CochainComplex VQ ℤ) : Prop := ∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (K.X i)

/-- The shift of a bounded complex is bounded. -/
theorem IsBdd.shift {K : CochainComplex VQ ℤ} (hK : IsBdd K) (n : ℤ) : IsBdd (K⟦n⟧) := by
  obtain ⟨a, b, h⟩ := hK
  exact ⟨a - n, b - n, fun i hi => h (i + n) (by omega)⟩

/-- The mapping cone of a map of bounded complexes is bounded. -/
theorem IsBdd.mappingCone {K L : CochainComplex VQ ℤ} (φ : K ⟶ L) (hK : IsBdd K)
    (hL : IsBdd L) : IsBdd (CochainComplex.mappingCone φ) := by
  obtain ⟨a, b, h⟩ := hK
  obtain ⟨c, d, h'⟩ := hL
  refine ⟨min (a - 1) c, max (b - 1) d, fun i hi => ?_⟩
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨h _ (by omega), h' _ (by omega)⟩

/-- A function vanishing on the zero terms of a bounded complex has finite support. -/
theorem IsBdd.finite_support {K : CochainComplex VQ ℤ} (hK : IsBdd K) (f : ℤ → ℤ)
    (hf : ∀ i, IsZero (K.X i) → f i = 0) : (Function.support f).Finite := by
  obtain ⟨a, b, h⟩ := hK
  refine (Set.finite_Icc a b).subset fun i hi => ?_
  by_contra hn
  simp only [Set.mem_Icc, not_and_or, not_le] at hn
  exact hi (hf i (h i hn))

/-- The Euler characteristic `Σ (-1)ⁱ dim Kⁱ` of a cochain complex (of a bounded one). -/
noncomputable def eulerChar (K : CochainComplex VQ ℤ) : ℤ :=
  ∑ᶠ i, sgn i * (Module.finrank ℚ (K.X i) : ℤ)

/-- The summands of the Euler characteristic of a bounded complex have finite support. -/
theorem IsBdd.finite_support_eulerChar {K : CochainComplex VQ ℤ} (hK : IsBdd K) :
    (Function.support fun i => sgn i * (Module.finrank ℚ (K.X i) : ℤ)).Finite :=
  hK.finite_support _ fun i hi => by rw [finrank_eq_zero_of_isZero hi]; simp

/-- The shift negates the Euler characteristic, `χ(K⟦1⟧) = -χ(K)`. -/
theorem eulerChar_shift (K : CochainComplex VQ ℤ) : eulerChar (K⟦(1 : ℤ)⟧) = -eulerChar K :=
  finsum_sgn_mul_succ fun i => (Module.finrank ℚ (K.X i) : ℤ)

/-- `χ(cone φ) = χ(L) - χ(K)`, from the degreewise split sequence `L → cone φ → K⟦1⟧`. -/
theorem eulerChar_mappingCone {K L : CochainComplex VQ ℤ} (φ : K ⟶ L) (hK : IsBdd K)
    (hL : IsBdd L) : eulerChar (CochainComplex.mappingCone φ) = eulerChar L - eulerChar K := by
  have h : ∀ n, (Module.finrank ℚ ((CochainComplex.mappingCone φ).X n) : ℤ) =
      Module.finrank ℚ (L.X n) + Module.finrank ℚ (K.X (n + 1)) := fun n =>
    (congrArg (Nat.cast : ℕ → ℤ) (TensorCat.GrothendieckRing.finrank_of_fgModuleCat_shortExact ℚ
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ n).shortExact)).trans
        (Nat.cast_add _ _)
  have h' : eulerChar (CochainComplex.mappingCone φ) = ∑ᶠ n, (sgn n *
      (Module.finrank ℚ (L.X n) : ℤ) + sgn n * (Module.finrank ℚ (K.X (n + 1)) : ℤ)) :=
    finsum_congr fun n => by rw [h, mul_add]
  have hfin : (Function.support fun n => sgn n * (Module.finrank ℚ (K.X (n + 1)) : ℤ)).Finite :=
    (hK.shift 1).finite_support_eulerChar
  rw [h', finsum_add_distrib hL.finite_support_eulerChar hfin,
    finsum_sgn_mul_succ fun i => (Module.finrank ℚ (K.X i) : ℤ)]
  rfl

/-- An exact bounded complex has Euler characteristic `0` (rank–nullity, telescoping). -/
theorem eulerChar_eq_zero_of_exactAt {K : CochainComplex VQ ℤ} (hK : IsBdd K)
    (hE : ∀ i, K.ExactAt i) : eulerChar K = 0 := by
  let r : ℤ → ℤ := fun j => Module.finrank ℚ (LinearMap.range (K.d j (j + 1)).hom.hom)
  have hdim : ∀ j, (Module.finrank ℚ (K.X (j + 1)) : ℤ) = r j + r (j + 1) := fun j => by
    have hex := (K.exactAt_iff' j (j + 1) (j + 1 + 1) (by simp) (by simp)).1 (hE (j + 1))
    have hex' := hex.map (forget₂ VQ (ModuleCat.{0} ℚ))
    have hker : LinearMap.range (K.d j (j + 1)).hom.hom =
        LinearMap.ker (K.d (j + 1) (j + 1 + 1)).hom.hom :=
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hex'
    have h : Module.finrank ℚ (LinearMap.range (K.d (j + 1) (j + 1 + 1)).hom.hom) +
        Module.finrank ℚ (LinearMap.range (K.d j (j + 1)).hom.hom) =
          Module.finrank ℚ (K.X (j + 1)) := by
      have h' := LinearMap.finrank_range_add_finrank_ker (K.d (j + 1) (j + 1 + 1)).hom.hom
      rw [← hker] at h'
      exact h'
    simp only [r]
    omega
  have hr : ∀ j, IsZero (K.X j) → r j = 0 := fun j hj => by
    have := LinearMap.finrank_range_le (K.d j (j + 1)).hom.hom
    rw [finrank_eq_zero_of_isZero hj] at this
    simp only [r]
    omega
  have e1 : eulerChar K = ∑ᶠ j, sgn (j + 1) * (Module.finrank ℚ (K.X (j + 1)) : ℤ) :=
    (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
      (f := fun i => sgn i * (Module.finrank ℚ (K.X i) : ℤ))).symm
  have e2 : ∑ᶠ j, sgn (j + 1) * (Module.finrank ℚ (K.X (j + 1)) : ℤ) =
      -∑ᶠ j, (sgn j * r j + sgn j * r (j + 1)) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun j => by rw [hdim, sgn_succ]; ring
  rw [e1, e2, finsum_add_distrib (hK.finite_support _ fun j hj => by rw [hr j hj, mul_zero])
    ((hK.shift 1).finite_support _ fun j hj => by rw [hr (j + 1) hj, mul_zero]),
    finsum_sgn_mul_succ r]
  ring

/-- The Euler characteristic is invariant under isomorphism in the homotopy category: the cone
of a homotopy equivalence is zero there, hence exact. -/
theorem eulerChar_eq_of_iso {X Y : HomotopyCategory VQ (ComplexShape.up ℤ)} (e : X ≅ Y)
    (hX : IsBdd X.as) (hY : IsBdd Y.as) : eulerChar X.as = eulerChar Y.as := by
  obtain ⟨f : X.as ⟶ Y.as, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective e.hom
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hz : IsZero ((HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f)) :=
    Triangle.isZero₃_of_isIso₁ _ hT (by
      change IsIso ((HomotopyCategory.quotient _ _).map f)
      rw [hf]
      exact e.isIso_hom)
  have hE : ∀ i, (CochainComplex.mappingCone f).ExactAt i := fun i => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (((HomotopyCategory.homologyFunctorFactors VQ (ComplexShape.up ℤ) i).app
      (CochainComplex.mappingCone f)).isZero_iff).1
      ((HomotopyCategory.homologyFunctor VQ _ i).map_isZero hz)
  have h0 := eulerChar_eq_zero_of_exactAt (IsBdd.mappingCone f hX hY) hE
  rw [eulerChar_mappingCone f hX hY] at h0
  omega

/-- Complexes isomorphic in the homotopy category have the same Euler characteristic. -/
theorem eulerChar_eq_of_iso' {P Q : CochainComplex VQ ℤ}
    (e : (HomotopyCategory.quotient _ _).obj P ≅ (HomotopyCategory.quotient _ _).obj Q)
    (hP : IsBdd P) (hQ : IsBdd Q) : eulerChar P = eulerChar Q :=
  eulerChar_eq_of_iso e hP hQ

/-- Objects of the homotopy category whose underlying complex is bounded. -/
def bdd : ObjectProperty (HomotopyCategory VQ (ComplexShape.up ℤ)) := fun X => IsBdd X.as

/-- The zero complex is bounded. -/
instance : bdd.ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _),
    ⟨0, 0, fun i _ => (HomologicalComplex.eval VQ _ i).map_isZero (isZero_zero _)⟩⟩

/-- Bounded complexes are stable under the shift. -/
instance : bdd.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift X hX := by
        obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        exact IsBdd.shift hX n }

/-- Bounded complexes are closed under cones. -/
instance : bdd.IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, IsBdd.mappingCone f h₁ h₂,
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f) (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    exact (Category.comp_id T.mor₁).trans (hf.symm.trans (Category.id_comp _).symm)

/-- Bounded complexes form a triangulated subcategory. -/
instance : bdd.IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- The homotopy category of bounded complexes of finite-dimensional `ℚ`-vector spaces,
`K^b(vect_ℚ)`, a triangulated category. -/
abbrev Kb := bdd.FullSubcategory

/-- The Euler characteristic changes its sign under the shift of `Kb`. -/
theorem eulerChar_shift_obj (X : Kb) :
    eulerChar (X⟦(1 : ℤ)⟧).obj.as = -eulerChar X.obj.as := by
  have e : (X⟦(1 : ℤ)⟧).obj ≅ (HomotopyCategory.quotient _ _).obj (X.obj.as⟦(1 : ℤ)⟧) :=
    (bdd.ι.commShiftIso (1 : ℤ)).app X ≪≫
      ((HomotopyCategory.quotient _ _).commShiftIso (1 : ℤ)).symm.app X.obj.as
  rw [eulerChar_eq_of_iso e (X⟦(1 : ℤ)⟧).property (IsBdd.shift X.property 1)]
  exact eulerChar_shift _

/-- The Euler characteristic is additive on the distinguished triangles of `Kb`. -/
theorem eulerChar_of_distinguished (T : Triangle Kb) (hT : T ∈ distTriang Kb) :
    eulerChar T.obj₂.obj.as = eulerChar T.obj₁.obj.as + eulerChar T.obj₃.obj.as := by
  obtain ⟨f : T.obj₁.obj.as ⟶ T.obj₂.obj.as, hf⟩ :=
    (HomotopyCategory.quotient _ _).map_surjective T.mor₁.hom
  have e : (HomotopyCategory.quotient _ _).obj T.obj₃.obj.as ≅
      (HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (bdd.ι.map_distinguished T hT)
      (HomotopyCategory.mappingCone_triangleh_distinguished f) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (hf.symm.trans (Category.id_comp _).symm)))
  rw [eulerChar_eq_of_iso' e T.obj₃.property
    (IsBdd.mappingCone f T.obj₁.property T.obj₂.property), eulerChar_mappingCone f
      T.obj₁.property T.obj₂.property]
  ring

/-- The line `ℚ` placed in degree `0`, as an object of `Kb`. -/
noncomputable def lineKb : Kb :=
  ⟨(HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single VQ (ComplexShape.up ℤ) 0).obj (FGModuleCat.of ℚ ℚ)),
    ⟨0, 0, fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩⟩

/-- The line `ℚ[0]` has Euler characteristic `1`. -/
theorem eulerChar_lineKb : eulerChar lineKb.obj.as = 1 := by
  have h1 : Module.finrank ℚ (((HomologicalComplex.single VQ (ComplexShape.up ℤ) 0).obj
      (FGModuleCat.of ℚ ℚ)).X 0) = 1 :=
    (finrank_eq_of_iso (HomologicalComplex.singleObjXSelf _ _ _)).trans (Module.finrank_self ℚ)
  refine (finsum_eq_single _ 0 fun i hi => ?_).trans ?_
  · change sgn i * (Module.finrank ℚ (((HomologicalComplex.single VQ (ComplexShape.up ℤ) 0).obj
      (FGModuleCat.of ℚ ℚ)).X i) : ℤ) = 0
    rw [finrank_eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)]
    simp
  · change sgn 0 * (Module.finrank ℚ (((HomologicalComplex.single VQ (ComplexShape.up ℤ) 0).obj
      (FGModuleCat.of ℚ ℚ)).X 0) : ℤ) = 1
    rw [h1]
    simp

end BoundedVect
