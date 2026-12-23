import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace SingularHomology.Agreement

/-- The standard face map `f_m : Δ^q → Δ^{q+1}`, `(t₀, …, t_q) ↦ (t₀, …, t_{m-1}, 0, t_m, …, t_q)`:
a zero is put in the `m`-th coordinate.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.1.
See more: Møller, From singular chains to Alexander Duality, Definition 1.1; Miller, Lectures on
Algebraic Topology, Definitions 1.1–1.7. -/
def faceMap (q : ℕ) (m : Fin (q + 2)) :
    C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (q + 2))) where
  toFun t := ⟨Fin.insertNth m 0 t, fun j ↦ by
      induction j using Fin.succAboveCases m with
      | x => simp
      | p i => simp, by
      rw [Fin.sum_univ_succAbove _ m]
      simp⟩
  continuous_toFun := Continuous.subtype_mk
    (Continuous.finInsertNth m continuous_const (continuous_induced_dom)) _

/-- The face map of the standard cosimplicial space at the coface `δ m` is the printed face map. -/
theorem stdSimplex_map_δ (q : ℕ) (m : Fin (q + 2)) (t : stdSimplex ℝ (Fin (q + 1))) :
    stdSimplex.map (SimplexCategory.δ (n := q) m) t = faceMap q m t := by
  ext j
  have hδ : ∀ x, ConcreteCategory.hom (SimplexCategory.δ (n := q) m) x = m.succAbove x :=
    fun _ ↦ rfl
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [hδ]
  induction j using Fin.succAboveCases m with
  | x =>
    rw [Finset.sum_eq_zero (fun i hi ↦ absurd (Finset.mem_filter.1 hi).2 (Fin.succAbove_ne m i))]
    exact (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) m 0 ⇑t).symm
  | p i =>
    rw [Finset.sum_eq_single i]
    · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) m 0 ⇑t i).symm
    · intro k hk hki
      exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hk).2) hki
    · intro hi
      simp at hi

/-- A face of a singular simplex of the singular simplicial set is the printed face: the simplex
composed with the printed face map. -/
theorem toSSetObjEquiv_δ (X : TopCat.{u}) (q : ℕ) (m : Fin (q + 2))
    (σ : (TopCat.toSSet.obj X) _⦋q + 1⦌) :
    TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ m σ) =
      (TopCat.toSSetObjEquiv X _ σ).comp (faceMap q m) := by
  ext t
  exact congrArg (TopCat.toSSetObjEquiv X _ σ) (stdSimplex_map_δ q m t)

variable (R : Type u) [CommRing R]

/-- The standard chain module `S_q(X; R)`: the free `R`-module on the singular `q`-simplices
of `X`, given as finitely supported functions `TopCat.SingularSimplex X q →₀ R`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.1.
See more: Møller, From singular chains to Alexander Duality, Definition 1.1; Miller, Lectures on
Algebraic Topology, Definitions 1.1–1.7. -/
abbrev PrintedChains (X : TopCat.{u}) (q : ℕ) : Type u :=
  TopCat.SingularSimplex X q →₀ R

/-- The standard boundary `∂ : S_{q+1}(X; R) → S_q(X; R)`: the `R`-linear map with
`∂σ = Σ_{m=0}^{q+1} (-1)^m σ ∘ f_m` on a singular simplex `σ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.1.
See more: Møller, From singular chains to Alexander Duality, Definition 1.1; Miller, Lectures on
Algebraic Topology, Definitions 1.1–1.7. -/
def printedBoundary (X : TopCat.{u}) (q : ℕ) :
    PrintedChains R X (q + 1) →ₗ[R] PrintedChains R X q :=
  Finsupp.linearCombination R fun σ ↦
    ∑ m : Fin (q + 2), (-1 : R) ^ (m : ℕ) • Finsupp.single (σ.comp (faceMap q m)) 1

/-- The printed boundary on a singular simplex is the alternating sum of its faces. -/
theorem printedBoundary_single (X : TopCat.{u}) (q : ℕ) (σ : TopCat.SingularSimplex X (q + 1)) :
    printedBoundary R X q (Finsupp.single σ 1) =
      ∑ m : Fin (q + 2), (-1 : R) ^ (m : ℕ) • Finsupp.single (σ.comp (faceMap q m)) 1 := by
  simp [printedBoundary]

/-- The `q`-chains of a simplicial set with coefficients `R`, a coproduct of copies of `R` over the
`q`-simplices, are the free `R`-module on the `q`-simplices. -/
def sChainsIso (Y : SSet.{u}) (q : ℕ) :
    (Y.chainComplex (ModuleCat.of R R)).X q ≅ ModuleCat.of R (Y _⦋q⦌ →₀ R) :=
  (Y.isColimitChainComplexXCofan (ModuleCat.of R R) q).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit R R (Y _⦋q⦌))

/-- The isomorphism `sChainsIso` sends the summand of a simplex `y` to the multiples of `y`. -/
theorem ι_sChainsIso_hom (Y : SSet.{u}) (q : ℕ) (y : Y _⦋q⦌) :
    Y.ιChainComplex (R := ModuleCat.of R R) y ≫ (sChainsIso R Y q).hom =
      ModuleCat.ofHom (Finsupp.lsingle y) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (Y.isColimitChainComplexXCofan (ModuleCat.of R R) q)
    (ModuleCat.finsuppCoconeIsColimit R R (Y _⦋q⦌)) ⟨y⟩

/-- The degree-`q` term of the module's singular chain complex, a coproduct of copies of `R` over
the singular `q`-simplices, is isomorphic to the free `R`-module on the singular `q`-simplices. -/
def chainsIso (X : TopCat.{u}) (q : ℕ) :
    ((TopCat.singularChainComplex R).obj X).X q ≅ ModuleCat.of R (PrintedChains R X q) :=
  sChainsIso R (TopCat.toSSet.obj X) q ≪≫
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (Opposite.op ⦋q⦌))).toModuleIso

/-- The isomorphism `chainsIso` sends the summand of a singular simplex `σ` to the multiples of
`σ` in the free module. -/
theorem ι_chainsIso_hom (X : TopCat.{u}) (q : ℕ) (σ : (TopCat.toSSet.obj X) _⦋q⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ ≫
        (sChainsIso R (TopCat.toSSet.obj X) q ≪≫
          (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (Opposite.op ⦋q⦌))).toModuleIso).hom =
      ModuleCat.ofHom (Finsupp.lsingle (TopCat.toSSetObjEquiv X _ σ)) := by
  rw [Iso.trans_hom, ← Category.assoc, ι_sChainsIso_hom]
  ext r
  simp

/-- Under `chainsIso`, the differential of the module's complex is the printed boundary
`∂σ = Σ_m (-1)^m σ ∘ f_m`. -/
@[reassoc]
theorem chainsIso_hom_printedBoundary (X : TopCat.{u}) (q : ℕ) :
    (chainsIso R X (q + 1)).hom ≫ ModuleCat.ofHom (printedBoundary R X q) =
      ((TopCat.singularChainComplex R).obj X).d (q + 1) q ≫ (chainsIso R X q).hom := by
  change (sChainsIso R (TopCat.toSSet.obj X) (q + 1) ≪≫
      (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (Opposite.op ⦋q + 1⦌))).toModuleIso).hom ≫
        ModuleCat.ofHom (printedBoundary R X q) =
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d (q + 1) q ≫
        (sChainsIso R (TopCat.toSSet.obj X) q ≪≫
          (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (Opposite.op ⦋q⦌))).toModuleIso).hom
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [← Category.assoc, ι_chainsIso_hom, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_chainsIso_hom]
  ext r
  simp [printedBoundary, toSSetObjEquiv_δ, Finset.smul_sum]

/-- The printed boundary out of `S_n(X; R)`, into `S_{n-1}(X; R)`: the zero map on `S_0(X; R)`
(there is no `S_{-1}`, so every `0`-chain is a cycle), the printed boundary in degree `n ≥ 1`. -/
def printedBoundaryFrom (X : TopCat.{u}) (n : ℕ) :
    PrintedChains R X n →ₗ[R] PrintedChains R X (n - 1) :=
  match n with
  | 0 => 0
  | q + 1 => printedBoundary R X q

/-- The standard singular homology `H_n(X; R) = ker(∂ : S_n → S_{n-1}) / im(∂ : S_{n+1} → S_n)`
(the boundaries taken inside the cycles), with the standard free chain modules and boundary.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.1.
See more: Møller, From singular chains to Alexander Duality, Definition 1.1; Miller, Lectures on
Algebraic Topology, Definitions 1.1–1.7. -/
abbrev PrintedHomology (X : TopCat.{u}) (n : ℕ) : Type u :=
  LinearMap.ker (ModuleCat.ofHom (printedBoundaryFrom R X n)).hom ⧸
    (LinearMap.range (ModuleCat.ofHom (printedBoundary R X n)).hom).comap
      (LinearMap.ker (ModuleCat.ofHom (printedBoundaryFrom R X n)).hom).subtype

/-- Under `chainsIso`, the differential out of degree `n` of the module's complex is the printed
boundary out of `S_n(X; R)` (zero in degree `0`). -/
theorem chainsIso_hom_printedBoundaryFrom (X : TopCat.{u}) (n : ℕ) :
    (chainsIso R X n).hom ≫ ModuleCat.ofHom (printedBoundaryFrom R X n) =
      ((TopCat.singularChainComplex R).obj X).d n (n - 1) ≫ (chainsIso R X (n - 1)).hom := by
  cases n with
  | zero =>
    rw [((TopCat.singularChainComplex R).obj X).shape 0 (0 - 1) (by simp)]
    ext x
    simp [printedBoundaryFrom]
  | succ q => exact chainsIso_hom_printedBoundary R X q

/-- The printed short complex `S_{n+1}(X; R) → S_n(X; R) → S_{n-1}(X; R)` of free modules. -/
def printedSc (X : TopCat.{u}) (n : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (printedBoundary R X n))
    (ModuleCat.ofHom (printedBoundaryFrom R X n)) (by
      have h1 : ModuleCat.ofHom (printedBoundary R X n) = (chainsIso R X (n + 1)).inv ≫
          ((TopCat.singularChainComplex R).obj X).d (n + 1) n ≫ (chainsIso R X n).hom := by
        rw [← chainsIso_hom_printedBoundary, Iso.inv_hom_id_assoc]
      have h2 : ModuleCat.ofHom (printedBoundaryFrom R X n) = (chainsIso R X n).inv ≫
          ((TopCat.singularChainComplex R).obj X).d n (n - 1) ≫ (chainsIso R X (n - 1)).hom := by
        rw [← chainsIso_hom_printedBoundaryFrom, Iso.inv_hom_id_assoc]
      rw [h1, h2]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.d_comp_d_assoc,
        zero_comp, comp_zero])

/-- The short complex of the module's complex at `n` is isomorphic to the printed one. -/
def scIso (X : TopCat.{u}) (n : ℕ) :
    ((TopCat.singularChainComplex R).obj X).sc' (n + 1) n (n - 1) ≅ printedSc R X n :=
  ShortComplex.isoMk (chainsIso R X (n + 1)) (chainsIso R X n) (chainsIso R X (n - 1))
    (chainsIso_hom_printedBoundary R X n) (chainsIso_hom_printedBoundaryFrom R X n)

/-- In the module's complex, `(ComplexShape.down ℕ).next n = n - 1`. -/
theorem next_eq (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ q => exact ChainComplex.next_nat_succ q

/-- The module's singular homology is `ker ∂_n / im ∂_{n+1}` on the module's own chain complex
(`ShortComplex.moduleCatHomologyIso` on its short complex at `n`); in degree `0` the differential
`d 0 0` is zero, so this is `S_0 / im ∂_1`. -/
def homologyIsoKerQuotRange (X : TopCat.{u}) (n : ℕ) :
    (TopCat.singularHomology R n).obj X ≅
      ModuleCat.of R (LinearMap.ker (((TopCat.singularChainComplex R).obj X).d n (n - 1)).hom ⧸
        (LinearMap.range (((TopCat.singularChainComplex R).obj X).d (n + 1) n).hom).comap
          (LinearMap.ker (((TopCat.singularChainComplex R).obj X).d n (n - 1)).hom).subtype) :=
  ((TopCat.singularChainComplex R).obj X).homologyIsoSc' (n + 1) n (n - 1) (by simp) (next_eq n) ≪≫
    (((TopCat.singularChainComplex R).obj X).sc' (n + 1) n (n - 1)).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _)).toModuleIso

/-- The module's singular homology `H_n(X; R)` is the printed `ker ∂_n / im ∂_{n+1}` on the free
modules `S_q(X; R)` with the printed boundary `∂σ = Σ_m (-1)^m σ ∘ f_m`. -/
def homologyIso (X : TopCat.{u}) (n : ℕ) :
    (TopCat.singularHomology R n).obj X ≅ ModuleCat.of R (PrintedHomology R X n) :=
  ((TopCat.singularChainComplex R).obj X).homologyIsoSc' (n + 1) n (n - 1) (by simp) (next_eq n) ≪≫
    ShortComplex.homologyMapIso (scIso R X n) ≪≫ (printedSc R X n).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _)).toModuleIso

/-- The standard map of chains `f_* : S_q(A; R) → S_q(X; R)` of a map `f : A → X`: `f_* σ = f ∘ σ`
on a singular simplex, extended linearly.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.1.
See more: Møller, From singular chains to Alexander Duality, Definition 1.1; Miller, Lectures on
Algebraic Topology, Definitions 1.1–1.7. -/
def printedMap {A X : TopCat.{u}} (f : A ⟶ X) (q : ℕ) :
    PrintedChains R A q →ₗ[R] PrintedChains R X q :=
  Finsupp.lmapDomain R R fun σ ↦ f.hom.comp σ

/-- Under `chainsIso`, the module's chain map of `f` is the printed `f_* σ = f ∘ σ`. -/
theorem chainsIso_hom_printedMap {A X : TopCat.{u}} (f : A ⟶ X) (q : ℕ) :
    (chainsIso R A q).hom ≫ ModuleCat.ofHom (printedMap R f q) =
      ((TopCat.singularChainComplex R).map f).f q ≫ (chainsIso R X q).hom := by
  change (sChainsIso R (TopCat.toSSet.obj A) q ≪≫
      (Finsupp.domLCongr (TopCat.toSSetObjEquiv A (Opposite.op ⦋q⦌))).toModuleIso).hom ≫
        ModuleCat.ofHom (printedMap R f q) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f q ≫
        (sChainsIso R (TopCat.toSSet.obj X) q ≪≫
          (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (Opposite.op ⦋q⦌))).toModuleIso).hom
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [← Category.assoc, ι_chainsIso_hom, SSet.ι_chainComplexMap_f_assoc, ι_chainsIso_hom]
  ext r
  simp [printedMap]
  rfl

/-- The printed boundary commutes with the printed maps of chains. -/
theorem printedBoundary_comp_printedMap {A X : TopCat.{u}} (f : A ⟶ X) (q : ℕ) :
    printedBoundary R X q ∘ₗ printedMap R f (q + 1) =
      printedMap R f q ∘ₗ printedBoundary R A q := by
  refine Finsupp.lhom_ext fun σ r ↦ ?_
  simp [printedBoundary, printedMap, Finset.smul_sum, ContinuousMap.comp_assoc]

/-- The module's chain map `i_* : S_*(A; R) → S_*(X; R)` of a pair, whose cokernel is the module's
relative complex. -/
abbrev incl (P : TopPair.{u}) :
    (TopCat.singularChainComplex R).obj P.snd ⟶ (TopCat.singularChainComplex R).obj P.fst :=
  (TopCat.singularChainComplex R).map P.map

/-- The standard relative chains of a pair `i : A → X`: `S_q(X; R) / S_q(A; R)`, the quotient of
the free module of singular `q`-chains of `X` by the image of `i_* : S_q(A; R) → S_q(X; R)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.1.
See more: Sossinsky, Topology-2; Anschütz, Lecture notes on étale cohomology; Miller, Lectures on
Algebraic Topology. -/
abbrev PrintedRelChains (P : TopPair.{u}) (q : ℕ) : Type u :=
  ModuleCat.of R (PrintedChains R P.fst q) ⧸
    LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom

/-- The standard relative boundary `S_{q+1}(X, A; R) → S_q(X, A; R)`, induced by the standard
boundary of `X` (well defined: the standard boundary commutes with `i_*`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.1.
See more: Sossinsky, Topology-2; Anschütz, Lecture notes on étale cohomology; Miller, Lectures on
Algebraic Topology. -/
def printedRelBoundary (P : TopPair.{u}) (q : ℕ) :
    PrintedRelChains R P (q + 1) →ₗ[R] PrintedRelChains R P q :=
  Submodule.mapQ _ _ (ModuleCat.ofHom (printedBoundary R P.fst q)).hom (by
    rintro _ ⟨c, rfl⟩
    exact ⟨printedBoundary R P.snd q c,
      (LinearMap.congr_fun (printedBoundary_comp_printedMap R P.map q) c).symm⟩)

/-- Under `chainsIso`, the image of `i_*` in degree `q` is the image of the printed `i_*`. -/
theorem map_range_incl (P : TopPair.{u}) (q : ℕ) :
    (LinearMap.range ((incl R P).f q).hom).map (chainsIso R P.fst q).hom.hom =
      LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom := by
  have h : ModuleCat.ofHom (printedMap R P.map q) =
      (chainsIso R P.snd q).inv ≫ (incl R P).f q ≫ (chainsIso R P.fst q).hom :=
    (Iso.eq_inv_comp _).2 (chainsIso_hom_printedMap R P.map q)
  rw [h, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top,
    LinearMap.range_comp]
  exact LinearMap.range_eq_top.2 (chainsIso R P.snd q).symm.toLinearEquiv.surjective

/-- The degree-`q` term of the module's relative complex is the printed quotient
`S_q(X; R) / i_* S_q(A; R)`. -/
def relIso (P : TopPair.{u}) (q : ℕ) :
    (TopPair.singularChainComplex R P).X q ≅ ModuleCat.of R (PrintedRelChains R P q) :=
  PreservesCokernel.iso (HomologicalComplex.eval _ _ q) (incl R P) ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((incl R P).f q) ≪≫
    (Submodule.Quotient.equiv _ _ (chainsIso R P.fst q).toLinearEquiv
      (map_range_incl R P q)).toModuleIso

/-- `relIso` sends the class of a chain of `X` to the class of the corresponding printed chain. -/
@[reassoc]
theorem π_relIso_hom (P : TopPair.{u}) (q : ℕ) :
    (cokernel.π (incl R P)).f q ≫ (relIso R P q).hom =
      (chainsIso R P.fst q).hom ≫
        ModuleCat.ofHom (LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom).mkQ := by
  have h1 : (cokernel.π (incl R P)).f q ≫
      (PreservesCokernel.iso (HomologicalComplex.eval _ _ q) (incl R P)).hom =
        cokernel.π ((incl R P).f q) :=
    PreservesCokernel.π_iso_hom (HomologicalComplex.eval _ _ q) (incl R P)
  have h2 : (cokernel.π (incl R P)).f q ≫ (relIso R P q).hom =
      ((cokernel.π (incl R P)).f q ≫
        (PreservesCokernel.iso (HomologicalComplex.eval _ _ q) (incl R P)).hom) ≫
        (ModuleCat.cokernelIsoRangeQuotient ((incl R P).f q)).hom ≫
          (Submodule.Quotient.equiv _ _ (chainsIso R P.fst q).toLinearEquiv
            (map_range_incl R P q)).toModuleIso.hom := rfl
  have h3 : cokernel.π ((incl R P).f q) ≫
      (ModuleCat.cokernelIsoRangeQuotient ((incl R P).f q)).hom ≫
        (Submodule.Quotient.equiv _ _ (chainsIso R P.fst q).toLinearEquiv
          (map_range_incl R P q)).toModuleIso.hom =
      (chainsIso R P.fst q).hom ≫
        ModuleCat.ofHom (LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom).mkQ := by
    rw [← Category.assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
    ext x
    rfl
  exact h2.trans ((congrArg (· ≫ (ModuleCat.cokernelIsoRangeQuotient ((incl R P).f q)).hom ≫
    (Submodule.Quotient.equiv _ _ (chainsIso R P.fst q).toLinearEquiv
      (map_range_incl R P q)).toModuleIso.hom) h1).trans h3)

/-- The projection of the module's relative complex is an epimorphism in each degree. -/
theorem epi_π (P : TopPair.{u}) (q : ℕ) : Epi ((cokernel.π (incl R P)).f q) := by
  have h : (cokernel.π (incl R P)).f q = ((chainsIso R P.fst q).hom ≫
      ModuleCat.ofHom (LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom).mkQ) ≫
        (relIso R P q).inv := by
    rw [← π_relIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  have : Epi (ModuleCat.ofHom
      (LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom).mkQ) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  infer_instance

/-- Under `relIso`, the differential of the module's relative complex is the printed relative
boundary. -/
@[reassoc]
theorem relIso_hom_printedRelBoundary (P : TopPair.{u}) (q : ℕ) :
    (relIso R P (q + 1)).hom ≫ ModuleCat.ofHom (printedRelBoundary R P q) =
      (TopPair.singularChainComplex R P).d (q + 1) q ≫ (relIso R P q).hom := by
  have := epi_π R P (q + 1)
  rw [← cancel_epi ((cokernel.π (incl R P)).f (q + 1)), π_relIso_hom_assoc,
    HomologicalComplex.Hom.comm_assoc, π_relIso_hom, ← chainsIso_hom_printedBoundary_assoc]
  ext x
  rfl

/-- The printed `i_* : S_q(A; R) → S_q(X; R)` of a pair is injective (the map of a pair is an
embedding). With `ker_mkQ_printedMap` and the surjectivity of `mkQ`, this gives the exact printed
rows `0 → S_q(A; R) → S_q(X; R) → S_q(X, A; R) → 0`. -/
theorem printedMap_injective (P : TopPair.{u}) (q : ℕ) :
    Function.Injective (printedMap R P.map q) :=
  Finsupp.mapDomain_injective fun _ _ h ↦ ContinuousMap.ext fun t ↦
    P.isEmbedding_map.injective (DFunLike.congr_fun h t)

/-- The kernel of the printed projection `S_q(X; R) → S_q(X, A; R)` is the image of `i_*`. -/
theorem ker_mkQ_printedMap (P : TopPair.{u}) (q : ℕ) :
    LinearMap.ker (LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom).mkQ =
      LinearMap.range (ModuleCat.ofHom (printedMap R P.map q)).hom :=
  Submodule.ker_mkQ _

/-- The span in `S_q(X; R)` of the singular `q`-simplices of `X` with image in `A`. -/
abbrev simplexSpan {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    Submodule R (ModuleCat.of R (PrintedChains R X q)) :=
  Submodule.span R ((fun σ : TopCat.SingularSimplex X q ↦ Finsupp.single σ (1 : R)) ''
    {σ | Set.range σ ⊆ A})

/-- The standard relative chains of a subspace `A ⊆ X`: the free module on the singular
`q`-simplices of `X` modulo the span of those with image in `A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.1.
See more: Sossinsky, Topology-2; Anschütz, Lecture notes on étale cohomology; Miller, Lectures on
Algebraic Topology. -/
abbrev PrintedRelChainsOfSubset {X : TopCat.{u}} (A : Set X) (q : ℕ) : Type u :=
  ModuleCat.of R (PrintedChains R X q) ⧸ simplexSpan R A q

/-- For a subspace `A ⊆ X`, the image of the printed `i_*` is the span of the singular simplices of
`X` with image in `A` (the statement on the free modules). -/
theorem range_printedMap_ofSubset_eq {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    LinearMap.range (printedMap R (TopPair.ofSubset A).map q) = Submodule.span R
      ((fun σ : TopCat.SingularSimplex X q ↦ Finsupp.single σ (1 : R)) ''
        {σ | Set.range σ ⊆ A}) := by
  rw [← Finsupp.supported_eq_span_single, LinearMap.range_eq_map, ← Finsupp.supported_univ,
    printedMap, Finsupp.lmapDomain_supported, Set.image_univ]
  congr 1
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩ _ ⟨t, rfl⟩
    exact (τ t).2
  · intro h
    exact ⟨⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩

/-- For a subspace `A ⊆ X`, the image of the printed `i_*` is the span of the singular simplices of
`X` with image in `A`. -/
theorem range_printedMap_ofSubset {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    LinearMap.range (ModuleCat.ofHom (printedMap R (TopPair.ofSubset A).map q)).hom =
      simplexSpan R A q :=
  range_printedMap_ofSubset_eq R A q

/-- The printed relative boundary of a subspace, induced by the printed boundary of `X`. -/
def printedRelBoundaryOfSubset {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    PrintedRelChainsOfSubset R A (q + 1) →ₗ[R] PrintedRelChainsOfSubset R A q :=
  Submodule.mapQ _ _ (ModuleCat.ofHom (printedBoundary R X q)).hom (by
    rw [← range_printedMap_ofSubset, ← range_printedMap_ofSubset]
    rintro _ ⟨c, rfl⟩
    exact ⟨printedBoundary R (TopCat.of A) q c,
      (LinearMap.congr_fun (printedBoundary_comp_printedMap R (TopPair.ofSubset A).map q) c).symm⟩)

/-- For a subspace `A ⊆ X`, the degree-`q` term of the module's relative complex is the free
module on the singular `q`-simplices of `X` modulo the span of those with image in `A`. -/
def relIsoOfSubset {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    (TopPair.singularChainComplex R (TopPair.ofSubset A)).X q ≅
      ModuleCat.of R (PrintedRelChainsOfSubset R A q) :=
  relIso R (TopPair.ofSubset A) q ≪≫
    (Submodule.quotEquivOfEq _ _ (range_printedMap_ofSubset R A q)).toModuleIso

/-- Under `relIsoOfSubset`, the differential of the module's relative complex is the printed
relative boundary. -/
theorem relIsoOfSubset_hom_printedRelBoundaryOfSubset {X : TopCat.{u}} (A : Set X) (q : ℕ) :
    (relIsoOfSubset R A (q + 1)).hom ≫ ModuleCat.ofHom (printedRelBoundaryOfSubset R A q) =
      (TopPair.singularChainComplex R (TopPair.ofSubset A)).d (q + 1) q ≫
        (relIsoOfSubset R A q).hom := by
  have hq : (Submodule.quotEquivOfEq _ _ (range_printedMap_ofSubset R A (q + 1))).toModuleIso.hom ≫
      ModuleCat.ofHom (printedRelBoundaryOfSubset R A q) =
      ModuleCat.ofHom (printedRelBoundary R (TopPair.ofSubset A) q) ≫
        (Submodule.quotEquivOfEq _ _ (range_printedMap_ofSubset R A q)).toModuleIso.hom := by
    ext
    rfl
  simp only [relIsoOfSubset, Iso.trans_hom, Category.assoc]
  rw [hq, relIso_hom_printedRelBoundary_assoc]

end SingularHomology.Agreement
